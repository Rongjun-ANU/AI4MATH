import HomologicalSnark.TruthMasks

/-! Eliminate the Boolean values at darts. Each residual equation is a sum
of labels. The label at a corner depends on one local sign.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CutElimination
open TruthMasks

structure Term where
  v : Nat
  e : Nat
  f : Nat

structure Row where
  a : Nat
  b : Nat
  rhs : List Term

abbrev X := BitVec 27
abbrev Forms := List (List Term)

def term (i : Nat) (x : X) (t : Term) :=
  if (sign t.v).testBit i then x.getLsbD t.f else x.getLsbD t.e

def evalRow (i : Nat) (x : X) : List Term → Bool
  | [] => false
  | t::ts => term i x t ^^ evalRow i x ts

def Holds (i : Nat) (x : X) (u : Nat → Bool) (r : Row) :=
  (u r.a ^^ u r.b) = evalRow i x r.rhs

def Solves (i : Nat) (x : X) (rs : List Row) :=
  ∃ u : Nat → Bool, ∀ r ∈ rs, Holds i x u r

def substitute (pivot r : Row) : Row :=
  let p := decide (r.a = pivot.a)
  let q := decide (r.b = pivot.a)
  ⟨if p then pivot.b else r.a, if q then pivot.b else r.b,
    if p ^^ q then r.rhs ++ pivot.rhs else r.rhs⟩

def compileRows : Nat → List Row → Forms
  | 0, _ => []
  | _+1, [] => []
  | n+1, p::rs =>
    if p.a = p.b then p.rhs :: compileRows n rs
    else compileRows n (rs.map (substitute p))

theorem eval_append (i x a b) :
    evalRow i x (a ++ b) = (evalRow i x a ^^ evalRow i x b) := by
  induction a with
  | nil => simp [evalRow]
  | cons t ts ih => simp [evalRow,ih,Bool.xor_assoc]

def restore (i x) (p : Row) (u : Nat → Bool) (j : Nat) :=
  if j = p.a then u p.b ^^ evalRow i x p.rhs else u j

theorem sub_holds (i x) (p r : Row) (u : Nat → Bool) :
    Holds i x (restore i x p u) r ↔ Holds i x u (substitute p r) := by
  by_cases a : r.a = p.a <;> by_cases b : r.b = p.a <;>
    simp [Holds,restore,substitute,a,b,eval_append]
  all_goals cases u r.a <;> cases u r.b <;> cases u p.b <;> cases evalRow i x p.rhs <;>
    cases evalRow i x r.rhs <;> decide

theorem pivot_step (i x) (p : Row) (rs : List Row) (ne : p.a ≠ p.b) :
    Solves i x (p::rs) ↔ Solves i x (rs.map (substitute p)) := by
  constructor
  · rintro ⟨u,ok⟩
    have eq : restore i x p u = u := by
      funext j
      unfold restore
      split
      next e =>
        subst j
        have h := ok p (by simp)
        unfold Holds at h
        rw [← h]
        cases u p.a <;> cases u p.b <;> rfl
      rfl
    refine ⟨u,fun r hr => ?_⟩
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp hr
    apply (sub_holds i x p s u).mp
    rw [eq]
    exact ok s (List.mem_cons_of_mem _ m)
  · rintro ⟨u,ok⟩
    refine ⟨restore i x p u,fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with e|m
    · subst r
      simp [Holds,restore,Ne.symm ne]
      cases u p.b <;> cases evalRow i x p.rhs <;> rfl
    exact (sub_holds i x p r u).mpr (ok _ (List.mem_map_of_mem m))

theorem eliminate (i x n) (rs : List Row) (len : rs.length ≤ n) :
    Solves i x rs ↔ ∀ ts ∈ compileRows n rs, evalRow i x ts = false := by
  induction n generalizing rs with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)
    subst rs
    simp [Solves,compileRows]
  | succ n ih =>
    cases rs with
    | nil => simp [Solves,compileRows]
    | cons p rs =>
      have le := Nat.le_of_succ_le_succ len
      rw [compileRows]
      split
      next e =>
        rw [List.forall_mem_cons,← propext (ih rs le)]
        simp only [Solves,List.forall_mem_cons,Holds,e,Bool.xor_self,Bool.false_eq]
        grind
      next ne =>
        exact (pivot_step i x p rs ne).trans (ih _ (by simpa using le))

def plane (x : X) (t : Term) : Nat :=
  (if x.getLsbD t.e then full ^^^ sign t.v else 0) |||
  (if x.getLsbD t.f then sign t.v else 0)

theorem plane_read (x t i) (hi : i < 2^17) : (plane x t).testBit i = term i x t := by
  have h : full.testBit i = true := by simp only [full,ones_bit]; simp only [hi]; decide
  unfold plane term
  cases he : x.getLsbD t.e <;> cases hf : x.getLsbD t.f <;>
    cases hs : (sign t.v).testBit i <;> simp [hs,h]

theorem plane_xor (x y t) : plane (x ^^^ y) t = plane x t ^^^ plane y t := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold plane
  rw [BitVec.getLsbD_xor,BitVec.getLsbD_xor]
  have zero (v : Nat) (hv : ¬ i < 2^17) : (sign v).testBit i = false := by
    unfold sign
    split
    · simp
    rw [column_bit,decide_eq_false hv]; rfl
  by_cases hi : i < 2^17
  · have h := plane_read (x ^^^ y) t i hi
    unfold plane at h
    rw [BitVec.getLsbD_xor,BitVec.getLsbD_xor] at h
    change _ = (plane x t ^^^ plane y t).testBit i
    rw [h,Nat.testBit_xor,plane_read _ _ _ hi,plane_read _ _ _ hi]
    unfold term
    split <;> rw [BitVec.getLsbD_xor]
  · have h : full.testBit i = false := by simp only [full,ones_bit]; simp only [hi]; decide
    cases x.getLsbD t.e <;> cases x.getLsbD t.f <;> cases y.getLsbD t.e <;>
      cases y.getLsbD t.f <;> simp [h,zero _ hi]

def wire (x : X) : List Term → Nat
  | [] => 0
  | a::as => plane x a ^^^ wire x as

theorem wire_xor (x y ts) : wire (x ^^^ y) ts = wire x ts ^^^ wire y ts := by
  induction ts with
  | nil => simp [wire]
  | cons a as ih =>
    rw [wire,plane_xor,ih,wire,wire]
    ac_rfl

theorem wire_read (x ts i) (hi : i < 2^17) : (wire x ts).testBit i = evalRow i x ts := by
  induction ts with
  | nil => simp [wire,evalRow]
  | cons t ts ih => rw [wire,Nat.testBit_xor,plane_read x t i hi,ih,evalRow]

def rows (ps : Forms) (x : X) := ps.map (wire x)
def join (a b : List Nat) := a.zipWith (· ^^^ ·) b

theorem join_rows (ps : Forms) (x y) : join (rows ps x) (rows ps y) = rows ps (x ^^^ y) := by
  induction ps with
  | nil => rfl
  | cons t ts ih =>
    change (wire x t ^^^ wire y t) :: join (rows ts x) (rows ts y) = wire (x ^^^ y) t :: _
    rw [ih,wire_xor]; rfl

def allowed (ws : List Nat) := full ^^^ anyMask ws

theorem allowed_bit (x i) (rs : List Row) (hi : i < 2^17) :
    (allowed (rows (compileRows rs.length rs) x)).testBit i = true ↔ Solves i x rs := by
  have h : full.testBit i = true := by simp only [full,ones_bit]; simp only [hi]; decide
  rw [allowed,Nat.testBit_xor,h,propext (eliminate i x rs.length rs (Nat.le_refl _))]
  have eq (y : Bool) : ((true ^^ y) = true) = (¬ y = true) := by cases y <;> simp
  rw [eq,propext (any_bit _ _)]
  constructor
  · intro no t ht
    cases h' : evalRow i x t with
    | false => rfl
    | true => exact False.elim (no ⟨_,List.mem_map_of_mem ht,(wire_read _ _ _ hi).trans h'⟩)
  · rintro yes ⟨a,ha,e⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    rw [wire_read _ _ _ hi,yes t ht] at e
    contradiction

end HomologicalSnark.CutElimination
