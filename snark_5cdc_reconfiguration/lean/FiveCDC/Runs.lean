-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Routing
namespace FiveCDC.Parallel
variable {w : Nat}

def sameAt (w : Nat) (xs : List Nat) (d : Nat) :=
  compareCols (ones w) xs (dropRows xs d) (ones w) &&&
    compareCols (ones w) (dropRows xs d) xs (ones w)
theorem sameAt_spec {r : Nat} (h : r < w) (xs : List Nat) (d : Nat) :
    (sameAt w xs d).testBit r = true ↔ value r xs = value (r+d) xs := by
  rw [sameAt,Nat.testBit_and,Bool.and_eq_true,
    compare_spec h _ _ (by simp [dropRows]),compare_spec h _ _ (by simp [dropRows]),
    dropRows_spec,bit_ones,decide_eq_true h]
  simp only [and_true]; omega

-- Sort the triples. A marked occurrence must have an earlier neighbour
-- of smaller height in the same run. The tag is constant along a run.
def Runs (w : Nat) (key tag height : List Nat) (mark : Nat) :=
  let m := ones w
  let s := sameAt w key 1
  allOn (w-1) (compareCols m key (dropRows key 1) m) ∧
  allOn (w-1) ((m ^^^ s) ||| sameAt w tag 1) ∧
  allOn w ((m ^^^ mark) ||| ((s &&& compareCols m height (dropRows height 1) 0) <<< 1))
instance (w : Nat) (k t h : List Nat) (m : Nat) : Decidable (Runs w k t h m) :=
  by unfold Runs; infer_instance

variable {k t h : List Nat} {m : Nat}
theorem Runs.step (a : Runs w k t h m) {r : Nat} (e : r+1 < w) :
    value r k ≤ value (r+1) k ∧
    (value r k = value (r+1) k → value r t = value (r+1) t) := by
  have q : r < w := by omega
  have p := (compare_spec q k (dropRows k 1) (by simp [dropRows]) (ones w)).mp
    (allOn.bit a.1 (show r < w-1 by omega))
  rw [dropRows_spec] at p
  refine ⟨p.elim (·.le) (fun x => x.1.le),fun b => ?_⟩
  have u := allOn.bit a.2.1 (show r < w-1 by omega)
  rw [Nat.testBit_or,Nat.testBit_xor,bit_ones,decide_eq_true q,(sameAt_spec q k 1).mpr b,
    Bool.xor_self,Bool.false_or] at u
  exact (sameAt_spec q t 1).mp u

theorem Runs.chain (a : Runs w k t h m) {i j : Nat} (p : i ≤ j) (q : j < w) :
    value i k ≤ value j k ∧ (value i k = value j k → value i t = value j t) := by
  induction j, p using Nat.le_induction with
  | base => exact ⟨le_rfl,fun _ => rfl⟩
  | succ j _ ih =>
    obtain ⟨l,r⟩ := ih (by omega)
    obtain ⟨u,v⟩ := a.step q
    exact ⟨l.trans u,fun e => (r (by omega)).trans (v (by omega))⟩

theorem Runs.equal (a : Runs w k t h m) {i j : Fin w}
    (z : value i.val k = value j.val k) : value i.val t = value j.val t := by
  rcases le_total i.val j.val with u|u
  · exact (a.chain u j.isLt).2 z
  exact ((a.chain u i.isLt).2 z.symm).symm

theorem Runs.lower (a : Runs w k t h m) (i : Fin w) (z : m.testBit i.val = true) :
    ∃ j : Fin w, value i.val k = value j.val k ∧ value j.val h < value i.val h := by
  have p := allOn.bit a.2.2 i.isLt
  rw [Nat.testBit_or,Nat.testBit_xor,bit_ones,decide_eq_true i.isLt,z,Bool.xor_self,
    Bool.false_or,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_and,
    Bool.and_eq_true] at p
  have e : i.val - 1 < w := by omega
  have b := (sameAt_spec e k 1).mp p.2.1
  have d := (compare_spec e h (dropRows h 1) (by simp [dropRows]) 0).mp p.2.2
  rw [dropRows_spec,Nat.sub_add_cancel p.1,Nat.zero_testBit] at d
  rw [Nat.sub_add_cancel p.1] at b
  exact ⟨⟨_,e⟩,b.symm,d.resolve_right (by simp)⟩

def matchNum (w : Nat) : List Nat → Nat → Nat
  | [],i => if i = 0 then ones w else 0
  | a::x,i => (if i%2 = 1 then a else ones w ^^^ a) &&& matchNum w x (i/2)
theorem match_spec {r : Nat} (p : r < w) (x : List Nat) (i : Nat) :
    (matchNum w x i).testBit r = true ↔ value r x = i := by
  induction x generalizing i with
  | nil =>
    rw [matchNum,value]; split <;> simp_all [bit_ones]; omega
  | cons a x ih =>
    rw [matchNum,Nat.testBit_and,Bool.and_eq_true,ih,value]
    split <;> try simp only [Nat.testBit_xor,bit_ones,decide_eq_true p]
    all_goals cases a.testBit r <;> simp <;> omega

def anyMask {α : Type} (l : List α) (x : α → Nat) := l.foldr (fun i y => x i ||| y) 0
theorem any_spec {α : Type} (r : Nat) (l : List α) (x : α → Nat) :
    (anyMask l x).testBit r = true ↔ ∃ i ∈ l, (x i).testBit r = true := by
  induction l with
  | nil => simp [anyMask]
  | cons a l ih =>
    rw [show anyMask (a::l) x = x a ||| anyMask l x from rfl,Nat.testBit_or,Bool.or_eq_true,ih]
    simp
end FiveCDC.Parallel
