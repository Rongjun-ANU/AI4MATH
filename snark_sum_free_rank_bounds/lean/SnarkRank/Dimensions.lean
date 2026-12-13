import SnarkRank.Characters
import SnarkRank.Weight
/-! Remark 1.2. The cycle and even cycle dimensions by counting solutions.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Weight
open Bl Colour BinarySystem Search
variable {m : Nat} {ss : List (Star m)}
set_option maxHeartbeats 3000000

def atVertex (s : Star m) (x : BitVec m) :=
  x.getLsbD s.1.val ^^ x.getLsbD s.2.1.val ^^ x.getLsbD s.2.2.val

def rows (ss : List (Star m)) : List (Form m) := ss.map atVertex
def parity (x : BitVec m) := weight x % 2 == 1

/-- On a single selected edge this XOR of incident vertex bits says
whether its two endpoints are on different sides. -/
def crossing (ss : List (Star m)) (u : List Bool) := combine (rows ss) u

/-- Every nonconstant two-way partition has a crossing edge. -/
def Connected (ss : List (Star m)) :=
  ss ≠ [] ∧ ∀ u ∈ choices ss.length,
    u ≠ List.replicate ss.length false → u ≠ List.replicate ss.length true →
    ∃ x, weight x = 1 ∧ crossing ss u x = true

/-- No bipartition separates the endpoints of every edge. -/
def Nonbipartite (ss : List (Star m)) :=
  ∀ u ∈ choices ss.length, ∃ x, weight x = 1 ∧ crossing ss u x = false

theorem vertexAdd (s : Star m) : Additive (atVertex s) := by
  intro x y
  simp only [atVertex,BitVec.getLsbD_xor]
  have t : ∀ a b c d e f : Bool,
      ((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ f)) = ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f)) := by decide
  exact t _ _ _ _ _ _

theorem parityAdd : Additive (parity (m:=m)) := by
  intro x y
  simp only [parity,xorParity,Nat.add_mod (weight x) (weight y)]
  have t : ∀ a b : Fin 2, ((a.val+b.val)%2 == 1) = ((a.val == 1) ^^ (b.val == 1)) := by decide
  exact t ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩

private theorem empty (ss : List (Star m)) (x : BitVec m) :
    crossing ss (List.replicate ss.length false) x = false := by
  induction ss with
  | nil => rfl
  | cons a as ih => simpa [crossing,rows,List.replicate_succ,combine] using ih

private theorem fullCount (ss : List (Star m)) (x : BitVec m) :
    crossing ss (List.replicate ss.length true) x =
      ((ss.flatMap ports).countP (fun i => x.getLsbD i.val) % 2 == 1) := by
  induction ss with
  | nil => rfl
  | cons a as ih =>
    change (atVertex a x ^^ crossing as (List.replicate as.length true) x) = _
    rw [ih,List.flatMap_cons,List.countP_append,Nat.add_mod]
    have t : ∀ a b c : Bool, ∀ n : Fin 2,
        ((a ^^ b ^^ c) ^^ (n.val == 1)) = (([a,b,c].countP id % 2 + n.val)%2 == 1) := by decide
    have e := t (x.getLsbD a.1.val) (x.getLsbD a.2.1.val) (x.getLsbD a.2.2.val)
      ⟨(as.flatMap ports).countP (fun i => x.getLsbD i.val)%2,by omega⟩
    simpa only [ports,atVertex,List.countP_cons,List.countP_nil,id] using e

private theorem full (G : Cubic ss) (x : BitVec m) :
    crossing ss (List.replicate ss.length true) x = false := by
  have p : (ss.flatMap ports).Perm (List.finRange m ++ List.finRange m) :=
    List.perm_iff_count.mpr fun e => by simp [G.twice,(List.nodup_finRange m).count]
  rw [fullCount,p.countP_eq,List.countP_append,beq_eq_false_iff_ne]
  omega

theorem cutKernel (G : Cubic ss) (conn : Connected ss) (u) (hu : u ∈ choices ss.length) :
    (∀ x, crossing ss u x = false) ↔
      u = List.replicate ss.length false ∨ u = List.replicate ss.length true := by
  constructor
  · intro h
    by_cases a : u = List.replicate ss.length false
    · exact .inl a
    right
    apply Classical.byContradiction
    intro b
    obtain ⟨x,_,hx⟩ := conn.2 _ hu a b
    rw [h] at hx
    contradiction
  · rintro (rfl|rfl)
    · exact empty ss
    · exact full G

theorem solvesRows (ss : List (Star m)) (x : BitVec m) :
    solves (rows ss) x = true ↔ (ambient ss).cycle x := by
  change _ ↔ ∀ s ∈ ss, meets false x s = true
  simp [solves,rows,atVertex,meets,star]

private theorem rowsAdd : ∀ a ∈ rows ss, Additive a := by
  intro a ha
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
  exact vertexAdd _

private theorem unequal (conn : Connected ss) :
    List.replicate ss.length false ≠ List.replicate ss.length true := by
  obtain ⟨h,_⟩ := conn
  cases ss with
  | nil => contradiction
  | cons s ss => simp [List.replicate_succ]

private theorem card {as : List (Form m)} {u v : List Bool} {n : Nat}
    (h : ∀ a ∈ as, Additive a)
    (hu : u ∈ choices as.length) (hv : v ∈ choices as.length) (ne : u ≠ v)
    (deps : ∀ w ∈ choices as.length, (∀ x, combine as w x = false) ↔ w = u ∨ w = v)
    (dim : n + as.length = m+1)
    {P : BitVec m → Prop} (sol : ∀ x, solves as x = true ↔ P x) :
    Counts P (2^n) := by
  have p := solutionCount as h hu hv ne deps
  refine ⟨(vectors m).filter (solves as),(distinctVectors m).filter _,?_,?_⟩
  · rw [← List.countP_eq_length_filter]
    apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos as.length)
    rw [p,← Nat.pow_add,dim]
  · intro x
    simp only [List.mem_filter,memVectors,true_and,sol]

theorem cycleDimension (G : Cubic ss) (conn : Connected ss) :
    Counts (ambient ss).cycle (2^(ss.length/2+1)) := by
  have len : (rows ss).length = ss.length := List.length_map _
  apply card (as:=rows ss) (u:=List.replicate ss.length false)
    (v:=List.replicate ss.length true) rowsAdd _ _ (unequal conn) _ _ (solvesRows ss)
  · rw [len]; exact uniform _ _
  · rw [len]; exact uniform _ _
  · rw [len]; exact cutKernel G conn
  · rw [len]; have := handshake G; omega

theorem evenDimension (G : Cubic ss) (conn : Connected ss) (nb : Nonbipartite ss) :
    Counts (EvenCycle ss) (2^(ss.length/2)) := by
  have len : (parity :: rows ss).length = ss.length+1 := by simp [rows]
  apply card (as:=parity :: rows ss) (u:=false :: List.replicate ss.length false)
    (v:=false :: List.replicate ss.length true) _ _ _ _ _ _ _
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact parityAdd
    · exact rowsAdd a h
  · rw [len,choices]
    exact List.mem_append_left _ (List.mem_map_of_mem (f:=(false :: ·)) (uniform _ _))
  · rw [len,choices]
    exact List.mem_append_left _ (List.mem_map_of_mem (f:=(false :: ·)) (uniform _ _))
  · exact fun e => unequal conn (List.cons.inj e).2
  · rw [len,choices]
    intro w hw
    rcases List.mem_append.mp hw with left|right
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp left
      simp only [combine,Bool.false_and,Bool.false_xor,List.cons.injEq,true_and]
      exact cutKernel G conn _ hu
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp right
      obtain ⟨x,hx,hc⟩ := nb _ hu
      constructor
      · intro h
        have e := h x
        unfold crossing at hc
        simp [combine,hc,parity,hx] at e
      · simp
  · rw [len]; have := handshake G; omega
  · intro x
    change (!parity x && solves (rows ss) x) = true ↔ _
    simp only [EvenCycle,Bool.and_eq_true,Bool.not_eq_true',solvesRows,parity,beq_eq_false_iff_ne]
    have e : weight x % 2 ≠ 1 ↔ weight x % 2 = 0 := by omega
    rw [e,and_comm]
end SnarkRank.Weight
