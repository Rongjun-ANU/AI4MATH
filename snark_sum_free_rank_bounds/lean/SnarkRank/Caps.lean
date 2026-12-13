import SnarkRank.Images
import SnarkRank.Examples

/-! Remark 3.1. The two 20-vertex caps and their exact factor sets.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Bl.Caps
open Colour
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

abbrev V := Fin 20
abbrev E := Fin 30

def embed (i : Fin 29) : E := ⟨i.val,by omega⟩

/-- The final two vertices are p and q. Edge 29 joins them. -/
def stars (s : Bool) : List (Star 30) :=
  (localStars s).map (relabel embed) ++ [(25,26,29),(27,28,29)]

theorem order (s : Bool) : (stars s).length = 20 := by decide +revert

def edges (s : Bool) (i : V) : List E :=
  ports ((stars s)[i.val]'(by rw [order]; exact i.isLt))

theorem cubic (s : Bool) : Cubic (stars s) := by
  constructor
  · revert s; decide +kernel
  · revert s; decide +kernel

/-- Distinct vertices have at most one common incident edge.
The distinct ports in each cubic star exclude loops. -/
def Simple (s : Bool) : Prop :=
  (∀ v, (edges s v).Nodup) ∧
  ∀ u v, u ≠ v → ((edges s u).filter (edges s v).contains).length ≤ 1

theorem simple (s : Bool) : Simple s := by
  unfold Simple
  revert s
  decide +kernel

def Joined (s : Bool) (d : Option E) (u v : V) : Prop :=
  u ≠ v ∧ ∃ e ∈ edges s u, e ∈ edges s v ∧ some e ≠ d

inductive Path (s : Bool) (d : Option E) : V → V → Prop where
  | nil (u) : Path s d u u
  | step {u v w} (p : Path s d u v) (a : Joined s d v w) : Path s d u w

theorem Path.trans {s d u v w} (p : Path s d u v) (q : Path s d v w) : Path s d u w := by
  induction q with
  | nil => exact p
  | step _ a ih => exact .step ih a

theorem Path.symm {s d u v} (p : Path s d u v) : Path s d v u := by
  induction p with
  | nil => exact .nil _
  | step _ a ih =>
    obtain ⟨ne,e,h,k,t⟩ := a
    exact Path.trans (.step (.nil _) ⟨Ne.symm ne,e,k,h,t⟩) ih

def Connected (s : Bool) (d : Option E) := ∀ u v, Path s d u v
def Bridgeless (s : Bool) := ∀ e, Connected s (some e)

/-- Starting with vertex 0, each new vertex must be joined to an earlier
one by an edge other than d. The last check requires all twenty vertices. -/
private def grow (s : Bool) (d : Option E) (seen : List V) : List V → Bool
  | [] => (List.finRange 20).all seen.contains
  | w :: ws =>
    (seen.any fun v => v != w &&
      (edges s v).any (fun e => (edges s w).contains e && some e != d)) &&
    grow s d (w::seen) ws

private theorem reaches {s d} (seen ws : List V) (ok : grow s d seen ws = true)
    (h : ∀ v ∈ seen, Path s d 0 v) : ∀ v, Path s d 0 v := by
  induction ws generalizing seen with
  | nil =>
    intro v
    exact h v (List.contains_iff_mem.mp (List.all_eq_true.mp ok v (List.mem_finRange _)))
  | cons w ws ih =>
    simp only [grow,Bool.and_eq_true,List.any_eq_true,bne_iff_ne,List.contains_iff_mem] at ok
    obtain ⟨⟨v,hv,adj⟩,next⟩ := ok
    apply ih _ next
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact .step (h v hv) adj
    · exact h x hx

private def orders : Bool → List (List V)
  | false => [[4,18,1,3,6,8,9,5,2,19,13,16,7,12,14,11,10,17,15],
              [5,7,10,11,12,17,2,14,4,3,16,15,1,13,8,19,6,18,9],
              [5,8,7,2,6,1,3,4,10,15,11,9,18,14,19,12,16,13,17]]
  | true => [[18,1,2,10,4,9,7,6,5,8,19,12,3,11,13,16,14,15,17],
             [5,8,3,14,6,16,13,11,17,7,10,12,2,1,19,4,9,15,18]]

private theorem checked (s : Bool) (d : Option E) :
    (orders s).any (grow s d [0]) = true := by
  cases d <;> decide +kernel +revert

theorem connected (s : Bool) (d : Option E) : Connected s d := by
  obtain ⟨ws,_,ok⟩ := List.any_eq_true.mp (checked s d)
  have p := reaches [0] ws ok (by intro v h; rw [List.mem_singleton.mp h]; exact .nil _)
  exact fun u v => (p u).symm.trans (p v)

theorem geometry (s : Bool) :
    (stars s).length = 20 ∧ Simple s ∧ Cubic (stars s) ∧ Connected s none ∧ Bridgeless s :=
  ⟨order s,simple s,cubic s,connected s none,fun e => connected s (some e)⟩

theorem copy (s : Bool) (a : Star 29) (ha : a ∈ localStars s) :
    relabel embed a ∈ stars s :=
  List.mem_append.mpr (.inl (List.mem_map_of_mem ha))

theorem noncolour (s : Bool) : ¬ Delete (stars s) 0 := by
  intro h
  cases s
  · exact colourable_no_rank h 5 (first_bound embed (copy false))
  · exact colourable_no_rank h 6 (second_bound embed (copy true))

/-- The low 29 bits are the fragment and the high bit is pq. -/
theorem factor_iff (s : Bool) (x : BitVec 30) :
    (ambient (stars s)).factor x ↔
      valid s true (x.setWidth 29) = true ∧ cap (x.setWidth 29) x.msb = true := by
  change (∀ a ∈ stars s, meets true x a = true) ↔ _
  rw [stars,List.forall_mem_append,List.forall_mem_map,← stars_ok]
  apply and_congr
  · have eq (a : Star 29) : meets true x (relabel embed a) =
        meets true (x.setWidth 29) a := by
      simp only [meets,relabel,embed,BitVec.getLsbD_setWidth,decide_eq_true a.1.isLt,
        decide_eq_true a.2.1.isLt,decide_eq_true a.2.2.isLt,Bool.true_and]
    simp only [eq]
  · simp [cap,meets,BitVec.msb_eq_getLsbD_last]
    rfl

def factors (s : Bool) := capped (if s then fs2 else fs1)

theorem exactFactors (s : Bool) (x : BitVec 30) :
    (ambient (stars s)).factor x ↔ (x.setWidth 29,x.msb) ∈ factors s := by
  rw [factor_iff]
  cases s
  · exact (cap_exact complete1 _ _).symm
  · exact (cap_exact complete2 _ _).symm

theorem packFactor (s : Bool) (x : Pole) (e : Bool) :
    (ambient (stars s)).factor (BitVec.cons e x) ↔ (x,e) ∈ factors s := by
  rw [exactFactors,BitVec.setWidth_cons,BitVec.msb_cons]

theorem count (s : Bool) : (factors s).Nodup ∧ (factors s).length = 24 := by
  decide +kernel +revert

def masks (s : Bool) := (factors s).map fun p => BitVec.cons p.2 p.1

theorem enumeration (s : Bool) :
    (masks s).Nodup ∧ (masks s).length = 24 ∧
    ∀ x, x ∈ masks s ↔ (ambient (stars s)).factor x := by
  refine ⟨?_,by simpa [masks] using (count s).2,?_⟩
  · apply List.pairwise_map.mpr
    apply (count s).1.imp
    intro p q h eq
    apply h
    exact Prod.ext (by simpa using congrArg (BitVec.setWidth 29) eq)
      (by simpa using congrArg BitVec.msb eq)
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨p,e⟩,hp,rfl⟩ := List.mem_map.mp hx
      exact (packFactor s p e).mpr hp
    · intro hx
      exact List.mem_map.mpr ⟨_, (exactFactors s x).mp hx,BitVec.cons_msb_setWidth x⟩

end SnarkRank.Bl.Caps
