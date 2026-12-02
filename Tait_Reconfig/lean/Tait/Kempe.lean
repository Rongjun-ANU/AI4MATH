import Tait.SkeletonCuts

namespace Tait.Skeleton.Kempe

def transpose (j x : Color) : Color := if x=j then x else Fin.ofNat 3 (3-(x.val+j.val))
def twist (j : Color) (p : Frame) : Frame :=
  frame ⟨transpose j (colors p).a,transpose j (colors p).b,transpose j (colors p).c⟩

private theorem twisted : ∀ j p i, (colors (twist j p)).get i = transpose j ((colors p).get i) := by decide
private theorem local_move : ∀ p q, degree p q≠3 → p≠q → ∃ j, q=twist j p := by decide
private theorem identifies : ∀ p q j i, degree p q≠3 → (colors p).get i≠j →
    (colors q).get i = transpose j ((colors p).get i) → q=twist j p := by decide
private theorem zero_local : ∀ j p, degree p (twist j p) ≠ 3 := by decide
private theorem no_change : ∀ p, degree p p ≠ 3 := by decide
private theorem change_color : ∀ j i, transpose j i = i ↔ i=j := by decide

abbrev Coloring (g : Graph V) := {c : V → Frame // Proper g c}

/-- The connected component of the subgraph obtained by omitting colour j.
The opposite dart crossing follows an undirected physical edge. -/
inductive Component (g : Graph V) (c : V → Frame) (j : Color) (r : V) : V → Prop
  | root : Component g c j r r
  | along {v i} (previous : Component g c j r v) (active : (colors (c v)).get i ≠ j) :
    Component g c j r (g.opp (v,i)).1

def Single (g : Graph V) (x y : Coloring g) := ∃ j r,
   (∀ v, Component g x.val j r v → y.val v=twist j (x.val v)) ∧
   (∀ v, ¬Component g x.val j r v → y.val v=x.val v)

def cost (g : Graph V) (x y : Coloring g) := (g.vs.map (fun v => branch (x.val v) (y.val v))).sum

private theorem zero_at (g : Graph V) (x y : Coloring g) :
    cost g x y = 0 ↔ ∀ v, degree (x.val v) (y.val v) ≠ 3 := by
  have sub (vs : List V) : (vs.map (fun v => branch (x.val v) (y.val v))).sum=0 ↔
      ∀ v∈vs, degree (x.val v) (y.val v) ≠ 3 := by
    induction vs with
    | nil => simp
    | cons v vs ih => simp [branch] at *; grind
  exact ⟨fun h v => (sub _).mp h v (g.complete v),fun h => (sub _).mpr (fun v _ => h v)⟩

theorem single_zero (g : Graph V) {x y : Coloring g} (move : Single g x y) : cost g x y=0 := by
  obtain ⟨j,r,hit,miss⟩ := move
  apply (zero_at ..).mpr; intro v
  by_cases inside : Component g x.val j r v
  · rw [hit v inside]; exact zero_local _ _
  · rw [miss v inside]; exact no_change _

/-- Sequences of individual bicoloured component swaps. -/
inductive Moves (g : Graph V) : Coloring g → Coloring g → Prop
  | refl (x) : Moves g x x
  | cons {x y z} (one : Single g x y) (rest : Moves g y z) : Moves g x z

private theorem appendMoves {g : Graph V} {x y z : Coloring g} (p : Moves g x y) (q : Moves g y z) : Moves g x z := by
  induction p with | refl => exact q | cons one _ ih => exact .cons one (ih q)

private def mismatches (vs : List V) (x y : V → Frame) := (vs.filter fun v => x v != y v).length

/-- Every zero-branch transition can be performed by single Kempe-cycle swaps. -/
theorem decompose (g : Graph V) (x y : Coloring g) (cost0 : cost g x y=0) : Moves g x y := by
  classical
  have zero := (zero_at ..).mp cost0
  generalize sz : mismatches g.vs x.val y.val = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases same : x=y
    · subst x; exact .refl _
    have change : ∃ v, x.val v ≠ y.val v := by
      exact Classical.byContradiction (fun neg => same (Subtype.ext (funext (fun v => Classical.byContradiction (fun ne => neg ⟨v,ne⟩)))))
    obtain ⟨r,changed⟩ := change
    obtain ⟨j,root⟩ := local_move _ _ (zero r) changed
    let C := Component g x.val j r
    have cRoot : C r := .root
    have copied (v : V) (d : C v) : y.val v = twist j (x.val v) := by
      induction d with
      | root => exact root
      | @along u i p nonj prev =>
        let b := g.opp (u,i)
        apply identifies _ _ j b.2 (zero b.1)
        · exact (x.property (u,i)) ▸ nonj
        · exact (y.property (u,i)).symm.trans (by rw [prev,twisted,x.property (u,i)])
    let update := fun v => if C v then y.val v else x.val v
    have proper : Proper g update := by
      intro d
      obtain ⟨v,i⟩ := d
      let e := g.opp (v,i)
      have symmetric (u : C e.1) (used : (colors (x.val v)).get i ≠ j) : C v := by
        have col : (colors (x.val e.1)).get e.2 ≠ j := (x.property (v,i)) ▸ used
        have step := Component.along u col
        change C (g.opp (g.opp (v,i))).1 at step; rwa [g.reverse] at step
      change (colors (update v)).get i = (colors (update e.1)).get e.2
      by_cases u : C v <;> by_cases w : C e.1
      · simpa [update,u,w] using y.property (v,i)
      · have eq : (colors (x.val v)).get i = j := Classical.byContradiction (fun used => w (.along u used))
        simp only [update,ite_eq_left u,ite_eq_right w,copied v u,twisted]
        rw [(change_color j _).mpr eq]; exact x.property (v,i)
      · have eq : (colors (x.val e.1)).get e.2 = j := by
          rw [←x.property (v,i)]; exact Classical.byContradiction (fun used => u (symmetric w used))
        simp only [update,ite_eq_right u,ite_eq_left w,copied _ w,twisted]
        rw [(change_color j _).mpr eq]; exact x.property (v,i)
      · simpa [update,u,w] using x.property (v,i)
    let mid : Coloring g := ⟨update,proper⟩
    have swap : Single g x mid := ⟨j,r,fun v h => (ite_eq_left h : update v=_).trans (copied v h),fun v h => ite_eq_right h⟩
    have z2 : ∀ v, degree (mid.val v) (y.val v) ≠ 3 := by
      intro v; by_cases h : C v
      · change degree (update v) _ ≠ 3; rw [show update v=y.val v from ite_eq_left h]; exact no_change _
      · change degree (update v) _ ≠ 3; rw [show update v=x.val v from ite_eq_right h]; exact zero _
    have smaller (vs : List V) :
        mismatches vs update y.val + (if r ∈ vs then 1 else 0) ≤ mismatches vs x.val y.val := by
      induction vs with
      | nil => simp [mismatches]
      | cons a as ih =>
        by_cases eq : a=r
        · subst a; by_cases hr : r∈as <;>
            simp [mismatches,update,cRoot,changed,hr] at ih ⊢ <;> omega
        · by_cases h : C a <;> by_cases m : x.val a=y.val a <;> by_cases hr : r∈as <;>
            simp [mismatches,update,h,m,hr,Ne.symm eq] at ih ⊢ <;> omega
    have small := smaller g.vs
    rw [ite_eq_left (g.complete r),sz] at small
    exact .cons swap (ih (mismatches g.vs mid.val y.val) (by change mismatches g.vs update y.val < n; omega)
      mid ((zero_at ..).mpr z2) z2 rfl)

theorem kempe_iff_zero (g : Graph V) (x y : Coloring g) : Moves g x y ↔ Walk (cost g) 0 x y := by
  constructor
  · intro p
    have trans {x y z} (p : Walk (cost g) 0 x y) (q : Walk (cost g) 0 y z) : Walk (cost g) 0 x z := by
      induction q with | refl => exact p | step _ h ih => exact .step ih h
    induction p with
    | refl => exact .refl _
    | cons h _ ih => exact trans (.step (.refl _) (Nat.le_of_eq (single_zero g h))) ih
  · intro p; induction p with
    | refl => exact .refl _
    | step _ h ih => exact appendMoves ih (decompose g _ _ (Nat.eq_zero_of_le_zero h))

private theorem permute_port : ∀ s p i, (colors (permute s p)).get i=(colors s).get ((colors p).get i) := by decide

def relabel (g : Graph V) (s : Frame) (x : Coloring g) : Coloring g :=
  ⟨fun v => permute s (x.val v),fun d => by
    simp only [permute_port]
    rw [x.property d]⟩

/-- Quotienting by the six global colour names preserves each actual Kempe
class. A global permutation is reachable through at most two zero-cost steps. -/
theorem global_relabel (g : Graph V) (s : Frame) (x : Coloring g) : Moves g x (relabel g s x) := by
  have factors : ∀ s : Frame, ∃ t : Frame, ∀ p : Frame,
      degree p (permute t p)≠3 ∧ degree (permute t p) (permute s p)≠3 := by decide
  obtain ⟨t,good⟩ := factors s
  have first := (zero_at g x (relabel g t x)).mpr (fun v => (good (x.val v)).1)
  have second := (zero_at g (relabel g t x) (relabel g s x)).mpr (fun v => (good (x.val v)).2)
  exact (kempe_iff_zero g _ _).mpr (.step (.step (.refl _) (Nat.le_of_eq first)) (Nat.le_of_eq second))

end Tait.Skeleton.Kempe
