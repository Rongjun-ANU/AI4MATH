import HomologicalSnark.CellularBetti
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin

/-! Deriving faces, the binary cellular Betti number, and the orientable
Euler genus parameter from the vertex turns. Gemini 4 Neon, GPT 6.3 Astra
and Igniz. -/

namespace HomologicalSnark.Singular.OrientedPolygons

/-- The involution exchanging the two darts of each edge. -/
def reverseDart (E : Type) : Equiv.Perm (E × Fin 2) :=
  Equiv.prodCongrRight (fun _ => Equiv.swap 0 1)

end HomologicalSnark.Singular.OrientedPolygons

namespace HomologicalSnark.RotationGenus
open Equiv Equiv.Perm CellularBetti
open Singular.OrientedPolygons (reverseDart)

/-- One label per orbit, including fixed points of the permutation. -/
abbrev Orbits {D : Type} [Fintype D] [DecidableEq D] (p : Perm D) :=
  Function.fixedPoints p ⊕ ↥p.cycleFactorsFinset

noncomputable def label {D : Type} [Fintype D] [DecidableEq D] (p : Perm D) (x : D) : Orbits p :=
  if h : p x = x then .inl ⟨x,h⟩
  else .inr ⟨p.cycleOf x,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩

theorem label_iff {D : Type} [Fintype D] [DecidableEq D] (p : Perm D) (x y : D) :
    label p x = label p y ↔ p.SameCycle x y := by
  by_cases hx : p x = x <;> by_cases hy : p y = y
  · simpa [label,hx,hy,Subtype.ext_iff] using (show x = y ↔ p.SameCycle x y from
      ⟨fun h => h.sameCycle p,fun h => h.eq_of_left hx⟩)
  · simp [label,hx,hy,show ¬ p.SameCycle x y from fun h => hy (h.apply_eq_self_iff.mp hx)]
  · simp [label,hx,hy,show ¬ p.SameCycle x y from fun h => hx (h.apply_eq_self_iff.mpr hy)]
  · simpa [label,hx,hy] using
      (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr hx) (mem_support.mpr hy)).symm

theorem label_surjective {D : Type} [Fintype D] [DecidableEq D] (p : Perm D) :
    Function.Surjective (label p) := by
  rintro (x|c)
  · have fixed : p x = x := x.property
    exact ⟨x.val,by simp [label,fixed]⟩
  · obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
    have moved := mem_support.mp (mem_cycleFactorsFinset_support_le c.property hx)
    have eq := (p.eq_cycleOf_of_mem_cycleFactorsFinset_iff c c.property x).mpr hx
    exact ⟨x,by simp [label,moved,← eq]⟩

private theorem label_step {D : Type} [Fintype D] [DecidableEq D] (p : Perm D) (x : D) :
    label p (p x) = label p x := (label_iff ..).mpr (sameCycle_apply_left.mpr SameCycle.rfl)

variable {E : Type} [Fintype E] [DecidableEq E]
abbrev Dart (E : Type) := E × Fin 2
abbrev faceTurn (t : Perm (Dart E)) := t * reverseDart E

omit [Fintype E] [DecidableEq E] in
private theorem reverse_apply (s : Dart E) : reverseDart E s = (s.1,1 - s.2) := by
  obtain ⟨e,i⟩ := s
  fin_cases i <;> rfl

/-- Only a permutation of the darts is supplied. Vertex orbits, face orbits,
endpoints and boundary walks are all constructed. -/
noncomputable def walks (t : Perm (Dart E)) : Walks (Orbits t) E (Orbits (faceTurn t)) where
  ends e i := label t (e,i)
  face := label (faceTurn t)
  start s := s.2
  next := faceTurn t
  same := label_step _
  follows s := by
    change label t ((faceTurn t) s) = label t (s.1,1-s.2)
    rw [← reverse_apply]
    exact label_step t _

/-- Connectivity of the dart action: a function constant under local turns
and edge reversal is constant on all darts. -/
def Connected (t : Perm (Dart E)) : Prop := ∀ u : Dart E → K,
  (∀ s, u (t s) = u s) → (∀ s, u (reverseDart E s) = u s) → ∀ a b, u a = u b

omit [Fintype E] [DecidableEq E] in
private theorem constant_across {u : Dart E → K} (h : ∀ e, u (e,0) = u (e,1)) (s : Dart E) :
    u (reverseDart E s) = u s := by
  obtain ⟨e,i⟩ := s
  fin_cases i
  · exact (h e).symm
  · exact h e

private theorem reach_labels (p : Perm (Dart E)) (u : Orbits p → K)
    (all : ∀ a b, u (label p a) = u (label p b)) (a b : Orbits p) : u a = u b := by
  obtain ⟨s,rfl⟩ := label_surjective p a
  obtain ⟨d,rfl⟩ := label_surjective p b
  exact all s d

theorem cellular_betti [Nonempty E] (t : Perm (Dart E)) (connected : Connected t) :
    Module.finrank K (walks t).H₁ + Fintype.card (Orbits t) + Fintype.card (Orbits (faceTurn t)) =
      Fintype.card E + 2 := by
  let nonempty (p : Perm (Dart E)) : Nonempty (Orbits p) :=
    ⟨label p (Classical.choice (inferInstance : Nonempty (Dart E)))⟩
  let _ := nonempty t
  let _ := nonempty (faceTurn t)
  apply (walks t).betti_count
  · intro u across
    apply reach_labels t u
    exact connected _ (fun s => congrArg u (label_step t s))
      (constant_across (u := u ∘ label t) across)
  · intro u across
    apply reach_labels (faceTurn t) u
    let val := u ∘ label (faceTurn t)
    have cross : ∀ s, val (reverseDart E s) = val s := constant_across (u := val) across
    apply connected val _ cross
    intro s
    have twice : reverseDart E (reverseDart E s) = s := by
      obtain ⟨e,i⟩ := s
      fin_cases i <;> rfl
    have step := congrArg u (label_step (faceTurn t) (reverseDart E s))
    change val (t (reverseDart E (reverseDart E s))) = val (reverseDart E s) at step
    rw [twice] at step
    exact step.trans (cross s)

private theorem dart_sign (p : Perm (Dart E)) : sign p = (-1 : ℤˣ) ^ Fintype.card (Orbits p) := by
  let d := p.cycleType.sum
  let k := Multiset.card p.cycleType
  have count : Fintype.card (Orbits p) = 2 * Fintype.card E - d + k := by
    change Fintype.card (Function.fixedPoints p ⊕ ↥p.cycleFactorsFinset) = _
    rw [Fintype.card_sum,p.card_fixedPoints,Fintype.card_prod,Fintype.card_fin]
    simp [d,k,cycleType_def,Nat.mul_comm]
  rw [sign_of_cycleType,count]
  change (-1 : ℤˣ) ^ (d+k) = (-1) ^ (2 * Fintype.card E - d + k)
  have bound : d ≤ 2 * Fintype.card E := by
    simpa [d,Fintype.card_prod,Nat.mul_comm] using p.sum_cycleType_le
  have pair : ∀ n : Nat, (-1 : ℤˣ)^n = (-1 : ℤˣ)^(n%2) := fun n => by
    conv_lhs => rw [← Nat.mod_add_div n 2,pow_add,pow_mul]; simp
  rw [pair (d+k),pair (2 * Fintype.card E - d + k)]
  congr 1
  omega

theorem betti_even [Nonempty E] (t : Perm (Dart E)) (connected : Connected t) :
    Even (Module.finrank K (walks t).H₁) := by
  let b := Module.finrank K (walks t).H₁
  let v := Fintype.card (Orbits t)
  let f := Fintype.card (Orbits (faceTurn t))
  let e := Fintype.card E
  have counts : b+v+f = e+2 := cellular_betti t connected
  have rev : sign (reverseDart E) = (-1 : ℤˣ)^e := by
    rw [reverseDart,sign_prodCongrRight]
    simp [e,sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  have signs : (-1 : ℤˣ)^f = (-1 : ℤˣ)^(v+e) := by
    rw [pow_add,← rev,← dart_sign t,← dart_sign (faceTurn t),faceTurn,map_mul]
  have par : f%2 = (v+e)%2 := by
    by_contra neq
    by_cases hf : Even f
    · have ho : Odd (v+e) := Nat.odd_iff.mpr (by rw [Nat.even_iff.mp hf] at neq; omega)
      rw [hf.neg_one_pow,ho.neg_one_pow] at signs
      exact (by decide : (1 : ℤˣ) ≠ -1) signs
    · have ho := Nat.not_even_iff_odd.mp hf
      have he : Even (v+e) := Nat.even_iff.mpr (by rw [Nat.odd_iff.mp ho] at neq; omega)
      rw [ho.neg_one_pow,he.neg_one_pow] at signs
      exact (by decide : (-1 : ℤˣ) ≠ 1) signs
  change Even b
  exact Nat.even_iff.mpr (by omega)

/-- The nonnegative integer determined by the orientable rotation and its
finite cellular first homology. -/
noncomputable def genus (t : Perm (Dart E)) := Module.finrank K (walks t).H₁ / 2

theorem genus_count [Nonempty E] (t : Perm (Dart E)) (connected : Connected t) :
    2 * genus t = Module.finrank K (walks t).H₁ ∧
    2 * genus t + Fintype.card (Orbits t) + Fintype.card (Orbits (faceTurn t)) = Fintype.card E + 2 := by
  have dim := cellular_betti t connected
  obtain ⟨n,hn⟩ := betti_even t connected
  unfold genus
  omega

end HomologicalSnark.RotationGenus
