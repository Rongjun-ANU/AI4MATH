-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Distances
import FiveCDC.Reachability
namespace FiveCDC.Parallel
open Graph
open scoped Classical
variable {n m w d : Nat} {C : Matrix (Fin m)} {L : Stars (Fin n) (Fin m)}
variable {l : List (Fin m)} {D : Record} {sizes : List Nat}
def Profile {E : Type} [Fintype E] (G : Code E) (sizes : List Nat) :=
  ∃ f : Fin sizes.length ≃ Cluster G, ∀ i, size (f i) = sizes.get i
theorem Profile.kappa_eq {E : Type} [Fintype E] {G : Code E} (h : Profile G sizes) :
    kappa G = sizes.length := by
  obtain ⟨f,_⟩ := h
  exact (Fintype.card_congr f.symm).trans (Fintype.card_fin _)

theorem partition (a : Checked L C w) (b : total (code L) ≤ w) (c : Determines L l)
    (pr : Processed w D (keyCols w C l)) (u : Narrow w D (keyCols w C l))
    (z : CensusOK w D sizes d) : Profile (code L) sizes := by
  let f := a.equiv b
  let tag := fun i : Fin w => value i.val D.tag
  let height := fun i : Fin w => value i.val D.height
  have adj := pr.criterion u a b c
  have eq (r s : Fin w) (e : Adj (f r) (f s)) : tag r = tag s := by
    obtain ⟨_,i,j,q⟩ := (adj r s).mp e
    exact pr.group.constant i j r s q
  have closed (r s : Fin w) (e : part (f r) = part (f s)) : tag r = tag s := by
    have t (x y : State (code L)) (p : Relation.ReflTransGen Adj x y) :
        tag (f.symm x) = tag (f.symm y) := by
      induction p with
      | refl => rfl
      | tail _ q ih => exact ih.trans (eq _ _ (by simpa using q))
    simpa using t _ _ ((connected_iff _ _).mp e)
  choose root hr using fun i => z.unique i
  have root_tag (i) : tag (root i) = i.val := ((hr i (root i)).mpr rfl).1
  have reaches (i : Fin sizes.length) (r : Fin w) (v : tag r = i.val) :
      part (f r) = part (f (root i)) := by
    suffices ∀ t : Nat, ∀ r : Fin w, height r < t → tag r = i.val →
        part (f r) = part (f (root i)) from this _ r (Nat.lt_succ_self _) v
    intro t
    induction t with
    | zero => intro r h; omega
    | succ t ih =>
      intro r ht q
      rcases pr.group.descend r with p | ⟨s,j,k,g,y⟩
      · rw [(hr i r).mp ⟨q,p⟩]
      change height s < height r at y
      have edge : Adj (f r) (f s) := (adj _ _).mpr
        ⟨fun e => (ne_of_lt y) (congrArg height e.symm),j,k,g⟩
      exact ((connected_iff _ _).mpr (.single edge)).trans
        (ih s (by omega) ((eq _ _ edge).symm.trans q))
  let g := fun i => part (f (root i))
  have iff (i : Fin sizes.length) (r : Fin w) : part (f r) = g i ↔ tag r = i.val :=
    ⟨fun t => (closed _ _ t).trans (root_tag i),reaches i r⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j e
      exact Fin.ext ((root_tag i).symm.trans ((iff j _).mp e))
    intro t
    obtain ⟨r,p⟩ := f.surjective (state t.out)
    have q : part (f r) = t := by rw [p,part_state]; exact t.out_eq
    exact ⟨⟨tag r,z.range r⟩,(reaches _ _ rfl).symm.trans q⟩
  refine ⟨Equiv.ofBijective _ bij,fun i => ?_⟩
  change size (g i) = _
  rw [size,← Equiv.sum_comp f,← z.qty i,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro r _
  simp only [iff i r,tag]
end FiveCDC.Parallel
