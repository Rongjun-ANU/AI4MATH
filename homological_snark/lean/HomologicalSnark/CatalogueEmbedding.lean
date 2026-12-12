import HomologicalSnark.Catalogue22
import HomologicalSnark.Catalogue26
import HomologicalSnark.EmbeddingBetti
import Mathlib.Algebra.BigOperators.Fin

/-! The support budget excludes both larger catalogue witnesses at
first Betti number four. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory Set
open scoped Classical
noncomputable section
namespace HomologicalSnark.Singular
open Presentation Catalogue
open EmbeddingFaces (Face region Plane)

namespace SupportBudget
variable {m n b : ℕ} {G : Presentation m}

private theorem edge_sum (x : BitVec m) :
    weight x = ∑ e : Fin m, if x.getLsbD e.val then 1 else (0:ℕ) := by
  rw [Fin.sum_univ_def]
  have h (f : Fin m → Bool) (l : List (Fin m)) : (l.filter f).length =
      (l.map fun e => if f e then 1 else (0:ℕ)).sum := by
    induction l with
    | nil => simp
    | cons i l ih => cases he : f i <;> simp [he,ih,Nat.add_comm]
  exact h (fun e => x.getLsbD e.val) _

private theorem lower (bound : Bound G (n+1) b) {r : ℕ} (four : r = 4) (L : G.CycleMap r) (sf : L.SumFreeImage)
    (xs : List (BitVec m)) (nd : xs.Nodup) (len : xs.length = n+1)
    (hx : ∀ x ∈ xs, G.IsCycle x ∧ x ≠ 0 ∧ L.read x = 0) :
    b ≤ (xs.map weight).sum := by
  subst r
  exact bound L sf xs nd len hx

theorem crowded (cost : Bound G (n+1) b) (large : 2*m < b) {X : TopCat.{0}} {J : Incidence G}
    (P : Drawing J X) [Module.Finite F₂ (H₁ X)] (four : Module.finrank F₂ (H₁ X) = 4)
    (z : Fin (n+1) → G.Cycle)
    (injective : Function.Injective z) (nz : ∀ i, (z i).val ≠ 0)
    (null : ∀ i, factorClass P (z i) = 0)
    (bound : ∀ e : Fin m, (Finset.univ.filter fun i => (z i).val.getLsbD e.val = true).card ≤ 2) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧
      G.Factor c.val ∧ factorClass P a + factorClass P b = factorClass P c := by
  let v (i : Fin (n+1)) := (z i).val
  let xs := (List.finRange (n+1)).map v
  have nd : xs.Nodup := List.pairwise_map.mpr ((List.nodup_finRange (n+1)).imp
    fun ne eq => ne (injective (Subtype.ext eq)))
  have data (x) (hx : x ∈ xs) : G.IsCycle x ∧ x ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨(z i).property,nz i⟩
  have budget : (xs.map weight).sum ≤ 2*m := by
    simp only [xs,List.map_map,Function.comp_def,edge_sum]
    rw [← Fin.sum_univ_def,Finset.sum_comm]
    have cap (e : Fin m) : (∑ i, if (v i).getLsbD e.val then 1 else (0:ℕ)) ≤ 2 := by
      simpa only [Finset.sum_boole,Nat.cast_id] using
        (show (Finset.univ.filter fun i => (v i).getLsbD e.val = true).card ≤ 2 from bound e)
    exact (Finset.sum_le_sum (fun i _ => cap i)).trans (by simp [Nat.mul_comm])
  let L : G.CycleMap (Module.finrank F₂ (H₁ X)) :=
    ⟨fun a => coord (factorClass P a),fun a b => by rw [factorClass_add,coord_add]⟩
  by_contra no
  have sf : L.SumFreeImage := by
    intro x y w hx hy hw zero
    let a : G.Cycle := ⟨x,hx.isCycle⟩
    let b : G.Cycle := ⟨y,hy.isCycle⟩
    let c : G.Cycle := ⟨w,hw.isCycle⟩
    apply no
    refine ⟨a,b,c,hx,hy,hw,coord_inj ?_⟩
    rw [coord_add]
    apply BitVec.xor_eq_zero_iff.mp
    rw [show 0#(Module.finrank F₂ (H₁ X)) = (0 : BitVec (Module.finrank F₂ (H₁ X))) from
      BitVec.eq_of_toNat_eq (by simp)]
    simpa only [a,b,c,CycleMap.read,dite_eq_left hx.isCycle,dite_eq_left hy.isCycle,
      dite_eq_left hw.isCycle,L] using zero
  have zero_coord : coord (0 : H₁ X) = 0 := by
    simpa using coord_add (0 : H₁ X) 0
  have lower := lower cost four L sf xs nd (by simp [xs]) (by
    intro x hx
    refine ⟨(data _ hx).1,(data _ hx).2,?_⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    simp only [v,CycleMap.read,dite_eq_left (z i).property,L,Subtype.eta,null,zero_coord])
  omega

variable {X : TopCat.{0}} [T2Space X] [ChartedSpace Plane X] [ConnectedSpace X] [CompactSpace X]

private def delta (i j : Fin (n+1)) : F₂ := if i = j then 1 else 0

private def unitWord (i : Fin (n+1)) (j : Fin n) : F₂ := delta i j.succ - delta i 0

private theorem unit_apply (i j : Fin (n+1)) :
    Fin.cases (motive := fun _ : Fin (n+1) => F₂) (0:F₂) (unitWord i) j = delta i j - delta i 0 := by
  cases j using Fin.cases <;> simp [unitWord]

private theorem unit_ne (test : ∀ i : Fin (n+1), ∃ j : Fin n, unitWord i j ≠ 0)
    (i : Fin (n+1)) : unitWord i ≠ 0 := by
  obtain ⟨j,h⟩ := test i
  exact fun eq => h (congrFun eq j)

private theorem unit_inj
    (test : ∀ i j : Fin (n+1), i ≠ j → ∃ t : Fin n, unitWord i t ≠ unitWord j t) :
    Function.Injective (unitWord (n := n)) := by
  intro i j eq
  by_contra ne
  obtain ⟨t,h⟩ := test i j ne
  exact h (congrFun eq t)

/-- A support certificate and the Euler equation suffice to rule out a
sum-free cellular realization in first Betti number four. -/
theorem impossible [Nonempty (Fin m)] (bound : Bound G (n+1) b) (large : 2*m < b)
    (size : G.stars.length + (n+1) + 4 = m + 2)
    (nzTest : ∀ i : Fin (n+1), ∃ j : Fin n, unitWord i j ≠ 0)
    (injTest : ∀ i j : Fin (n+1), i ≠ j → ∃ t : Fin n, unitWord i t ≠ unitWord j t)
    (J : Incidence G)
    (g : realization J ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (four : Module.finrank F₂ (H₁ X) = 4) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧
      G.Factor c.val ∧ factorClass ((graphDrawing J).map g) a +
      factorClass ((graphDrawing J).map g) b = factorClass ((graphDrawing J).map g) c := by
  obtain ⟨fin,small,_,_,_,eq⟩ := cellular_embedding (Edmonds.loopless J) g inj disk
  simp only [Fintype.card_fin] at eq
  have card : Nat.card (Face (range g)) = n+1 := by omega
  let f : Fin (n+1) ≃ Face (range g) := (Finite.equivFinOfCardEq card).symm
  obtain ⟨p,hp,locality⟩ := cycle_bijection J g inj f disk
    (embedded_cycle_count J g inj disk f)
  let a (b : Fin n → F₂) := p.symm (0,b)
  have pa (b) : p (a b) = (0,b) := p.apply_symm_apply _
  let z (i : Fin (n+1)) := cycleSum (a (unitWord i)) (a 0)
  have nz (i : Fin (n+1)) : (z i).val ≠ 0 := by
    intro h
    have h' : a (unitWord i) = a 0 := Subtype.ext ((BitVec.xor_eq_zero_iff.mp h))
    have q := congrArg p h'
    rw [pa,pa] at q
    exact unit_ne nzTest i (congrArg Prod.snd q)
  have injective : Function.Injective z := by
    intro i j eq
    have bits := congrArg Subtype.val eq
    have h : a (unitWord i) = a (unitWord j) :=
      Subtype.ext ((BitVec.xor_left_inj (a 0).val).mp bits)
    have q := congrArg p h
    rw [pa,pa] at q
    exact unit_inj injTest (congrArg Prod.snd q)
  have null (i : Fin (n+1)) : factorClass ((graphDrawing J).map g) (z i) = 0 := by
    unfold z
    rw [factorClass_add,← hp,← hp,pa,pa]
    exact zero_add _
  have hit (e : Fin m) (i : Fin (n+1)) (bit : (z i).val.getLsbD e.val = true) :
      touchesEdge J g inj e (f i) := by
    by_contra no
    have same := locality (a (unitWord i)) (a 0) (by rw [pa,pa]) e (-delta i 0) (by
      intro j hj
      have ne : i ≠ j := fun eq => no (eq.symm ▸ hj)
      rw [pa,pa]
      change Fin.cases (motive := fun _ : Fin (n+1) => F₂) (0:F₂) (unitWord i) j - Fin.cases (motive := fun _ : Fin (n+1) => F₂) (0:F₂) (0 : Fin n → F₂) j = _
      have zero : Fin.cases (motive := fun _ : Fin (n+1) => F₂) (0:F₂) (0 : Fin n → F₂) j = 0 := by
        cases j using Fin.cases <;> simp
      rw [unit_apply,zero,sub_zero,show delta i j = 0 by simp [delta,ne],zero_sub])
    change ((a (unitWord i)).val ^^^ (a 0).val).getLsbD e.val = true at bit
    rw [BitVec.getLsbD_xor,same] at bit
    simp at bit
  apply crowded bound large _ four z injective nz null
  intro e
  let s := Finset.univ.filter fun i => (z i).val.getLsbD e.val = true
  let toFace (i : s) : {t // touchesEdge J g inj e t} :=
    ⟨f i.val,hit _ _ (Finset.mem_filter.mp i.property).2⟩
  have h := Nat.card_le_card_of_injective toFace (fun _ _ eq =>
    Subtype.ext (f.injective (congrArg Subtype.val eq)))
  rw [Nat.card_eq_fintype_card (α := ↥s),Fintype.card_coe] at h
  exact h.trans (touches_bound J g inj disk e)

end SupportBudget

variable {X : TopCat.{0}} [T2Space X] [ChartedSpace Plane X] [ConnectedSpace X] [CompactSpace X]

theorem hog22_cellular_embedding (J : Incidence Catalogue.Record22.graph)
    (g : realization J ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (four : Module.finrank F₂ (H₁ X) = 4) :
    ∃ a b c : Catalogue.Record22.graph.Cycle, Catalogue.Record22.graph.Factor a.val ∧ Catalogue.Record22.graph.Factor b.val ∧ Catalogue.Record22.graph.Factor c.val ∧
      factorClass ((graphDrawing J).map g) a + factorClass ((graphDrawing J).map g) b =
        factorClass ((graphDrawing J).map g) c :=
  SupportBudget.impossible (n := 8) Catalogue.Record22.support_minimum (by decide) rfl
    (by decide) (by decide) J g inj disk four

theorem hog26_cellular_embedding (J : Incidence Catalogue.Record26.graph)
    (g : realization J ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (four : Module.finrank F₂ (H₁ X) = 4) :
    ∃ a b c : Catalogue.Record26.graph.Cycle, Catalogue.Record26.graph.Factor a.val ∧ Catalogue.Record26.graph.Factor b.val ∧ Catalogue.Record26.graph.Factor c.val ∧
      factorClass ((graphDrawing J).map g) a + factorClass ((graphDrawing J).map g) b =
        factorClass ((graphDrawing J).map g) c :=
  SupportBudget.impossible (n := 10) Catalogue.Record26.support_minimum (by decide) rfl
    (by decide) (by decide) J g inj disk four

end HomologicalSnark.Singular
end
