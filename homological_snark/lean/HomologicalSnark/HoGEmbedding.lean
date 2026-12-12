import HomologicalSnark.HoGWeights
import HomologicalSnark.EmbeddingBetti
import Mathlib.Algebra.BigOperators.Fin

/-! The House of Graphs witness has no sum-free cellular realization
at first Betti number four. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory Set
open scoped Classical
noncomputable section
namespace HomologicalSnark.Singular
open Presentation NamedExamples NamedExamples.HoG
open EmbeddingFaces (Face region Plane)

private theorem hog_weight_sum (x : Mask) :
    weight x = ∑ e : Fin 30, if x.getLsbD e.val then 1 else (0:ℕ) := by
  rw [Fin.sum_univ_def]
  have h (f : Fin 30 → Bool) (l : List (Fin 30)) : (l.filter f).length =
      (l.map fun e => if f e then 1 else (0:ℕ)).sum := by
    induction l with
    | nil => simp
    | cons i l ih => cases he : f i <;> simp [he,ih,Nat.add_comm]
  exact h (fun e => x.getLsbD e.val) _

private theorem hog_budget {r : ℕ} (four : r = 4) (L : hog20.CycleMap r) (sf : L.SumFreeImage)
    (xs : List Mask) (nd : xs.Nodup) (len : xs.length = 8)
    (hx : ∀ x ∈ xs, hog20.IsCycle x ∧ x ≠ 0 ∧ L.read x = 0) :
    63 ≤ (xs.map weight).sum := by
  subst r
  exact weight_bound L sf xs nd len hx

theorem eight_null_cycles {X : TopCat.{0}} {J : Incidence hog20}
    (P : Drawing J X) [Module.Finite F₂ (H₁ X)] (four : Module.finrank F₂ (H₁ X) = 4)
    (z : Fin 8 → hog20.Cycle)
    (injective : Function.Injective z) (nz : ∀ i, (z i).val ≠ 0)
    (null : ∀ i, factorClass P (z i) = 0)
    (bound : ∀ e : Fin 30, (Finset.univ.filter fun i => (z i).val.getLsbD e.val = true).card ≤ 2) :
    ∃ a b c : hog20.Cycle, hog20.Factor a.val ∧ hog20.Factor b.val ∧
      hog20.Factor c.val ∧ factorClass P a + factorClass P b = factorClass P c := by
  let v (i : Fin 8) := (z i).val
  let xs := (List.finRange 8).map v
  have nd : xs.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 8).imp
    fun ne eq => ne (injective (Subtype.ext eq)))
  have data (x) (hx : x ∈ xs) : hog20.IsCycle x ∧ x ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨(z i).property,nz i⟩
  have budget : (xs.map weight).sum ≤ 60 := by
    simp only [xs,List.map_map,Function.comp_def,hog_weight_sum]
    rw [← Fin.sum_univ_def,Finset.sum_comm]
    have cap (e : Fin 30) : (∑ i, if (v i).getLsbD e.val then 1 else (0:ℕ)) ≤ 2 := by
      simpa only [Finset.sum_boole,Nat.cast_id] using
        (show (Finset.univ.filter fun i => (v i).getLsbD e.val = true).card ≤ 2 from bound e)
    exact (Finset.sum_le_sum (fun i _ => cap i)).trans (by simp)
  let L : hog20.CycleMap (Module.finrank F₂ (H₁ X)) :=
    ⟨fun a => coord (factorClass P a),fun a b => by rw [factorClass_add,coord_add]⟩
  by_contra no
  have sf : L.SumFreeImage := by
    intro x y w hx hy hw zero
    let a : hog20.Cycle := ⟨x,hx.isCycle⟩
    let b : hog20.Cycle := ⟨y,hy.isCycle⟩
    let c : hog20.Cycle := ⟨w,hw.isCycle⟩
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
  have lower := hog_budget four L sf xs nd (by simp [xs]) (by
    intro x hx
    refine ⟨(data _ hx).1,(data _ hx).2,?_⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    simp only [v,CycleMap.read,dite_eq_left (z i).property,L,Subtype.eta,null,zero_coord])
  omega

variable {X : TopCat.{0}} [T2Space X] [ChartedSpace Plane X] [ConnectedSpace X] [CompactSpace X]

private def hogDelta (i j : Fin 8) : F₂ := if i = j then 1 else 0

private def hogUnit (i : Fin 8) (j : Fin 7) : F₂ := hogDelta i j.succ - hogDelta i 0

private theorem hog_unit_apply (i j : Fin 8) :
    Fin.cases (motive := fun _ : Fin 8 => F₂) (0:F₂) (hogUnit i) j = hogDelta i j - hogDelta i 0 := by
  cases j using Fin.cases <;> simp [hogUnit]

private theorem hog_unit_ne (i : Fin 8) : hogUnit i ≠ 0 := by
  have : ∀ i : Fin 8, ∃ j : Fin 7, hogUnit i j ≠ 0 := by decide
  obtain ⟨j,h⟩ := this i
  exact fun eq => h (congrFun eq j)

private theorem hog_unit_inj : Function.Injective hogUnit := by
  have : ∀ i j : Fin 8, i ≠ j → ∃ t : Fin 7, hogUnit i t ≠ hogUnit j t := by decide
  intro i j eq
  by_contra ne
  obtain ⟨t,h⟩ := this i j ne
  exact h (congrFun eq t)

/-- The eight choices of a distinguished face, modulo the
one constant relation, produce eight distinct nonzero graph cycles.
Each bounds in the ambient surface and uses only edges incident with
that face. This suffices for the checked packing obstruction. -/
theorem hog20_cellular_embedding (J : Incidence hog20)
    (g : realization J ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (four : Module.finrank F₂ (H₁ X) = 4) :
    ∃ a b c : hog20.Cycle, hog20.Factor a.val ∧ hog20.Factor b.val ∧
      hog20.Factor c.val ∧ factorClass ((graphDrawing J).map g) a +
      factorClass ((graphDrawing J).map g) b = factorClass ((graphDrawing J).map g) c := by
  obtain ⟨fin,small,_,_,_,eq⟩ := cellular_embedding (Edmonds.loopless J) g inj disk
  simp only [Fintype.card_fin,show hog20.stars.length = 20 from rfl] at eq
  have card : Nat.card (Face (range g)) = 8 := by omega
  let f : Fin (7+1) ≃ Face (range g) := (Finite.equivFinOfCardEq card).symm
  obtain ⟨p,hp,locality⟩ := cycle_bijection J g inj f disk
    (embedded_cycle_count J g inj disk f)
  let a (b : Fin 7 → F₂) := p.symm (0,b)
  have pa (b) : p (a b) = (0,b) := p.apply_symm_apply _
  let z (i : Fin 8) := cycleSum (a (hogUnit i)) (a 0)
  have nz (i : Fin 8) : (z i).val ≠ 0 := by
    intro h
    have h' : a (hogUnit i) = a 0 := Subtype.ext ((BitVec.xor_eq_zero_iff.mp h))
    have q := congrArg p h'
    rw [pa,pa] at q
    exact hog_unit_ne i (congrArg Prod.snd q)
  have injective : Function.Injective z := by
    intro i j eq
    have bits := congrArg Subtype.val eq
    have h : a (hogUnit i) = a (hogUnit j) :=
      Subtype.ext ((BitVec.xor_left_inj (a 0).val).mp bits)
    have q := congrArg p h
    rw [pa,pa] at q
    exact hog_unit_inj (congrArg Prod.snd q)
  have null (i : Fin 8) : factorClass ((graphDrawing J).map g) (z i) = 0 := by
    unfold z
    rw [factorClass_add,← hp,← hp,pa,pa]
    exact zero_add _
  have hit (e : Fin 30) (i : Fin 8) (bit : (z i).val.getLsbD e.val = true) :
      touchesEdge J g inj e (f i) := by
    by_contra no
    have same := locality (a (hogUnit i)) (a 0) (by rw [pa,pa]) e (-hogDelta i 0) (by
      intro j hj
      have ne : i ≠ j := fun eq => no (eq.symm ▸ hj)
      rw [pa,pa]
      change Fin.cases (motive := fun _ : Fin 8 => F₂) (0:F₂) (hogUnit i) j - Fin.cases (motive := fun _ : Fin 8 => F₂) (0:F₂) (0 : Fin 7 → F₂) j = _
      have zero : Fin.cases (motive := fun _ : Fin 8 => F₂) (0:F₂) (0 : Fin 7 → F₂) j = 0 := by
        cases j using Fin.cases <;> simp
      rw [hog_unit_apply,zero,sub_zero,show hogDelta i j = 0 by simp [hogDelta,ne],zero_sub])
    change ((a (hogUnit i)).val ^^^ (a 0).val).getLsbD e.val = true at bit
    rw [BitVec.getLsbD_xor,same] at bit
    simp at bit
  apply eight_null_cycles _ four z injective nz null
  intro e
  let s := Finset.univ.filter fun i => (z i).val.getLsbD e.val = true
  let toFace (i : s) : {t // touchesEdge J g inj e t} :=
    ⟨f i.val,hit _ _ (Finset.mem_filter.mp i.property).2⟩
  have h := Nat.card_le_card_of_injective toFace (fun _ _ eq =>
    Subtype.ext (f.injective (congrArg Subtype.val eq)))
  rw [Nat.card_eq_fintype_card (α := ↥s),Fintype.card_coe] at h
  exact h.trans (touches_bound J g inj disk e)

end HomologicalSnark.Singular
end
