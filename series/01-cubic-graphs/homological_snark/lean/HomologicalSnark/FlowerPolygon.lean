import HomologicalSnark.OrientedPolygons
import HomologicalSnark.FlowerSingularFaces

/-! The graph-cycle kernel in singular homology of oriented Flower polygons.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory
open scoped Simplicial
namespace HomologicalSnark.FlowerSingular
open FlowerCells FlowerCells.Cellular Singular Singular.OrientedPolygons

private theorem bits_injective {a b : Space k} (same : ∀ e, edgeBit a e = edgeBit b e) : a = b := by
  apply Subtype.ext
  apply List.ext_getElem (a.property.1.trans b.property.1.symm)
  intro i ha hb
  let idx : Fin k := ⟨i,a.property.1 ▸ ha⟩
  have links : a.val[i].link = b.val[i].link := by
    apply BitVec.eq_of_getLsbD_eq
    exact fun j h => same (idx,false,⟨j,h⟩)
  have spokes : a.val[i].spoke = b.val[i].spoke := by
    apply BitVec.eq_of_getLsbD_eq
    exact fun j h => same (idx,true,⟨j,h⟩)
  exact congrArg₂ Cell.mk links spokes

variable {k : Nat} [NeZero k]

/-- A cycle in an oriented polygon system on the Flower edges vanishes in
singular homology exactly when its two incident face coefficients differ on it. -/
theorem flower_kernel_iff_cut [Fintype F] [DecidableEq F] (S : SideLists (Edge k) F) (a : Space k) :
    let g := Polygon.graphMap (interval (ends k)) (successor S) forward
    flowerClass g a = 0 ↔ DualWalks.IsCut (fun e => label S (e,0)) (fun e => label S (e,1)) (edgeBit a) := by
  let g := Polygon.graphMap (interval (ends k)) (successor S) forward
  constructor
  · intro zero
    by_contra no
    obtain ⟨w,bal,nz⟩ := DualWalks.exists_detecting_circulation _ _ _ no
    obtain ⟨r,hr⟩ := compatible_of_circulation S w bal
    let h := Winding.onPolygon (ends k) (successor S) forward w r hr
    have winds (e : Edge k) : Winding.winding (edgePath (g ≫ h) e) = w e := by
      have path : edgePath (g ≫ h) e = ⟨Winding.loop (w e)⟩ :=
        congrArg ULift.up (Winding.polygon_edge _ _ _ _ _ hr e)
      rw [path,Winding.winding_loop]
    have trivial := (flowerClass_natural g h a).symm
    rw [show flowerClass g a = 0 from zero,map_zero] at trivial
    have pair : Winding.onHomology (flowerClass (g ≫ h) a) =
        ((∑ e, if edgeBit a e then Winding.winding (edgePath (g ≫ h) e) else 0 : ℤ) : F₂) :=
      Winding.onHomology_edges _ _ _ _ (walkChain_eq_edges _ a)
    simp only [trivial,map_zero,winds] at pair
    exact nz pair.symm
  · rintro ⟨u,h⟩
    obtain ⟨c,hc⟩ := (Polygon.triangles (interval (ends k)) (successor S) forward (label S) (same_face S)).fills u
    apply flowerClass_zero_of_boundary _ a c
    simpa only [h,edgePath] using hc.symm

omit [NeZero k] in
private theorem class_eq_iff_boundary (M : FaceMap k F) (a b : Space k) :
    faceClass M a = faceClass M b ↔ ∃ u, addCycles a b = boundaryCycle M u := by
  rw [class_eq_iff]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,Subtype.ext ?_⟩
    apply List.ext_getElem ((addCycles a b).property.1.trans (boundaryCycle M u).property.1.symm)
    intro i hi _
    let j : Fin k := ⟨i,(addCycles a b).property.1 ▸ hi⟩
    have atI := hu j
    change cellXor (a.val[j.val]'_) (b.val[j.val]'_) = (M.petals[j.val]'_).eval u at atI
    simpa [addCycles,edgeXor,boundaryCycle,FaceMap.boundary,j] using atI
  · rintro ⟨u,h⟩
    refine ⟨u,fun j => ?_⟩
    have atI := congrArg (fun t : Space k => t.val[j.val]'(t.property.1.symm ▸ j.isLt)) h
    change cellXor (a.val[j.val]'_) (b.val[j.val]'_) = (M.petals[j.val]'_).eval u
    simpa [addCycles,edgeXor,boundaryCycle,FaceMap.boundary] using atI

/-- Two graph cycles have the same singular class exactly when their cellular
classes agree, with no dimension or generation assumption on the target. -/
theorem flower_classes_eq_iff [Fintype F] [DecidableEq F] (S : SideLists (Edge k) F)
    (M : FaceMap k F) (labels : ∀ s, label S s = faceLabel M s) (a b : Space k) :
    let g := Polygon.graphMap (interval (ends k)) (successor S) forward
    flowerClass g a = flowerClass g b ↔ faceClass M a = faceClass M b := by
  intro g
  have vanish : flowerClass g a = flowerClass g b ↔ flowerClass g (addCycles a b) = 0 := by
    rw [flowerClass_add]
    constructor
    · intro h
      rw [h,add_self_mod_two]
    · intro h
      calc flowerClass g a = flowerClass g a + (flowerClass g b + flowerClass g b) := by
             rw [add_self_mod_two,add_zero]
           _ = flowerClass g b := by rw [← add_assoc,h,zero_add]
  refine (vanish.trans (flower_kernel_iff_cut S (addCycles a b))).trans ?_
  rw [class_eq_iff_boundary]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,bits_injective fun e => ?_⟩
    rw [hu,boundary_edgeBit]
    exact congrArg₂ (fun x y => u x ^^ u y) (labels (e,0)) (labels (e,1))
  · rintro ⟨u,h⟩
    refine ⟨u,fun e => ?_⟩
    rw [h,boundary_edgeBit]
    exact congrArg₂ (fun x y => u x ^^ u y) (labels (e,0)).symm (labels (e,1)).symm

theorem flower_sum_free_iff_polygon [Fintype F] [DecidableEq F] (S : SideLists (Edge k) F)
    (M : FaceMap k F) (labels : ∀ s, label S s = faceLabel M s) :
    let g := Polygon.graphMap (interval (ends k)) (successor S) forward
    (∀ a b c : Space k, Factor a.val → Factor b.val → Factor c.val →
      flowerClass g a + flowerClass g b ≠ flowerClass g c) ↔ HasSumFreeImage M := by
  intro g
  have eq (a b c : Space k) : flowerClass g a + flowerClass g b = flowerClass g c ↔
      faceClass M (addCycles a b) = faceClass M c := by
    simpa only [flowerClass_add] using flower_classes_eq_iff S M labels (addCycles a b) c
  constructor <;> intro sf a b c ha hb hc h
  · exact sf a b c ha hb hc ((eq a b c).mpr h)
  · exact sf a b c ha hb hc ((eq a b c).mp h)

/-- Singular two-face criterion for every oriented Flower polygon presentation. -/
theorem flower_two_face_singular_iff [Fintype F] [DecidableEq F] (S : SideLists (Edge k) F)
    (M : FaceMap k F) (labels : ∀ s, label S s = faceLabel M s) (large : 5 ≤ k) (odd : k%2 = 1)
    (a b : F) (ab : a ≠ b) (two : ∀ f, f = a ∨ f = b) :
    let g := Polygon.graphMap (interval (ends k)) (successor S) forward
    (∀ x y z : Space k, Factor x.val → Factor y.val → Factor z.val →
      flowerClass g x + flowerClass g y ≠ flowerClass g z) ↔
        totalParity (M.boundary fun f => decide (f = a)) = true :=
  (flower_sum_free_iff_polygon S M labels).trans (two_faces_sum_free_iff M large odd a b ab two)

end HomologicalSnark.FlowerSingular
