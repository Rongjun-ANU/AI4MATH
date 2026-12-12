import HomologicalSnark.DualWalks
import HomologicalSnark.PolygonWinding
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The kernel on graph cycles for an arbitrary oriented system of face polygons.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory
open scoped Simplicial
namespace HomologicalSnark.Singular.OrientedPolygons
open Presentation Winding DualWalks

/-- Cyclic lists of sides exhaust the two oppositely directed darts of each edge. -/
structure SideLists (E F : Type) where
  length : F → Nat
  side : (Σ f : F, Fin (length f)) ≃ (E × Fin 2)

abbrev Scheme (m : Nat) (F : Type) := SideLists (Fin m) F

def label (S : SideLists E F) (s : E × Fin 2) : F := (S.side.symm s).1
def successor (S : SideLists E F) : Equiv.Perm (E × Fin 2) :=
  S.side.symm.trans ((Equiv.sigmaCongrRight (fun f => finRotate (S.length f))).trans S.side)
def forward (s : E × Fin 2) := decide (s.2 = 1)

theorem same_face (S : SideLists E F) (s : E × Fin 2) : label S (successor S s) = label S s := by
  simp [label,successor]

private def increment (w : E → ℤ) (s : E × Fin 2) := if forward s then w s.1 else -w s.1
private def prefixSum (v : Fin n → ℤ) (k : Nat) := ∑ j, if j.val < k then v j else 0

private theorem integrate (v : Fin n → ℤ) (zero : ∑ j, v j = 0) (i : Fin n) :
    prefixSum v ((finRotate n i).val) = prefixSum v i.val + v i := by
  have add (j : Fin n) : prefixSum v (j.val+1) = prefixSum v j.val + v j := by
    have term (t : Fin n) : (if t.val < j.val+1 then v t else 0) =
        (if t.val < j.val then v t else 0) + (if t = j then v j else 0) := by
      by_cases lt : t.val < j.val
      · simp [lt,Nat.lt_succ_of_lt lt,Fin.ne_of_lt lt]
      · by_cases eq : t = j
        · simp [eq]
        · have diff : t.val ≠ j.val := fun h => eq (Fin.ext h)
          simp [lt,eq,show ¬ t.val < j.val+1 by omega]
    unfold prefixSum
    rw [Finset.sum_congr rfl (fun t _ => term t),Finset.sum_add_distrib]; simp
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨j,hj⟩ := i
    by_cases lt : j < n
    · rw [finRotate_of_lt lt]; exact add ⟨j,hj⟩
    · have eq : j = n := by omega
      subst j
      have h := add (Fin.last n)
      have total : prefixSum v (n+1) = 0 :=
        (Finset.sum_congr rfl (fun t _ => ite_eq_left t.isLt)).trans zero
      rw [finRotate_last']
      calc prefixSum v 0 = 0 := by simp [prefixSum]
           _ = _ := total.symm.trans h

variable [Fintype E] [Fintype F] [DecidableEq F]

private theorem face_sum (S : SideLists E F) (w : E → ℤ) (f : F) :
    ∑ j : Fin (S.length f), increment w (S.side ⟨f,j⟩) =
      div (fun e => label S (e,0)) (fun e => label S (e,1)) w f := by
  let term (s : E × Fin 2) := if label S s = f then increment w s else 0
  have byFace (k : F) : (∑ j : Fin (S.length k), term (S.side ⟨k,j⟩)) =
      if k = f then ∑ j : Fin (S.length f), increment w (S.side ⟨f,j⟩) else 0 := by
    by_cases eq : k = f
    · subst k; simp [term,label]
    · simp [term,label,eq]
  have eq := Equiv.sum_comp S.side term
  rw [Fintype.sum_sigma] at eq
  simp only [byFace] at eq
  rw [Finset.sum_ite_eq'] at eq
  have edge (e : E) : (∑ i : Fin 2, term (e,i)) =
      (if label S (e,1) = f then w e else 0) - (if label S (e,0) = f then w e else 0) := by
    rw [Fin.sum_univ_two]
    by_cases a : label S (e,0) = f <;> by_cases b : label S (e,1) = f <;>
      simp [term,increment,forward,a,b]
  simpa only [Finset.mem_univ,ite_true,Fintype.sum_prod_type,edge,Finset.sum_sub_distrib,div] using eq

theorem compatible_of_circulation (S : SideLists E F) (w : E → ℤ)
    (balanced : ∀ f, div (fun e => label S (e,0)) (fun e => label S (e,1)) w f = 0) :
    ∃ r, Compatible (successor S) forward w r := by
  let v (f : F) (j : Fin (S.length f)) := increment w (S.side ⟨f,j⟩)
  let rad (s : E × Fin 2) := prefixSum (v (S.side.symm s).1) (S.side.symm s).2.val
  refine ⟨rad,fun s => ?_⟩
  obtain ⟨⟨f,j⟩,rfl⟩ := S.side.surjective s
  have eq := integrate (v f) ((face_sum S w f).trans (balanced f)) j
  change (if forward _ then rad (successor S _) - rad _ else rad _ - rad (successor S _)) = _
  have value (p : Σ f : F, Fin (S.length f)) : rad (S.side p) = prefixSum (v p.1) p.2.val := by
    unfold rad; rw [Equiv.symm_apply_apply]
  have step : successor S (S.side ⟨f,j⟩) = S.side ⟨f,finRotate (S.length f) j⟩ := by simp [successor]
  rw [step,value,value]
  change prefixSum (v f) _ = prefixSum (v f) _ + increment w (S.side ⟨f,j⟩) at eq
  cases h : forward (S.side ⟨f,j⟩) <;> simp only [increment,h,ite_true,ite_false,Bool.false_eq_true] at eq ⊢ <;> omega

noncomputable def drawing {G : Presentation m} (I : Incidence G) (S : Scheme m F) :=
  (graphDrawing I).map (Polygon.graphMap (interval I.ends) (successor S) forward)

/-- A graph cycle is zero in the actual singular homology of the polygonal
quotient exactly when it is the mod-two boundary of a set of faces. -/
theorem kernel_iff_cut {G : Presentation m} (I : Incidence G) (S : Scheme m F) (z : G.Cycle) :
    factorClass (drawing I S) z = 0 ↔
      IsCut (fun e => label S (e,0)) (fun e => label S (e,1)) (fun e => z.val.getLsbD e.val) := by
  constructor
  · intro zero
    by_contra no
    obtain ⟨w,flow,nz⟩ := exists_detecting_circulation _ _ _ no
    obtain ⟨r,h⟩ := compatible_of_circulation S w flow
    exact detects I (successor S) forward w r h z nz zero
  · rintro ⟨u,hu⟩
    obtain ⟨c,hc⟩ := (Polygon.triangles (interval I.ends) (successor S) forward (label S) (same_face S)).fills u
    apply factorClass_zero_of_boundary _ z c
    rw [hc,edgeChain_eq_sum]
    apply Finset.sum_congr rfl
    intro e _
    exact congrArg (fun b : Bool => if b then (Sing _).ιChainComplex ((drawing I S).edge e) else 0) (hu e)

/-- The same kernel in an ambient space presented by a homeomorphism from
the polygon gluing. No computation of the ambient Betti number is needed. -/
theorem kernel_iff_cut_of_iso {G : Presentation m} (I : Incidence G) (S : Scheme m F)
    {X : TopCat.{0}} (h : Polygon.space (interval I.ends) (successor S) forward ≅ X)
    (z : G.Cycle) : factorClass ((drawing I S).map h.hom) z = 0 ↔
      IsCut (fun e => label S (e,0)) (fun e => label S (e,1)) (fun e => z.val.getLsbD e.val) := by
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F₂) 1).obj coeff
  rw [← kernel_iff_cut I S z,← factorClass_natural]
  change (H.mapIso h).hom _ = 0 ↔ _
  constructor
  · intro zero
    exact (H.mapIso h).toLinearEquiv.injective (zero.trans (map_zero (H.mapIso h).toLinearEquiv).symm)
  · intro zero; rw [zero,map_zero]

end HomologicalSnark.Singular.OrientedPolygons
