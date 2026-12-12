import HomologicalSnark.CircleWinding
import HomologicalSnark.PolygonRealization

/-! Integer edge weights as circle-valued maps on a polygonal realization.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory Convexity
open scoped Simplicial

namespace HomologicalSnark.Singular.Winding
open Presentation

private noncomputable abbrev Δ (n : Nat) : TopCat.{0} := SimplexCategory.toTop.obj ⦋n⦌

/-- Barycentric interpolation in the universal cover of the circle. -/
private noncomputable def interpolate (a : Fin (n+1) → ℤ) : C(Simplex n,ℝ) where
  toFun x := x.weights.sum fun i t => t * a i
  continuous_toFun := by
    have finite (x : Simplex n) := Finsupp.sum_fintype x.weights
      (fun i (t : ℝ) => t * (a i : ℝ)) (fun _ => zero_mul _)
    simp only [finite]
    fun_prop

private theorem interpolate_vertex (a : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    interpolate a (StdSimplex.single i) = (a i : ℝ) := by simp [interpolate]

private theorem interpolate_face (a : Fin (n+2) → ℤ) (i : Fin (n+2)) (t : Simplex n) :
    interpolate a (StdSimplex.map i.succAbove t) = interpolate (fun j => a (i.succAbove j)) t := by
  simp only [interpolate,ContinuousMap.coe_mk,StdSimplex.weights_map]
  exact Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])

private theorem interpolate_shift (a : Fin (n+1) → ℤ) (k : ℤ) (t : Simplex n) :
    interpolate (fun j => a j + k) t = interpolate a t + k := by
  simp only [interpolate,ContinuousMap.coe_mk,Int.cast_add,mul_add,Finsupp.sum_add]
  have h := congrArg (fun x : ℝ => x * (k : ℝ)) t.total
  apply congrArg (_ + ·)
  simpa only [Finsupp.sum,Finset.sum_mul,one_mul] using h

noncomputable def affine (a : Fin (n+1) → ℤ) : Δ n ⟶ circleSpace :=
  TopCat.ofHom ⟨fun t => ((interpolate a t.down : ℝ) : Circle),
    (AddCircle.continuous_mk' _).comp ((interpolate a).continuous.comp continuous_uliftDown)⟩

private theorem affine_face (a : Fin (n+2) → ℤ) (i : Fin (n+2)) :
    SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ affine a = affine (fun j => a (i.succAbove j)) := by
  apply ConcreteCategory.hom_ext
  intro t
  exact congrArg ((↑) : ℝ → Circle) (interpolate_face a i t.down)

private theorem affine_shift (a : Fin (n+1) → ℤ) (k : ℤ) :
    affine (fun j => a j + k) = affine a := by
  apply ConcreteCategory.hom_ext
  intro t
  change ((interpolate _ t.down : ℝ) : Circle) = _
  rw [interpolate_shift,AddCircle.coe_add]
  have hz : ((k : ℝ) : Circle) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by simp [zsmul_eq_mul]⟩
  rw [hz,add_zero]
  rfl

noncomputable def loop (k : ℤ) : Δ 1 ⟶ circleSpace :=
  affine (fun j => if j = 0 then 0 else k)

private theorem affine_edge (a : Fin 2 → ℤ) : affine a = loop (a 1 - a 0) := by
  let b (j : Fin 2) : ℤ := if j = 0 then 0 else a 1 - a 0
  have h : a = fun j => b j + a 0 := by funext j; fin_cases j <;> simp [b]
  exact (congrArg affine h).trans (affine_shift b (a 0))

theorem winding_loop (k : ℤ) : winding ⟨loop k⟩ = k := by
  apply (winding_eq (⟨loop k⟩ : (Sing circleSpace) _⦋1⦌)
    (interpolate (fun j : Fin 2 => if j = 0 then 0 else k)) (fun _ => rfl)).trans
  simp [interpolate_vertex]

private theorem loop_endpoint (k : ℤ) (i : Fin 2) :
    SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ loop k = affine (fun _ : Fin 1 => 0) := by
  rw [loop,affine_face]
  let c := if i.succAbove (0 : Fin 1) = 0 then (0 : ℤ) else k
  have h (j : Fin 1) : (if i.succAbove j = 0 then (0 : ℤ) else k) = 0 + c := by
    rw [Subsingleton.elim j 0,zero_add]
  simpa only [← funext h] using affine_shift (fun _ : Fin 1 => 0) c

noncomputable def onGraph {V E : Type} (ends : E → Fin 2 → V) (w : E → ℤ) : graphSpace ends ⟶ circleSpace :=
  graphDesc ends (fun _ => affine (fun _ : Fin 1 => 0)) (fun e => loop (w e)) (fun e => loop_endpoint (w e))

private theorem graph_edge {V E : Type} (ends : E → Fin 2 → V) (w : E → ℤ) (e : E) :
    (interval ends e).down ≫ onGraph ends w = loop (w e) := interval_graphDesc .. 

/-- The two radii of a triangle carry integer vertex values. Their ordered
difference is the weight of its outer edge, with either traversal direction. -/
def Compatible {E : Type} (next : Equiv.Perm (E × Fin 2)) (flip : E × Fin 2 → Bool)
    (w : E → ℤ) (r : E × Fin 2 → ℤ) : Prop :=
  ∀ s, (if flip s then r (next s) - r s else r s - r (next s)) = w s.1

noncomputable def onPolygon {V E : Type} (ends : E → Fin 2 → V)
    (next : Equiv.Perm (E × Fin 2)) (flip : E × Fin 2 → Bool)
    (w : E → ℤ) (r : E × Fin 2 → ℤ) (h : Compatible next flip w r) :
    Polygon.space (interval ends) next flip ⟶ circleSpace := by
  let v (s : E × Fin 2) (j : Fin 3) : ℤ :=
    if j = 0 then 0 else if decide (j = 1) ^^ flip s then r (next s) else r s
  refine Polygon.desc _ _ _ (onGraph ends w) (fun s => loop (r s)) (fun s => affine (v s)) ?_
  intro s i
  rw [affine_face,affine_edge]
  have eq := h s
  fin_cases i <;> cases b : flip s <;>
    simp [Polygon.radiusIndex,v,Fin.succAbove,b,graph_edge] at eq ⊢ <;>
    exact congrArg loop eq

theorem polygon_edge {V E : Type} (ends : E → Fin 2 → V)
    (next : Equiv.Perm (E × Fin 2)) (flip : E × Fin 2 → Bool)
    (w : E → ℤ) (r : E × Fin 2 → ℤ) (h : Compatible next flip w r) (e : E) :
    (interval ends e).down ≫ Polygon.graphMap (interval ends) next flip ≫ onPolygon ends next flip w r h =
      loop (w e) := by
  rw [onPolygon,Polygon.graphMap_desc,graph_edge]

/-- A nonzero winding pairing detects a nonzero singular class in the polygon
quotient, with no assumption on its Betti number or its generators. -/
theorem detects {G : Presentation m} (I : Incidence G)
    (next : Equiv.Perm (Fin m × Fin 2)) (flip : Fin m × Fin 2 → Bool)
    (w : Fin m → ℤ) (r : Fin m × Fin 2 → ℤ) (h : Compatible next flip w r)
    (z : G.Cycle) (nz : (weightSum w z.val : F₂) ≠ 0) :
    factorClass ((graphDrawing I).map (Polygon.graphMap (interval I.ends) next flip)) z ≠ 0 := by
  let P := (graphDrawing I).map (Polygon.graphMap (interval I.ends) next flip)
  let f := onPolygon I.ends next flip w r h
  have edge (e : Fin m) : winding ((P.map f).edge e) = w e := by
    have path : (P.map f).edge e = ⟨loop (w e)⟩ := by
      apply congrArg ULift.up
      change ((interval I.ends e).down ≫ _) ≫ f = _
      rw [Category.assoc,polygon_edge]
    rw [path,winding_loop]
  intro zero
  have trivial := (factorClass_natural P f z).symm
  rw [show factorClass P z = 0 from zero,map_zero] at trivial
  apply nz
  have pair := onHomology_factor (P.map f) z
  rw [funext edge,trivial,map_zero] at pair
  exact pair.symm

end HomologicalSnark.Singular.Winding
