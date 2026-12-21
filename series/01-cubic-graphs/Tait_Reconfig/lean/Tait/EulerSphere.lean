import Tait.BinaryFields
import Tait.SphereParity

namespace Tait.Sphere
open Tait.BinaryFields

/-- A finite connected oriented cubic cellulation in the usual incidence
description. Its Euler characteristic is two. Faces and graph elements are
enumerated without repetition. Connectivity is expressed by vertex cuts:
a binary vertex function constant on every edge is constant everywhere. -/
structure PlaneMap (V F E : Type) extends Mesh F E where
  vertices : List V
  edges : List E
  rootFace : F
  otherFaces : List F
  vertexOnce : vertices.Nodup
  edgeOnce : edges.Nodup
  faceOnce : (rootFace::otherFaces).Nodup
  allVertices : ∀ v, v ∈ vertices
  allEdges : ∀ e, e ∈ edges
  allFaces : ∀ f, f ∈ rootFace::otherFaces
  triangle : V → Triangle F E
  triangleList : triangles = vertices.map triangle
  usedFace : ∀ f, ∃ v, f = (triangle v).faces.a ∨ f = (triangle v).faces.b ∨ f = (triangle v).faces.c
  primalEnds : E → V × V
  portsMatch : (vertices.flatMap (fun v => let t := (triangle v).edges
      [(v,t.a),(v,t.b),(v,t.c)])).Perm
    (edges.flatMap (fun e => [((primalEnds e).1,e),((primalEnds e).2,e)]))
  connected : ∀ h : V → Bool, (∀ e, h (primalEnds e).1 = h (primalEnds e).2) → ∀ u v, h u = h v
  euler : vertices.length + (rootFace::otherFaces).length = edges.length + 2

namespace PlaneMap

theorem triangle_mem (m : PlaneMap V F E) (v : V) : m.triangle v ∈ m.triangles := by
  rw [m.triangleList]; exact List.mem_map.mpr ⟨v,m.allVertices v,rfl⟩

theorem twice (m : PlaneMap V F E) :
    (m.triangles.flatMap fun t => [t.edges.a,t.edges.b,t.edges.c]).Perm
      (m.edges.flatMap fun e => [e,e]) := by
  have h := m.portsMatch.map Prod.snd
  simpa [m.triangleList,List.flatMap_map,List.map_flatMap,Function.comp_def] using h

def difference (ends : E → A × A) (f : A → Bool) (e : E) :=
  f (ends e).1 != f (ends e).2

def boundary (m : PlaneMap V F E) (z : E → Bool) (v : V) :=
  let p := (m.triangle v).edges
  (z p.a != z p.b) != z p.c

private theorem local_faces (m : PlaneMap V F E) (f : F → Bool)
    (same : ∀ e, f (m.ends e).1 = f (m.ends e).2) (v : V) :
    let t := m.triangle v
    (f t.faces.a = f t.faces.b ∧ f t.faces.a = f t.faces.c) ∧
    ∀ e, e=t.edges.a ∨ e=t.edges.b ∨ e=t.edges.c → f t.faces.a = f (m.ends e).1 := by
  let t := m.triangle v
  have sides := m.incidence t (m.triangle_mem v)
  have across {e x y} (h : either (m.ends e) x y) :
      f x = f y ∧ f x = f (m.ends e).1 ∧ f y = f (m.ends e).1 := by
    have key := same e
    rcases h with h|h <;> rw [h] at key ⊢ <;> dsimp at * <;> grind
  obtain ⟨ab,ae,_⟩ := across sides.1
  obtain ⟨bc,be,_⟩ := across sides.2.1
  obtain ⟨_,_,ce⟩ := across sides.2.2
  refine ⟨⟨ab,ab.trans bc⟩,?_⟩
  intro e he
  rcases he with rfl|rfl|rfl
  · exact ae
  · exact ab.trans be
  · exact ce

/-- The dual of a connected cellulation is connected. -/
theorem dual_connected (m : PlaneMap V F E) (f : F → Bool)
    (same : ∀ e, f (m.ends e).1 = f (m.ends e).2) (x y : F) : f x = f y := by
  let g := fun v => f (m.triangle v).faces.a
  have endpoint (e : E) (v : V)
      (hv : v = (m.primalEnds e).1 ∨ v = (m.primalEnds e).2) : g v = f (m.ends e).1 := by
    have h : (v,e) ∈ m.edges.flatMap (fun a => [((m.primalEnds a).1,a),((m.primalEnds a).2,a)]) := by
      apply List.mem_flatMap.mpr; refine ⟨e,m.allEdges e,?_⟩
      rcases hv with rfl|rfl <;> simp
    obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp (m.portsMatch.mem_iff.mpr h)
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hw
    apply (m.local_faces f same v).2 e
    rcases hw with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have sg (e : E) := (endpoint e _ (.inl rfl)).trans (endpoint e _ (.inr rfl)).symm
  have locate (a : F) : ∃ v, f a = g v := by
    obtain ⟨v,h⟩ := m.usedFace a
    have z := (m.local_faces f same v).1
    refine ⟨v,?_⟩; rcases h with rfl|rfl|rfl
    · rfl
    · exact z.1.symm
    · exact z.2.symm
  obtain ⟨v,hv⟩ := locate x; obtain ⟨w,hw⟩ := locate y
  exact hv.trans ((m.connected g sg v w).trans hw.symm)

theorem face_boundary (m : PlaneMap V F E) (f : F → Bool) (v : V) :
    m.boundary (difference m.ends f) v = false := by
  have side {e x y} (h : either (m.ends e) x y) : difference m.ends f e = (f x != f y) := by
    rcases h with h|h <;> rw [difference,h] <;> dsimp <;> cases f x <;> cases f y <;> rfl
  let t := m.triangle v
  obtain ⟨a,b,c⟩ := m.incidence t (m.triangle_mem v)
  change ((difference m.ends f t.edges.a != difference m.ends f t.edges.b) != difference m.ends f t.edges.c) = false
  rw [side a,side b,side c]
  cases f t.faces.a <;> cases f t.faces.b <;> cases f t.faces.c <;> rfl

/-- Binary summation by parts on the two ends of each edge, including multiplicity. -/
private theorem incidence_dot (m : PlaneMap V F E) (h : V → Bool) (z : E → Bool) :
    dot m.vertices (m.boundary z) h = dot m.edges (difference m.primalEnds h) z := by
  let w := fun p : V × E => char (h p.1) (z p.2)
  have p := product_perm m.portsMatch w
  rw [product_flatMap,product_flatMap] at p
  have triple : ∀ a b c k : Bool, char ((a != b) != c) k =
      char k a * (char k b * (char k c * 1)) := by decide
  have pair : ∀ a b k : Bool, char a k * (char b k * 1) = char (a != b) k := by decide
  exact (product_congr m.vertices (fun v _ => triple _ _ _ _)).trans
    (p.trans (product_congr m.edges (fun e _ => pair _ _ _)))

private theorem constant_kernel [DecidableEq V] (m : PlaneMap V F E) :
    ((fields m.vertices).filter (fun h => zeroOn m.edges (difference m.primalEnds h))).length = 2 := by
  obtain ⟨v,_⟩ := m.usedFace m.rootFace
  let c := fun (b : Bool) (_ : V) => b
  have ne : c false ≠ c true := fun h => Bool.noConfusion (congrFun h v)
  have perm : ((fields m.vertices).filter (fun h => zeroOn m.edges (difference m.primalEnds h))).Perm
      [c false,c true] := by
    apply (List.perm_ext_iff_of_nodup ((fields_nodup m.vertexOnce).sublist (List.filter_sublist ..)) (by simp [ne])).mpr
    intro h
    constructor
    · intro hh
      have free := (List.mem_filter.mp hh).2
      have const := m.connected h (fun e => by
        have t := List.all_eq_true.mp free e (m.allEdges e)
        simpa [difference] using t)
      cases hv : h v
      · have he : h = c false := funext fun x => (const x v).trans hv
        simp [he]
      · have he : h = c true := funext fun x => (const x v).trans hv
        simp [he]
    · intro hh
      have present := mem_fields m.vertices m.vertexOnce h (fun x hx => False.elim (hx (m.allVertices x)))
      refine List.mem_filter.mpr ⟨present,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with rfl|rfl <;> apply List.all_eq_true.mpr <;> intro e _ <;> rfl
  exact perm.length_eq

/-- The number of binary circulations follows from vertex connectivity alone. -/
private theorem count_closed [DecidableEq V] [DecidableEq E] (m : PlaneMap V F E) :
    ((((fields m.edges).filter (fun z => zeroOn m.vertices (m.boundary z))).length : Nat) : Int) *
        (2:Int)^m.vertices.length = 2 * (2:Int)^m.edges.length := by
  let t := fun (z : E → Bool) (h : V → Bool) => dot m.vertices (m.boundary z) h
  calc
    _ = total (fields m.edges) (fun z => total (fields m.vertices) (t z)) := by
      rw [←total_indicator]; apply total_congr; intro z _
      exact (orthogonal m.vertices m.vertexOnce (m.boundary z)).symm
    _ = total (fields m.vertices) (fun h => total (fields m.edges) (fun z => t z h)) := exchange ..
    _ = total (fields m.vertices) (fun h => if zeroOn m.edges (difference m.primalEnds h) then (2:Int)^m.edges.length else 0) := by
      apply total_congr; intro h _
      rw [←orthogonal m.edges m.edgeOnce]
      exact total_congr _ (fun z _ => m.incidence_dot h z)
    _ = _ := by rw [total_indicator,m.constant_kernel]; rfl

/-- Vanishing of the first binary cohomology, derived from Euler characteristic two. -/
theorem sphere_exact (m : PlaneMap V F E) : SimplyCoclosed m.toMesh := by
  classical
  let balanced := (fields m.edges).filter (fun z => zeroOn m.vertices (m.boundary z))
  let rooted := (fields m.otherFaces).map (difference m.ends)
  have hroot := (List.nodup_cons.mp m.faceOnce).1
  have nd := fields_nodup (List.nodup_cons.mp m.faceOnce).2
  have grounded (f) (hf : f ∈ fields m.otherFaces) := outside hf hroot
  have inj (f g : F → Bool) (hf : f ∈ fields m.otherFaces) (hg : g ∈ fields m.otherFaces)
      (he : difference m.ends f = difference m.ends g) : f = g := by
    let d := fun x => f x != g x
    have commute : ∀ a b c d : Bool, (a != b) = (c != d) → (a != c) = (b != d) := by decide
    have same (e : E) : d (m.ends e).1 = d (m.ends e).2 := commute _ _ _ _ (congrFun he e)
    funext x
    have hh := m.dual_connected d same x m.rootFace
    simpa [d,grounded f hf,grounded g hg] using hh
  have unique : rooted.Nodup := List.pairwise_map.mpr
    (nd.imp_of_mem (fun hf hg ne eq => ne (inj _ _ hf hg eq)))
  have sub : rooted ⊆ balanced := by
    intro z hz; obtain ⟨f,_,rfl⟩ := List.mem_map.mp hz
    apply List.mem_filter.mpr
    exact ⟨mem_fields _ m.edgeOnce _ (fun e he => False.elim (he (m.allEdges e))),
      List.all_eq_true.mpr (fun v _ => by simp [m.face_boundary])⟩
  have sameSize : balanced.length = rooted.length := by
    have k := m.count_closed
    have eu : m.otherFaces.length + m.vertices.length = m.edges.length + 1 := by
      have h := m.euler; simp only [List.length_cons] at h; omega
    have power : (2:Int)^m.otherFaces.length * 2^m.vertices.length = 2 * 2^m.edges.length := by
      rw [←Int.pow_add,eu,Int.pow_succ,Int.mul_comm]
    have pos : 0 < (2:Int)^m.vertices.length := Int.pow_pos (by decide)
    have eq := Int.eq_of_mul_eq_mul_right (by omega : (2:Int)^m.vertices.length ≠ 0) (k.trans power.symm)
    change balanced.length = ((fields m.otherFaces).map (difference m.ends)).length
    rw [List.length_map,fields_length]; exact Int.ofNat_inj.mp eq
  intro z hz
  have member : z ∈ balanced := List.mem_filter.mpr
    ⟨mem_fields _ m.edgeOnce z (fun e he => False.elim (he (m.allEdges e))),
      List.all_eq_true.mpr (fun v _ => by
        have hh := hz _ (m.triangle_mem v)
        simpa [boundary] using congrArg Bool.not hh)⟩
  have image : z ∈ rooted := by
    apply Classical.byContradiction; intro missing
    have nd' := List.nodup_cons.mpr ⟨missing,unique⟩
    have incl : z::rooted ⊆ balanced := List.cons_subset.mpr ⟨member,sub⟩
    have := nd'.length_le_of_subset incl
    simp only [List.length_cons] at this; omega
  obtain ⟨f,_,he⟩ := List.mem_map.mp image
  exact ⟨f,fun e => (congrFun he e).symm⟩

end PlaneMap
end Tait.Sphere

