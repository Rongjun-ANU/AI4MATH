import HomologicalSnark.RelativeCrossing
import HomologicalSnark.RotationEmbedding

/-! Edge coordinates for the intersection of a relative class with a
cycle in a cubic graph. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits TauCeti Set Topology
open scoped Classical unitInterval
noncomputable section
namespace HomologicalSnark.SurfaceTopology.Crossing
open Singular (H₁ Hmap inclusion)
open Singular.EmbeddingFaces (Face region)
variable {X : TopCat.{0}} {U V U' V' : Set X}
open Singular (Incidence factorClass realization graphDrawing seg vtx cycleSupport)
open Presentation
variable {G : Presentation m} (J : Incidence G)

abbrev Vertices (G : Presentation m) := Fin G.stars.length
def cross (r : Finset (Fin m)) (a : Vertices G → F₂) (x : G.Cycle) : F₂ :=
  ∑ e ∈ r, if x.val.getLsbD e.val then a (J.ends e 0) + a (J.ends e 1) else 0

theorem cross_add (r) (a b : Vertices G → F₂) (x : G.Cycle) :
    cross J r (a + b) x = cross J r a x + cross J r b x := by
  rw [cross,cross,cross,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply]
  split
  · ac_rfl
  · simp

theorem cross_xor (r a) (x y : G.Cycle) :
    cross J r a (cycleSum x y) = cross J r a x + cross J r a y := by
  rw [cross,cross,cross,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [cycleSum,BitVec.getLsbD_xor]
  cases x.val.getLsbD e.val <;> cases y.val.getLsbD e.val <;>
    simp [Singular.add_self_mod_two]

private theorem sum_rows (xs : List α) (p : α → List β) (f : β → F₂) :
    ((xs.flatMap p).map f).sum = (xs.map fun i => ((p i).map f).sum).sum := by
  induction xs <;> simp_all

theorem cross_univ (a : Vertices G → F₂) (x : G.Cycle) : cross J Finset.univ a x = 0 := by
  let f (p : Fin m × Vertices G) := if x.val.getLsbD p.1.val then a p.2 else 0
  have row (v : Vertices G) :
      (((starList G.stars[v.val]).map fun e => (e,v)).map f).sum = 0 := by
    let s := G.stars[v.val]
    have ev := Singular.cycle_at_vertex x.val (J.distinct s (List.getElem_mem ..))
      (x.property s (List.getElem_mem ..))
    have rule : ∀ i j k : Bool, (i ^^ j ^^ k) = false →
        (if i then a v else 0) + ((if j then a v else 0) + (if k then a v else 0)) = 0 := by
      intro i j k
      cases i <;> cases j <;> cases k <;> simp [Singular.add_self_mod_two]
    simp only [starList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,f,add_zero]
    exact rule _ _ _ ev
  have h := (J.flags.map f).sum_eq
  simp only [sum_rows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,row] at h
  rw [cross,Fin.sum_univ_def]
  simpa [f,ite_add_ite] using h

theorem cross_constant (x : G.Cycle) (r) (a : Vertices G → F₂)
    (h : ∀ e ∈ r, x.val.getLsbD e.val = true → a (J.ends e 0) = a (J.ends e 1)) :
    cross J r a x = 0 := by
  apply Finset.sum_eq_zero
  intro e m
  split
  · next b => rw [h e m b,Singular.add_self_mod_two]
  · rfl

theorem cross_other (x : G.Cycle) (r : Finset (Fin m)) (a : Vertices G → F₂)
    (h : ∀ e ∉ r, x.val.getLsbD e.val = true → a (J.ends e 0) = a (J.ends e 1)) :
    cross J r a x = 0 := by
  have hc := cross_constant J x rᶜ a (fun e m => h e (Finset.mem_compl.mp m))
  have eq : cross J r a x + cross J rᶜ a x = cross J Finset.univ a x :=
    Finset.sum_add_sum_compl _ _
  rwa [hc,add_zero,cross_univ] at eq

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Plane X]

variable (g : realization J ⟶ X)

def node (v : Vertices G) : X := g (vtx J.ends v)
def path (e : Fin m) : C(I,X) := g.hom.comp (seg J.ends e)

theorem path_left (e : Fin m) : path J g e 0 = node J g (J.ends e 1) :=
  congrArg g (Singular.seg_ends J.ends e).1

theorem path_right (e : Fin m) : path J g e 1 = node J g (J.ends e 0) :=
  congrArg g (Singular.seg_ends J.ends e).2

/-- Relative chart. A selected edge avoids U and each remaining edge avoids V. -/
structure Split (r : Finset (Fin m)) (U V : Set X) : Prop where
  op : IsOpen U
  oq : IsOpen V
  node_off : ∀ v, node J g v ∉ U ∪ V
  red : ∀ e ∈ r, ∀ t, path J g e t ∉ U
  blue : ∀ e ∉ r, ∀ t, path J g e t ∉ V
  join : U ∩ V = (range g)ᶜ
  meet : ∀ p ∉ U ∪ V, ∃ i, node J g i = p

theorem split_exists (inj : Function.Injective g) (r : Finset (Fin m)) :
    ∃ U V, Split J g r U V := by
  let D := Singular.embeddedCells J.ends g inj (Edmonds.loopless J)
  have all : D.drawing r ∪ D.drawing rᶜ = range g := by
    rw [← Singular.embeddedCells_range J.ends g inj (Edmonds.loopless J)]
    change _ = D.drawing Finset.univ
    ext p
    simp only [EmbeddedArcs.drawing,mem_union,mem_iUnion,Finset.mem_compl,
      Finset.mem_univ,true_and]
    grind
  refine ⟨(D.drawing r)ᶜ,(D.drawing rᶜ)ᶜ,(D.closed_drawing r).isOpen_compl,
    (D.closed_drawing _).isOpen_compl,?_,?_,?_,by rw [← compl_union,all],?_⟩
  · intro v h
    rcases h with h|h <;> exact h (.inl ⟨v,rfl⟩)
  · intro e hr t h
    exact h (.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨hr,t,rfl⟩⟩))
  · intro e hr t h
    exact h (.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨Finset.mem_compl.mpr hr,t,rfl⟩⟩))
  · intro p h
    rw [← compl_inter,notMem_compl_iff] at h
    change p ∈ range D.vertex
    rcases h with ⟨a|a,b|b⟩
    · exact a
    · exact a
    · exact b
    obtain ⟨e,h⟩ := mem_iUnion.mp a
    obtain ⟨m,s⟩ := mem_iUnion.mp h
    obtain ⟨f,h⟩ := mem_iUnion.mp b
    obtain ⟨n,t⟩ := mem_iUnion.mp h
    exact D.meet e f (fun eq => Finset.mem_compl.mp n (eq ▸ m)) ⟨s,t⟩

variable {r : Finset (Fin m)} (S : Split J g r U V)
include S

theorem cross_vanish (z : Rel (U ∪ V) 2) (x : G.Cycle) (K : Set X)
    (cl : IsClosed K) (part : ∀ e : Fin m, x.val.getLsbD e.val = true →
      ∀ t : I, path J g e t ∈ K)
    (zero : send (inter_subset_inter (show U ⊆ U ∪ Kᶜ from subset_union_left)
      (show V ⊆ V ∪ Kᶜ from subset_union_left)) 1 (delta S.op S.oq z) = 0) :
    cross J r (readVertices _ S.node_off z) x = 0 := by
  let u := S.op.union cl.isOpen_compl
  let v := S.oq.union cl.isOpen_compl
  rw [← delta_send S.op S.oq u v subset_union_left subset_union_left] at zero
  obtain ⟨p,q,eq⟩ := delta_ker u v _ zero
  let a (i : Vertices G) := if h : node J g i ∈ K then
    colour (U := U ∪ Kᶜ) _ (fun hn => hn.elim (fun m => S.node_off i (.inl m)) (fun w => w h)) p
    else readVertices _ S.node_off z i
  let b (i : Vertices G) := if h : node J g i ∈ K then
    colour (U := V ∪ Kᶜ) _ (fun hn => hn.elim (fun m => S.node_off i (.inr m)) (fun w => w h)) q
    else 0
  have sum : readVertices _ S.node_off z = a + b := by
    funext i
    simp only [a,b,Pi.add_apply]
    split
    · next h =>
      have avoid : node J g i ∉ (U ∪ Kᶜ) ∪ (V ∪ Kᶜ) := by
        have := S.node_off i
        simp_all only [mem_union,mem_compl_iff]
        tauto
      have c := congrArg (colour _ avoid) eq
      rw [map_add,colour_send,colour_send,colour_send] at c
      exact c
    · simp
  have left : cross J r a x = 0 := by
    apply cross_constant
    intro e m h
    have l := part e h 0
    have d := part e h 1
    rw [path_left] at l
    rw [path_right] at d
    simp only [a,dif_pos l,dif_pos d]
    exact (colour_arc p _ _ (path J g e) (path_left ..) (path_right ..)
      (fun t w => w.elim (S.red e m t) (fun c => c (part e h t)))).symm
  have right : cross J r b x = 0 := by
    apply cross_other
    intro e m h
    have l := part e h 0
    have d := part e h 1
    rw [path_left] at l
    rw [path_right] at d
    simp only [b,dif_pos l,dif_pos d]
    exact (colour_arc q _ _ (path J g e) (path_left ..) (path_right ..)
      (fun t w => w.elim (S.blue e m t) (fun c => c (part e h t)))).symm
  rw [sum,cross_add,left,right,add_zero]

theorem cross_zero (z : Rel (U ∪ V) 2) (zero : delta S.op S.oq z = 0) (x : G.Cycle) :
    cross J r (readVertices _ S.node_off z) x = 0 :=
  cross_vanish J g S z x univ isClosed_univ (fun _ _ _ => mem_univ _) (by rw [zero,map_zero])

theorem cross_support (z : Rel (U ∪ V) 2) (x : G.Cycle) (y : H₁ X)
    (lift : delta S.op S.oq z = project (U ∩ V) y)
    (off : ∃ w : H₁ (TopCat.of ((cycleSupport J g x)ᶜ : Set X)),
      Hmap (inclusion (cycleSupport J g x)ᶜ) w = y) :
    cross J r (readVertices _ S.node_off z) x = 0 := by
  let C := cycleSupport J g x
  have cl : IsClosed C := by
    have eq : C = ⋃ e : Fin m, ⋃ _ : x.val.getLsbD e.val = true, range (path J g e) := by
      ext a
      simp only [C,cycleSupport,mem_iUnion,mem_range,path,ContinuousMap.comp_apply,exists_prop]
      rfl
    rw [eq]
    exact isClosed_iUnion_of_finite fun e => isClosed_iUnion_of_finite fun _ =>
      (isCompact_range (path J g e).continuous).isClosed
  apply cross_vanish J g S z x C cl (fun e h t => ⟨e,h,t,rfl⟩)
  rw [lift,project_send]
  have sub : Cᶜ ⊆ (U ∪ Cᶜ) ∩ (V ∪ Cᶜ) := fun _ h => ⟨.inr h,.inr h⟩
  obtain ⟨w,rfl⟩ := off
  rw [← project_send sub,project_inclusion,map_zero]

theorem split_bound [Nonempty (Vertices G)] (inj : Function.Injective g)
    (conn : Singular.OrientedPolygons.Fan.ConnectedEdges J.ends)
    (size : (G.stars.length : ℤ) - m = -9) :
    Module.Finite F₂ (Rel (U ∩ V) 1) ∧ Nat.card (Rel (U ∩ V) 1) ≤ 1024 := by
  let D := Singular.embeddedCells J.ends g inj (Edmonds.loopless J)
  have sc := D.graph_count Finset.univ
  have d : D.drawing Finset.univ = range g := Singular.embeddedCells_range _ _ _ _
  rw [d,Finset.card_univ,Fintype.card_fin,Fintype.card_fin,size] at sc
  let i := Classical.arbitrary (Vertices G)
  have avoid (p) (h : p ∈ range g) : p ∉ U ∩ V := by rw [S.join]; exact not_not_intro h
  have a (j) := avoid _ (mem_range_self (f := g) (vtx J.ends j))
  apply relative_bound (S.op.inter S.oq) (by rw [S.join,compl_compl]; exact sc) _ (a i)
  intro z p hp
  have constant := conn (fun j => colour _ (a j) z) (fun e =>
    (colour_arc z _ _ (path J g e) (path_left ..) (path_right ..)
      (fun t => avoid _ ⟨_,rfl⟩)).symm)
  obtain ⟨t,rfl⟩ : p ∈ range g := by rwa [S.join,notMem_compl_iff] at hp
  rcases Singular.graph_cases J.ends t with ⟨j,rfl⟩|⟨e,t,rfl⟩
  · exact constant _ _
  let f : C(I,↥((U ∩ V)ᶜ : Set X)) :=
    ⟨fun u => ⟨path J g e u,avoid _ ⟨_,rfl⟩⟩,
      (path J g e).continuous.subtype_mk (fun u => avoid _ ⟨_,rfl⟩)⟩
  have eq := ((colour_local z).comp_continuous f.continuous).apply_eq_of_preconnectedSpace t 0
  refine eq.trans ?_
  have ev : f 0 = ⟨_,a (J.ends e 1)⟩ := Subtype.ext (path_left ..)
  simp only [Function.comp_apply,ev]
  exact constant _ _

end HomologicalSnark.SurfaceTopology.Crossing
end
