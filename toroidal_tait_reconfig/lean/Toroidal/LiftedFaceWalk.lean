import Toroidal.DevelopedFaceInterior
import Toroidal.CompressedGraph
import Mathlib.Topology.Homotopy.Lifting

/-! Lift the physical face walk using the particular incidence on the right of
each dart. A full circuit closes in the plane, including for one-face maps. -/
namespace Toroidal.LiftedFaceWalk
open Dir TorusCover FlatHexagons EmbeddedHoneycomb HoneycombEuler PhysicalTiles PhysicalCellPaths
open PlanarComplement RegionDevelopment RegionRows DevelopedHeights OriginalRegions FaceOccurrences
open Rays FaceCorners Set Topology Relation
noncomputable section
variable {a b : ℤ} (c : Labels a b) (P : X a b → Grid)
variable (lifted : ∀ x, project a b (P x)=x)
variable (across : ∀ e : RegionEuler.Mesh.Omitted (keep c), P ((mesh a b).left e)-P ((mesh a b).right e)=delta e.val.2)

private def rep (x : X a b) : Grid := Quotient.out x
private theorem rep_proj (x : X a b) : project a b (rep x)=x := Quotient.out_eq x

private def tileAt (s : Bool) (z : Grid) (d : Dir) : Grid :=
  if s then match d with | .flat => z | .left => z+(1,1) | .up => z+(1,0)
  else match d with | .flat => z+(1,1) | .left => z | .up => z+(0,1)
private def position (s : Bool) (z : Grid) : Plane := integerGrid z+(if s then physB else physA)
private def cellAt (s : Bool) (z : Grid) (d : Dir) := if s then z-offset d else z
private def next (s : Bool) (z : Grid) (d : Dir) := if s then z-offset d else z+offset d

private theorem tile_region (s : Bool) (z : Grid) (d : Dir) :
    region c (project a b (tileAt s z d))=corner c (s,project a b z) d := by
  have diagonal : ((1,1) : Grid)=(1,0)+(0,1) := rfl
  cases s <;> cases d <;> simp only [tileAt,corner,Bool.false_eq_true,ite_false,ite_true,
    HoneycombEuler.h,HoneycombEuler.v,diagonal,map_add,add_assoc]

def cornerLift (v : Vertex (X a b)) (d : Dir) :=
  occurrence P (tileAt v.1 (rep v.2) d) (position v.1 (rep v.2))

private theorem at_lift (s : Bool) (z : Grid) (d : Dir) :
    cornerLift P (s,project a b z) d=occurrence P (tileAt s z d) (position s z) := by
  let i := rep (project a b z)-z
  have zi : z+i=rep (project a b z) := by dsimp [i]; abel
  have pi : project a b i=0 := by change project a b (_-z)=0; rw [map_sub,rep_proj,sub_self]
  have tile : tileAt s (z+i) d=tileAt s z d+i := by cases s <;> cases d <;> simp [tileAt,add_right_comm]
  have pt : position s (z+i)=position s z+integerGrid i := by unfold position; rw [map_add]; abel
  change occurrence P (tileAt s (rep (project a b z)) d) (position s (rep (project a b z)))=_
  rw [←zi,tile,pt]; unfold occurrence; rw [map_add,pi,add_zero]
  simp only [map_sub,map_add]; abel

include lifted in
theorem corner_projects (v : Vertex (X a b)) (d : Dir) : Q a b (cornerLift P v d)=point v := by
  obtain ⟨s,x⟩ := v; obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [at_lift,projects P lifted]; unfold position; rw [map_add]; rfl

private theorem turn_tiles (s : Bool) (z : Grid) (d : Dir) :
    let w := if d=Dir.up then cellAt s z d+(0,1) else cellAt s z d
    anchor w d=cellAt s z d ∧
    ((tileAt s z d=w ∧ tileAt s z (Rays.rotate d)=neighborCenter w d) ∨
      (tileAt s z (Rays.rotate d)=w ∧ tileAt s z d=neighborCenter w d)) := by
  obtain ⟨x,y⟩ := z; cases s <;> cases d <;>
    simp [tileAt,cellAt,Rays.rotate,anchor,neighborCenter,offset,Prod.ext_iff]

include across in
private theorem omitted_turn (v : Vertex (X a b)) (d : Dir) (out : frameAt c v d=d) :
    cornerLift P v d=cornerLift P v (Rays.rotate d) := by
  obtain ⟨s,x⟩ := v; obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [at_lift,at_lift]
  let w := if d=Dir.up then cellAt s z d+(0,1) else cellAt s z d
  have omission : c (project a b (cellAt s z d)) d=d := by
    cases s <;> simpa [cellAt,frameAt,atB,map_sub] using out
  obtain ⟨anch,pair⟩ := turn_tiles s z d
  change anchor w d=cellAt s z d at anch
  let e := (project a b (anchor w d),d)
  have omitted : c (project a b (anchor w d)) d=d := anch ▸ omission
  have om : keep c e=false := decide_eq_false (not_not.mpr omitted)
  have eq := across ⟨e,om⟩
  have deltaEq : P (project a b (neighborCenter w d))-P (project a b w)=neighborCenter w d-w := by
    rcases incidence (a:=a) (b:=b) w d with ⟨l,r,x⟩|⟨r,l,x⟩
    · rw [l,r,x] at eq; simpa using congrArg Neg.neg eq
    · rwa [l,r,x] at eq
  have same : occurrence P w (position s z)=occurrence P (neighborCenter w d) (position s z) := by
    unfold occurrence; congr 2; abel_nf at deltaEq ⊢; linear_combination -deltaEq
  rcases pair with ⟨l,r⟩|⟨r,l⟩ <;> rw [l,r]
  · exact same
  · exact same.symm

include lifted across in
private theorem distinct_sectors (r : Region c)
    (rows : ∀ z d, z∈centers c P r → neighborCenter z d∈centers c P r → c (project a b (anchor z d)) d=d)
    (u : Vertex (X a b)) (br : branch c u) (d : Dir) (first : corner c u d=r)
    (second : corner c u (Rays.rotate d)=r) : cornerLift P u d≠cornerLift P u (Rays.rotate d) := by
  obtain ⟨s,x⟩ := u; obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  have active : c (project a b (cellAt s z d)) d≠d := by
    cases s <;> simpa [cellAt,frameAt,atB,map_sub] using br d
  let w := if d=Dir.up then cellAt s z d+(0,1) else cellAt s z d
  obtain ⟨anch,neighbors⟩ := turn_tiles s z d
  change anchor w d=cellAt s z d at anch
  have fr := (tile_region c s z d).trans first
  have sr := (tile_region c s z (Rays.rotate d)).trans second
  rw [at_lift,at_lift]; intro eq
  apply active
  rw [←anch]
  rcases neighbors with ⟨l,h⟩|⟨h,l⟩ <;> rw [l,h] at eq <;> rw [l] at fr <;> rw [h] at sr
  · exact (same_occurrence c P lifted across r rows _ w d fr sr).1 eq
  · exact (same_occurrence c P lifted across r rows _ w d sr fr).1 eq.symm

private def track (s : Bool) (z : Grid) (d : Dir) (t : unitInterval) :=
  line (cellAt s z d) d (if s then unitInterval.symm t else t)

private theorem track_ends (s : Bool) (z : Grid) (d : Dir) :
    track s z d 0=position s z ∧ track s z d 1=position (!s) (next s z d) ∧
      tileAt (!s) (next s z d) (Rays.rotate d)=tileAt s z d := by
  obtain ⟨x,y⟩ := z; cases s <;> cases d <;>
    norm_num [track,position,cellAt,next,tileAt,Rays.rotate,line,physA,physB,offset,integerGrid,Prod.ext_iff] <;> ring_nf

private theorem inside_tile (s : Bool) (z : Grid) (d : Dir) (t : unitInterval) : track s z d t∈hex (tileAt s z d) := by
  obtain ⟨x,y⟩ := z; obtain ⟨t,lo,hi⟩ := t
  cases s <;> cases d <;>
    norm_num [hex,track,cellAt,tileAt,line,physA,physB,offset,integerGrid,unitInterval.coe_symm_eq,abs_le] <;>
    repeat' apply And.intro
  all_goals linarith

private theorem next_proj (s : Bool) (z : Grid) (d : Dir) :
    neighbor (s,project a b z) d=(!s,project a b (next s z d)) := by
  cases s <;> simp [neighbor,next,map_add,map_sub]

include lifted in
private theorem lifted_step (u : Vertex (X a b)) (d : Dir) :
    ∃ p : Path (cornerLift P u d) (cornerLift P (neighbor u d) (Rays.rotate d)),
      range p⊆domain c P (corner c u d) ∧ range ((Q a b) ∘ p)=RayTraceCover.edgeSet u d := by
  obtain ⟨s,x⟩ := u; obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [next_proj,at_lift,at_lift]
  let tile := tileAt s z d
  let f (t : unitInterval) := occurrence P tile (track s z d t)
  obtain ⟨start,finish,tileEq⟩ := track_ends s z d
  have con : Continuous f := by
    cases s <;> unfold f occurrence track line <;> simp <;> constructor <;> fun_prop
  let p : Path (occurrence P tile (position s z)) (occurrence P (tileAt (!s) (next s z d) (Rays.rotate d)) (position (!s) (next s z d))) :=
    ⟨⟨f,con⟩,congrArg (occurrence P tile) start,by dsimp [f]; rw [finish,tileEq]⟩
  refine ⟨p,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ((fiber_iff c P lifted _ _ _).2 ⟨tile,inside_tile s z d t,tile_region c s z d,rfl⟩).1
  · have eq (t : unitInterval) : (Q a b ∘ p) t=edgePath (project a b (cellAt s z d)) d (if s then unitInterval.symm t else t) :=
      (projects P lifted _ _).trans (line_projects _ _ _)
    cases s
    · exact congrArg range (funext eq)
    · change range _=range (edgePath (project a b z-project a b (offset d)) d)
      have funcs : (Q a b ∘ p)=edgePath (project a b (z-offset d)) d ∘ unitInterval.symm := funext eq
      rw [funcs,unitInterval.symm_bijective.surjective.range_comp,map_sub]

variable [Fintype (X a b)] (hc : Proper c)

include across hc in
private theorem at_turn {u : Vertex (X a b)} {rev k i j} (pin : port u.1 (!rev) (frameAt c u) k i)
    (pout : port u.1 rev (frameAt c u) k j) :
    cornerLift P u (Rays.rotate i)=cornerLift P u j := by
  have cases' : ∀ s r f, Function.Bijective f → ∀ k i j, port s (!r) f k i → port s r f k j →
       j=Rays.rotate i ∨ (j=Rays.rotate (Rays.rotate i) ∧ f (Rays.rotate i)=Rays.rotate i) := by unfold port positive; decide
  rcases cases' _ _ _ (frame_good c hc _) _ _ _ pin pout with rfl|⟨rfl,om⟩
  · rfl
  · exact omitted_turn c P across _ _ om

include lifted across in
/-- Different labeled corners of the same face have different planar lifts,
even when they project to the very same branch vertex on the torus. -/
theorem corner_injective (r : Region c)
    (rows : ∀ z d, z∈centers c P r → neighborCenter z d∈centers c P r → c (project a b (anchor z d)) d=d)
    (v w : End c × Dir) (vr : mark c hc v=r) (wr : mark c hc w=r)
    (eq : cornerLift P (vertex c v.1) (direction c hc v.1 v.2)=
      cornerLift P (vertex c w.1) (direction c hc w.1 w.2)) : v=w := by
  obtain ⟨v,i⟩ := v; obtain ⟨w,j⟩ := w
  have same : vertex c v=vertex c w := PhysicalGraph.point_injective
    (((corner_projects P lifted (vertex c v) _).symm.trans (congrArg (Q a b) eq)).trans (corner_projects P lifted _ _))
  have vw : v=w := CompressedGraph.end_injective c hc same
  subst v
  let d := direction c hc w i
  let e := direction c hc w j
  change corner c (vertex c w) d=r at vr
  change corner c (vertex c w) e=r at wr
  change cornerLift P (vertex c w) d=cornerLift P (vertex c w) e at eq
  have br : branch c (vertex c w) := by cases w with | inl u | inr u => exact u.property.1
  have de : d=e := by
    by_contra ne
    have choices : ∀ a b : Dir, a≠b → b=Rays.rotate a ∨ a=Rays.rotate b := by decide
    rcases choices d e ne with h|h
    · apply distinct_sectors c P lifted across r rows _ br d vr (h ▸ wr)
      exact h ▸ eq
    · apply distinct_sectors c P lifted across r rows _ br e wr (h ▸ vr)
      exact h ▸ eq.symm
  have di := (direction_port c hc w i).2
  have ej := (direction_port c hc w j).2
  change other d (frameAt c (vertex c w) d)=i at di
  change other e (frameAt c (vertex c w) e)=j at ej
  rw [de] at di; exact Prod.ext rfl (di.symm.trans ej)

private theorem onto_arc {Y : Type*} [TopologicalSpace Y] {x y : Y} (A : Path x y) (ha : IsEmbedding A)
    (B : Path x y) (tr : range B⊆range A) : range B=range A := by
  let h := ha.toHomeomorph
  let t : C(unitInterval,unitInterval) := (h.symm : C(↥(range A),unitInterval)).comp ⟨fun s => ⟨B s,tr (mem_range_self _)⟩,
    B.continuous.subtype_mk _⟩
  have atP (s) : A (t s)=B s := congrArg Subtype.val (h.apply_symm_apply ⟨B s,tr (mem_range_self _)⟩)
  have lo : t 0=0 := ha.injective ((atP 0).trans (B.source.trans A.source.symm))
  have hi : t 1=1 := ha.injective ((atP 1).trans (B.target.trans A.target.symm))
  refine Subset.antisymm tr ?_
  rintro _ ⟨z,rfl⟩
  obtain ⟨s,hs⟩ := intermediate_value_univ 0 1 t.continuous (show z∈Icc (t 0) (t 1) by rw [lo,hi]; exact ⟨bot_le,le_top⟩)
  exact ⟨s,(atP s).symm.trans (congrArg A hs)⟩

include lifted across in
/-- Follow one oriented complete ray in the *right* lifted face. The next
dart starts at the very same planar corner, including at an identified torus
vertex. Projection traverses the entire named physical ray. -/
theorem lifted_ray (s : End c) (k : Dir) :
    let nextDart := face c hc (s,k)
    ∃ p : Path (cornerLift P (vertex c s) (direction c hc s k))
      (cornerLift P (vertex c nextDart.1) (direction c hc nextDart.1 nextDart.2)),
      range p⊆domain c P (mark c hc (s,k)) ∧
      range ((Q a b) ∘ p)=RayTraceCover.traceSet c (side s) k (vertex c s) := by
  let src := vertex c s
  let rev := side s
  let dst := cross c hc k s
  let d₀ := direction c hc s k
  let tr := RayTraceCover.traceSet c rev k src
  let F := domain c P (mark c hc (s,k))
  let Reach (u : Vertex (X a b)) (d : Dir) := ∃ p : Path (cornerLift P src d₀) (cornerLift P u d),
    range p⊆F ∧ range ((Q a b) ∘ p)⊆tr
  have travel {u} (q : ReflTransGen (RayStep c rev k) src u) :
      (∀ d, port u.1 rev (frameAt c u) k d → Reach u d) ∧
      (∀ d, port u.1 (!rev) (frameAt c u) k d → Reach u (Rays.rotate d)) := by
    induction q with
    | refl =>
      constructor
      · intro d out
        obtain rfl : d=d₀ := unique_port _ _ _ (frame_good c hc _) _ _ _ out (direction_port c hc _ _)
        obtain ⟨p,pF,_⟩ := lifted_step c P lifted src d₀
        refine ⟨Path.refl _,?_,?_⟩
        · rw [Path.refl_range]; exact singleton_subset_iff.mpr (pF p.source_mem_range)
        · rintro _ ⟨t,rfl⟩; exact Or.inl (corner_projects P lifted src d₀)
      · intro d out; exact (RayTraceCover.no_return c hc s k _ ⟨d,out,rfl⟩).elim
    | @tail v w path edge ih =>
      obtain ⟨d,out,rfl⟩ := edge
      obtain ⟨p,pF,pT⟩ := ih.1 _ out
      obtain ⟨q,qF,qT⟩ := lifted_step c P lifted v d
      have co := traced_corner c hc s k path out
      have pin := (other_end c v rev k d).2 out
      have arrived : Reach (neighbor v d) (Rays.rotate d) := by
        refine ⟨p.trans q,?_,?_⟩
        · rw [Path.trans_range]; apply union_subset pF
          simpa only [F,co] using qF
        · rw [range_comp,Path.trans_range,image_union,←range_comp,←range_comp]
          refine union_subset pT ?_; rw [qT]
          exact fun _ h => Or.inr ⟨v,d,path,out,h⟩
      constructor
      · intro j leave; obtain ⟨r,rf,rt⟩ := arrived
        exact ⟨r.cast rfl (at_turn c P across hc pin leave).symm,rf,rt⟩
      · intro j arrive
        obtain rfl : j=d := unique_port _ _ _ (frame_good c hc _) _ _ _ arrive pin
        exact arrived
  have flip : side dst= !rev := by cases s <;> rfl
  have dk := direction_port c hc dst k
  have reach := (travel (traversal c hc s k)).2 _ (flip ▸ dk)
  have rotated : direction c hc dst (Rays.rotate k)=Rays.rotate (direction c hc dst k) := by
    have rot : ∀ z rev f, Function.Bijective f → (∀ i,f i≠i) → ∀ k d, port z rev f k d →
        port z rev f (Rays.rotate k) (Rays.rotate d) := by unfold port positive; decide
    have br : branch c (vertex c dst) := by cases dst with | inl u | inr u => exact u.property.1
    exact unique_port _ _ _ (frame_good c hc _) _ _ _ (direction_port c hc _ _) (rot _ _ _ (frame_good c hc _) br _ _ dk)
  obtain ⟨p,pF,pT⟩ := reach
  let q := p.cast rfl (congrArg (cornerLift P (vertex c dst)) rotated)
  refine ⟨q,pF,?_⟩
  obtain ⟨A,hA,emb⟩ := EmbeddedRays.embedded_ray c hc s k
  let B : Path (point src) (point (vertex c dst)) :=
    (q.map QuotientAddGroup.continuous_mk).cast (corner_projects P lifted _ _).symm (corner_projects P lifted _ _).symm
  exact (onto_arc A emb B (hA.symm ▸ pT)).trans hA

/-- A walk above an embedded arc can be replaced, on the very same sheet,
by the unique lift of any prescribed parametrization of that arc. -/
private theorem prescribe {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {π : X → Y} (cov : IsCoveringMap π) {x y : X} (p : Path x y)
    (A : C(unitInterval,Y)) (emb : IsEmbedding A) (contained : range (π ∘ p) ⊆ range A)
    (start : A 0=π x) (finish : A 1=π y) :
    ∃ L : Path x y, IsEmbedding L ∧ (∀ t, π (L t)=A t) ∧ range L=range p := by
  let h := emb.toHomeomorph
  let σ : C(unitInterval,unitInterval) := (h.symm : C(↥(range A),unitInterval)).comp
    ⟨fun t => ⟨π (p t),contained (mem_range_self t)⟩,(cov.continuous.comp p.continuous).subtype_mk _⟩
  have param (t) : A (σ t)=π (p t) := congrArg Subtype.val (h.apply_symm_apply ⟨π (p t),contained (mem_range_self t)⟩)
  have zero : σ 0=0 := emb.injective ((param 0).trans ((congrArg π p.source).trans start.symm))
  have one : σ 1=1 := emb.injective ((param 1).trans ((congrArg π p.target).trans finish.symm))
  let L := cov.liftPath A x start
  have proj (t) : π (L t)=A t := congrFun (cov.liftPath_lifts A x start) t
  have liftEq : (L ∘ σ)=(p : unitInterval → X) := cov.eq_of_comp_eq
    (L.continuous.comp σ.continuous) p.continuous (funext fun t => (proj (σ t)).trans (param t))
    0 (by simp only [Function.comp_apply,zero,cov.liftPath_zero,L,p.source])
  have sur : Function.Surjective σ := fun t =>
    intermediate_value_univ 0 1 σ.continuous (show t∈Icc (σ 0) (σ 1) by rw [zero,one]; exact ⟨bot_le,le_top⟩)
  have endL := congrFun liftEq 1
  simp only [Function.comp_apply,one,p.target] at endL
  let q : Path x y := ⟨L,cov.liftPath_zero A x start,endL⟩
  refine ⟨q,(L.continuous.isClosedEmbedding (fun i j eq =>
    emb.injective ((proj i).symm.trans ((congrArg π eq).trans (proj j))))).isEmbedding,proj,?_⟩
  change range L=range p
  exact (sur.range_comp L).symm.trans (congrArg range liftEq)

include lifted across in
theorem prescribed_ray (s : End c) (k : Dir)
    (A : Path (point (vertex c s)) (point (vertex c (cross c hc k s))))
    (emb : IsEmbedding A) (image : range A=RayTraceCover.traceSet c (side s) k (vertex c s)) :
    let nextDart := face c hc (s,k)
    ∃ p : Path (cornerLift P (vertex c s) (direction c hc s k))
      (cornerLift P (vertex c nextDart.1) (direction c hc nextDart.1 nextDart.2)),
      IsEmbedding p ∧ (∀ t, Q a b (p t)=A t) ∧ range p⊆domain c P (mark c hc (s,k)) := by
  obtain ⟨p,inside,trace⟩ := lifted_ray c P lifted across hc s k
  have disc : IsDiscrete ((lattice a b).map integerGrid : Set Plane) :=
    (show IsDiscrete (lattice a b : Set Grid) from isDiscrete_iff_discreteTopology.mpr inferInstance).image grid_embedding.isEmbedding.isInducing
  have cov := (((lattice a b).map integerGrid).isAddQuotientCoveringMap_of_comm disc).isCoveringMap
  obtain ⟨q,embedding,along,rng⟩ := prescribe cov p A.toContinuousMap emb
    (trace.trans image.symm).subset (A.source.trans (corner_projects P lifted _ _).symm)
    (A.target.trans (corner_projects P lifted _ _).symm)
  exact ⟨q,embedding,along,rng ▸ inside⟩

include lifted across in
/-- Every six-step circuit of the face permutation lifts to a genuinely
closed walk in its developed disk. -/
theorem six_lifted_arcs (cop : IsCoprime a b) (pos : 0<nBranch c) (dart : End c × Dir) :
    ∃ (p : Fin 6 → C(unitInterval,Plane)), (∀ i, p i 1=p (i+1) 0) ∧
      ∀ i, IsEmbedding (p i) ∧ range (p i)⊆domain c P (mark c hc dart) ∧
        range ((Q a b) ∘ p i)=RayTraceCover.traceSet c (side ((face c hc)^[i.val] dart).1)
          ((face c hc)^[i.val] dart).2 (vertex c ((face c hc)^[i.val] dart).1) := by
  let w (n : ℕ) := (face c hc)^[n] dart
  let v (n : ℕ) := cornerLift P (vertex c (w n).1) (direction c hc (w n).1 (w n).2)
  have nextW (n : ℕ) : w (n+1)=face c hc (w n) := Function.iterate_succ_apply' _ _ _
  have same (n : ℕ) : mark c hc (w n)=mark c hc dart := by
    induction n with | zero => rfl | succ n ih => rw [nextW,mark_face,ih]
  have get (i : Fin 6) : ∃ p : Path (v i.val) (v (i.val+1)), IsEmbedding p ∧ range p⊆domain c P (mark c hc dart) ∧
      range ((Q a b) ∘ p)=RayTraceCover.traceSet c (side (w i.val).1) (w i.val).2 (vertex c (w i.val).1) := by
    obtain ⟨A,hA,emb⟩ := EmbeddedRays.embedded_ray c hc (w i.val).1 (w i.val).2
    obtain ⟨p,hp,along,h⟩ := prescribed_ray c P lifted across hc (w i.val).1 (w i.val).2 A emb hA
    have t := (congrArg range (funext along)).trans hA
    let cornerOf (z : End c × Dir) := cornerLift P (vertex c z.1) (direction c hc z.1 z.2)
    have eq : v (i.val+1)=cornerOf (face c hc (w i.val)) := congrArg cornerOf (nextW i.val)
    refine ⟨p.cast rfl eq,hp,?_,t⟩
    change range p⊆domain c P (mark c hc dart)
    rw [←same i.val]; exact h
  choose p hp using get
  refine ⟨fun i => (p i).toContinuousMap,?_,hp⟩
  intro i
  obtain ⟨_,_,_,_,six⟩ := FaceClosures.six_sided_disks c hc cop pos
  have wrap : w (i.val+1)=w (i+1 : Fin 6).val := by fin_cases i <;> first | rfl | exact six dart
  exact (p i).target.trans ((congrArg (fun (z : End c × Dir) => cornerLift P (vertex c z.1) (direction c hc z.1 z.2)) wrap).trans (p (i+1)).source.symm)

/-- The same development provides the closed disks, their physical open
interiors, all point fibers, and the closed six-arc boundary walks. -/
theorem physical_face_development (cop : IsCoprime a b) (pos : 0<nBranch c) :
    ∃ P : X a b → Grid, (∀ r : Region c,
      (∃ F : C(PortalSquare.Square,Plane), IsEmbedding F ∧ range F=domain c P r) ∧
      (∃ H : ↥(interior (domain c P r)) ≃ₜ ↥(FaceClosures.regionOpen c r), ∀ p, (H p).val=Q a b p.val) ∧
      frontier (domain c P r)=domain c P r ∩ (Q a b) ⁻¹' support c ∧
      ∀ p q, q∈domain c P r ∧ Q a b q=Q a b p ↔
        ∃ z, p∈hex z ∧ region c (project a b z)=r ∧ q=occurrence P z p) ∧
      ∀ dart : End c × Dir, ∃ (p : Fin 6 → C(unitInterval,Plane)), (∀ i, p i 1=p (i+1) 0) ∧
        ∀ i, IsEmbedding (p i) ∧ range (p i)⊆frontier (domain c P (mark c hc dart)) ∧
          range ((Q a b) ∘ p i)=RayTraceCover.traceSet c (side ((face c hc)^[i.val] dart).1)
            ((face c hc)^[i.val] dart).2 (vertex c ((face c hc)^[i.val] dart).1) := by
  obtain ⟨P,hP,along,rows⟩ := row_convex c hc cop pos
  have faces (r : Region c) :
      (∃ F : C(PortalSquare.Square,Plane), IsEmbedding F ∧ range F=domain c P r) ∧
      (∃ H : ↥(interior (domain c P r)) ≃ₜ ↥(FaceClosures.regionOpen c r), ∀ p, (H p).val=Q a b p.val) ∧
      frontier (domain c P r)=domain c P r ∩ (Q a b) ⁻¹' support c ∧
      ∀ p q, q∈domain c P r ∧ Q a b q=Q a b p ↔
        ∃ z, p∈hex z ∧ region c (project a b z)=r ∧ q=occurrence P z p := by
    obtain ⟨f,emb,rng⟩ := ClosedPhysicalFaces.developed_closed_disk c P hP along r (fun z d n h k => (rows r z d n h k).1)
    let F := (BrickChart.unbrick : C(Plane,Plane)).comp f
    have full : range F=domain c P r := by
      ext x; constructor
      · rintro ⟨t,rfl⟩
        obtain ⟨z,hz⟩ := mem_iUnion.mp (rng ▸ mem_range_self t)
        exact mem_iUnion.mpr ⟨z,(BrickChart.maps_brick _ _).2 hz⟩
      · intro h; obtain ⟨z,hz⟩ := mem_iUnion.mp h
        have hb := (BrickChart.maps_brick z.val (BrickChart.unbrick.symm x)).1 (by simpa using hz)
        obtain ⟨p,hp⟩ := (show BrickChart.unbrick.symm x∈range f from rng.symm ▸ mem_iUnion.mpr ⟨z,hb⟩)
        exact ⟨p,(congrArg BrickChart.unbrick hp).trans (BrickChart.unbrick.apply_symm_apply x)⟩
    have row (z d) (h₁ : z∈centers c P r) (h₂ : neighborCenter z d∈centers c P r) :
        c (project a b (anchor z d)) d=d := by
      have one : advance d z 1=neighborCenter z d := by rw [show 1=0+1 by rfl,advance_succ]; simp [advance]
      simpa [advance] using (rows r z d 1 h₁ (one.symm ▸ h₂)).2 0 (by decide)
    obtain ⟨inter,front⟩ := DevelopedFaceInterior.stratum c P hP along r row
    exact ⟨⟨F,BrickChart.unbrick.isEmbedding.comp emb,full⟩,inter,front,fiber_iff c P hP r⟩
  refine ⟨P,faces,fun dart => ?_⟩
  obtain ⟨p,closed,arcs⟩ := six_lifted_arcs c P hP along hc cop pos dart
  refine ⟨p,closed,fun i => ⟨(arcs i).1,?_,(arcs i).2.2⟩⟩
  rw [(faces _).2.2.1]
  rintro x ⟨u,rfl⟩
  refine ⟨(arcs i).2.1 (mem_range_self u),?_⟩
  have tr := (arcs i).2.2 ▸ (mem_range_self (f := (Q a b) ∘ p i) u)
  exact mem_iUnion.mpr ⟨_,(RayTraceCover.trace_front c hc _ _ tr).1⟩
end
end Toroidal.LiftedFaceWalk
