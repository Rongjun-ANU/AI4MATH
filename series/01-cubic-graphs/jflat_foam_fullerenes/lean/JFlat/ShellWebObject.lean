/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellDouble
import JFlat.ShellRays

/-! Embedded planar webs as objects of the collared slab category.
Khovanov and Robert, Foam evaluation and Kronheimer–Mrowka theories,
§3.1, use trivalent oriented graphs embedded piecewise linearly in
an oriented plane. Orientation here means an orientation of each edge.
A finite polygonal support has two germs at an ordinary point and
three at a vertex. This allows circles without trivalent vertices.
The vertical product has the required plane and seam charts. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology Filter
open PL (Space Plane atLevel xy)
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open Prescribed (Plan view traceEdge Arc PlaneDrawing)
open Splice.Directions (beam)
open scoped Classical

namespace WebObject
variable {A B W : Set Plane} {x : Space} {a b : Plane} {P : Prescribed.Diagram}
  {i j k : ℕ} {w : Web}

def lift (a : Plane) : Space := atLevel a 0

theorem injective : Function.Injective lift :=
  fun _ _ e => congrArg xy e

theorem segment (a b : Plane) :
    lift '' PL.interval a b = Between (lift a) (lift (PL.line a b 1)) := by
  have eq (s : ℝ) : lift (PL.line a b s) = PL.Cone.ray (lift a) (lift (PL.line a b 1)) s := by
    ext <;> simp [PL.line,lift,atLevel,PL.Cone.ray] <;> ring
  ext x
  constructor
  · rintro ⟨_,⟨s,h,rfl⟩,rfl⟩
    exact ⟨s,h,(eq s).symm⟩
  · rintro ⟨s,h,rfl⟩
    exact ⟨_,⟨s,h,rfl⟩,eq s⟩

theorem plane (p : PL.Polygonal A) : PL.Polyhedral (lift '' A) := by
  induction p with
  | empty => rw [image_empty]; exact .empty
  | segment a b => rw [segment]; exact between_poly _ _
  | join _ _ i j => rw [image_union]; exact .join i j

theorem profile (r : Arc a b A) : Splice.Directions.Profile (lift a) (lift b) (lift '' A) := by
  induction r with
  | @line a b e =>
    rw [segment,show PL.line a (b-a) 1 = b by ext <;> simp [PL.line]]
    exact Splice.Directions.segment (fun i => e (injective i))
  | @join a b c A B m n z i j =>
    rw [image_union]
    refine i.glue j ?_ (mem_image_of_mem _ m.ends.1) (mem_image_of_mem _ n.ends.2)
    rintro _ ⟨x,u,rfl⟩ ⟨y,v,g⟩
    exact congrArg _ (z x u (injective g ▸ v))

def rays (A : Set Plane) (a : Plane) := coneAt (lift '' A) (lift a)

theorem horizontal {v : Space} (m : v ∈ rays A a) : lift (xy v) = v := by
  obtain ⟨ε,p,k⟩ := test.mp m
  obtain ⟨b,_,t⟩ := k ε ⟨p,le_rfl⟩
  have z := congrArg PL.up t
  simp [lift,atLevel,PL.up,p.ne'] at z
  change (v.1,v.2.1,(0:ℝ)) = v
  exact Prod.ext rfl (Prod.ext rfl z.symm)

def wall (A : Set Plane) (a : Plane) := {v : Space | lift (xy v) ∈ rays A a}

theorem wall_chart {s : Site} (f : Rows (lift a) ⟨lift '' A,lift '' A,∅⟩ s) :
    Local.Same (wall A a) ((univ : Set ℝ) ×ˢ legs s.star.lower) := by
  let F := fun x => (PL.up x,f.f (lift (xy x)))
  let G := fun u : Axis => atLevel (xy (f.back u.2)) u.1
  refine Local.from_maps F G ?_ ?_ ?_ ?_ ?_
  · have := f.cont
    unfold F lift xy atLevel PL.up
    fun_prop
  · have := f.inv
    unfold G xy atLevel
    fun_prop
  · ext u
    constructor
    · rintro ⟨v,j,rfl⟩
      exact ⟨trivial,f.low.subset (mem_image_of_mem _ j)⟩
    rintro ⟨_,g⟩
    obtain ⟨v,i,h⟩ := f.low.symm.subset g
    have q := horizontal (show v ∈ rays A a from i)
    refine ⟨atLevel (xy v) u.1,?_,?_⟩
    · change lift (xy v) ∈ rays A a
      rwa [q]
    exact Prod.ext rfl (by change f.f (lift (xy v)) = u.2; rwa [q])
  · intro v i
    change atLevel (xy (f.back (f.f (lift (xy v))))) (PL.up v) = v
    rw [f.left _ (.inl (.inl i))]
    rfl
  · have h : f.f 0 = 0 := by simpa using f.radial 0 0 le_rfl
    exact Prod.ext rfl h

theorem wall_near (p : PL.Polygonal A) (h : x ∈ Scene.bandAt A)
    (j : PL.up x ∈ Ioo (0:ℝ) 1) :
    Neighborhood (Scene.bandAt A) x (wall A (xy x)) 0 := by
  apply translate_near h
  have c : Continuous (fun y => lift (xy y)) := by unfold lift xy atLevel; fun_prop
  filter_upwards [Scene.in_slab j,(c.tendsto x).eventually (cone_near (plane p) _)] with y m t
  change (y ∈ slab ∧ xy y ∈ A) ↔ lift (xy (y-x)) ∈ rays A (xy x)
  rw [and_iff_right m,rays,show lift (xy (y-x)) = lift (xy y) - lift (xy x) by ext <;> simp [lift,xy,atLevel]]
  exact (injective.mem_set_image.symm).trans t

/-- Valence is read on the embedded subset. An unmarked bend has
two distinct rays even when the incident arcs share a label. -/
structure Trivalent (A W : Set Plane) : Prop where
  polygonal : PL.Polygonal A
  vertices : W.Finite
  part : W ⊆ A
  edge : ∀ a ∈ A, a ∉ W → Splice.Directions.Pair (lift '' A) (lift a)
  node : ∀ a ∈ W, ∃ u v w : Space, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ rays A a = beam u ∪ beam v ∪ beam w

theorem Trivalent.cylinder (s : Trivalent A W) :
    Scene.Foam (Scene.cylinder (A,W)) := by
  refine ⟨Scene.prism s.polygonal,Scene.columns s.vertices,
    fun _ h => ⟨h.1,s.part h.2⟩,?_,List.nodup_nil⟩
  intro x h j
  change x ∈ Scene.bandAt A at h
  change Local.Ordinary (Scene.bandAt A) (Scene.bandAt W) x
  have k := wall_near s.polygonal h j
  by_cases l : xy x ∈ W
  · obtain ⟨u,v,w,b,c,d,e,f,g,i⟩ := s.node _ l
    obtain ⟨r⟩ := Splice.Directions.three i b c d e f g
    exact .inr ⟨⟨h.1,l⟩,.inl (Local.carry k (wall_chart r))⟩
  obtain ⟨u,v,b,c,d,e⟩ := s.edge _ h.2 l
  obtain ⟨r⟩ := Splice.Directions.two e b c d
  have a := wall_chart r
  rw [← Local.vertical .edge Site.edge.star.lower rfl rfl rfl] at a
  exact .inl ⟨fun n => l n.2,.inr (Local.carry k
    (a.then_map ((Local.normalize .edge).then_map Local.flat)))⟩

/-- The geometric web and its exact support and vertex set.
The ambient category may also admit boundary pairs for which no
valence test has yet been supplied. -/
def Boundary := {G : Scene.WebEnd // Trivalent G.1 G.2}

def object (G : Boundary) : Scene.Obj := ⟨G.val,G.property.cylinder⟩

def objects : Boundary ≃ {O : Scene.Obj // Trivalent O.val.1 O.val.2} where
  toFun G := ⟨object G,G.property⟩
  invFun O := ⟨O.val.val,O.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem object_injective : Function.Injective object :=
  fun _ _ e => Subtype.ext (congrArg (fun O : Scene.Obj => O.val) e)

theorem rays_mono (a : Plane) (h : A ⊆ B) : rays A a ⊆ rays B a :=
  Splice.cone_mono _ (image_mono h)

theorem trace (p : Plan P) {u : Space} :
    u ∈ rays (view P all) a ↔ ∃ i, a ∈ traceEdge P i ∧ u ∈ rays (traceEdge P i) a := by
  constructor
  · induction P with
    | nil =>
      have j : lift '' view [] all = ∅ := by simp [view]
      rw [rays,j,Splice.absent PL.Polyhedral.empty (notMem_empty _)]
      exact False.elim
    | cons e P ih =>
      have h := p e (List.mem_cons_self ..)
      have k : Plan P := fun f m => p _ (List.mem_cons_of_mem _ m)
      have b : view (e::P) all = e.2 ∪ view P all := by ext; simp [view,all]
      rw [rays,b,image_union,cone_union (plane h) (plane k.whole)]
      rintro (m|m)
      · have q : e.2 ⊆ traceEdge (e::P) e.1 := fun _ i => ⟨_,List.mem_cons_self ..,rfl,i⟩
        have r : a ∈ e.2 := by
          by_contra d
          rw [Splice.absent (plane h) (mt injective.mem_set_image.mp d)] at m
          exact m
        exact ⟨_,q r,rays_mono _ q m⟩
      obtain ⟨i,v,t⟩ := ih k m
      have g : traceEdge P i ⊆ traceEdge (e::P) i := by
        rintro _ ⟨w,o,d,u⟩
        exact ⟨_,List.mem_cons_of_mem _ o,d,u⟩
      exact ⟨i,g v,rays_mono _ g t⟩
  rintro ⟨i,_,m⟩
  exact rays_mono _ (Prescribed.trace_sub _ _) m

/-- Each oriented edge is a simple polygonal arc. Splitting a loop
into two arcs permits parallel edges and vertexless circles. At
artificial subdivision points one edge ends and the next starts.
No source or sink convention is imposed at a trivalent vertex. -/
structure Directed (P : Prescribed.Diagram) (W : Set Plane) where
  first : ℕ → Plane
  last : ℕ → Plane
  plan : Plan P
  finite : W.Finite
  arc : ∀ i, (traceEdge P i).Nonempty → Arc (first i) (last i) (traceEdge P i)
  contact : ∀ i j, i ≠ j → traceEdge P i ∩ traceEdge P j ⊆ {first i,last i}
  triple : ∀ x ∈ W, ∃ i j k : ℕ, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∀ l, x ∈ traceEdge P l ↔ l = i ∨ l = j ∨ l = k
  splice : ∀ x ∉ W, ∀ i, x ∈ traceEdge P i → x ∈ ({first i,last i} : Set Plane) →
    ∃ j k : ℕ, j ≠ k ∧ x = last j ∧ x = first k ∧
      ∀ l, x ∈ traceEdge P l ↔ l = j ∨ l = k

namespace Directed
variable (d : Directed P W)

include d in
theorem vertex (a : Plane) (h : a ∈ W) : a ∈ view P all := by
  obtain ⟨i,j,k,_,_,_,t⟩ := d.triple a h
  exact Prescribed.trace_sub _ i ((t _).mpr (.inl rfl))

theorem tip (r : a ∈ traceEdge P i) (h : a ∈ ({d.first i,d.last i} : Set Plane)) :
    Splice.Directions.Single (lift '' traceEdge P i) (lift a) := by
  have g := profile (d.arc i ⟨_,r⟩)
  rcases h with rfl|h
  · exact g.first
  rw [mem_singleton_iff] at h
  rw [h]
  exact g.last

include d in
theorem separate (q : i ≠ j) {u v : Space} (h : ‖u‖ = 1)
    (m : rays (traceEdge P i) a = beam u) (n : rays (traceEdge P j) a = beam v) :
    u ≠ v := by
  refine Splice.Directions.distinct
    ((Set.finite_singleton (d.last i) |>.insert (d.first i)).image lift) ?_ h m n
  rw [← Set.image_inter injective]
  exact image_mono (d.contact i j q)

include d in
theorem node (r : a ∈ W) :
    ∃ u v w : Space, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ rays (view P all) a = beam u ∪ beam v ∪ beam w := by
  obtain ⟨i,j,k,b,c,e,t⟩ := d.triple _ r
  have m := (t i).mpr (.inl rfl)
  have n := (t j).mpr (.inr (.inl rfl))
  have p := (t k).mpr (.inr (.inr rfl))
  obtain ⟨u,g,o⟩ := d.tip m (d.contact _ _ b ⟨m,n⟩)
  obtain ⟨v,h,s⟩ := d.tip n (d.contact _ _ e ⟨n,p⟩)
  obtain ⟨w,l,f⟩ := d.tip p (d.contact _ _ c.symm ⟨p,m⟩)
  refine ⟨_,_,_,g,h,l,d.separate b g o s,d.separate c g o f,d.separate e h s f,?_⟩
  rw [← o,← s,← f]
  ext z
  rw [trace d.plan]
  constructor
  · rintro ⟨x,q,r⟩
    rcases (t _).mp q with rfl|rfl|rfl
    · exact .inl (.inl r)
    · exact .inl (.inr r)
    exact .inr r
  rintro ((r|r)|r)
  · exact ⟨_,m,r⟩
  · exact ⟨_,n,r⟩
  exact ⟨_,p,r⟩

include d in
theorem edge (r : a ∈ view P all) (h : a ∉ W) :
    Splice.Directions.Pair (lift '' view P all) (lift a) := by
  obtain ⟨e,m,_,b⟩ := r
  let i := e.1
  have s : a ∈ traceEdge P i := ⟨e,m,rfl,b⟩
  by_cases p : a ∈ ({d.first i,d.last i} : Set Plane)
  · obtain ⟨j,k,g,_,_,t⟩ := d.splice _ h i s p
    have n := (t j).mpr (.inl rfl)
    have f := (t k).mpr (.inr rfl)
    obtain ⟨u,c,q⟩ := d.tip n (d.contact _ _ g ⟨n,f⟩)
    obtain ⟨v,l,w⟩ := d.tip f (d.contact _ _ g.symm ⟨f,n⟩)
    refine ⟨_,_,c,l,d.separate g c q w,?_⟩
    rw [← q,← w]
    ext z
    rw [← rays,trace d.plan]
    constructor
    · rintro ⟨x,y,z⟩
      rcases (t _).mp y with rfl|rfl
      · exact .inl z
      exact .inr z
    rintro (z|z)
    · exact ⟨_,n,z⟩
    exact ⟨_,f,z⟩
  have l : rays (view P all) a = rays (traceEdge P i) a := by
    refine Subset.antisymm ?_ (rays_mono _ (Prescribed.trace_sub P i))
    intro v g
    obtain ⟨j,n,f⟩ := (trace d.plan).mp g
    have t : i = j := by
      by_contra q
      exact p (d.contact _ _ q ⟨s,n⟩)
    exact t.symm ▸ f
  obtain ⟨u,v,g,c,n,f⟩ := (profile (d.arc i ⟨_,s⟩)).mid _ (mem_image_of_mem _ s)
    (fun t => p (.inl (injective t))) (fun t => p (.inr (injective t)))
  exact ⟨_,_,g,c,n,l.trans f⟩

include d in
theorem trivalent : Trivalent (view P all) W :=
  ⟨d.plan.whole,d.finite,fun _ => d.vertex _,fun _ r => d.edge r,fun _ => d.node⟩

end Directed

theorem orient (p : PlaneDrawing P w W) (u : Unlooped w) : Nonempty (Directed P W) := by
  have a (i : ℕ) : ∃ x y : Plane, (traceEdge P i).Nonempty →
      x ∈ W ∧ y ∈ W ∧ Arc x y (traceEdge P i) ∧
      ∀ z ∈ traceEdge P i, z ∈ W → z = x ∨ z = y := by
    by_cases m : (traceEdge P i).Nonempty
    · obtain ⟨z,h⟩ := m
      obtain ⟨x,r,y,s,f,g⟩ := p.arcs i (p.active i h)
      exact ⟨_,_,fun _ => ⟨r,s,f,g⟩⟩
    exact ⟨0,0,fun h => False.elim (m h)⟩
  choose first last k using a
  refine ⟨⟨first,last,p.plan,p.finite,fun i h => (k i h).2.2.1,?_,?_,?_⟩⟩
  · intro i j ne x h
    exact (k i ⟨_,h.1⟩).2.2.2 _ h.1 (p.separate i j ne h)
  · intro x h
    obtain ⟨⟨i,j,l⟩,m,t⟩ := p.vertices x h
    have n := u _ m
    simp [labels] at n t
    exact ⟨i,j,l,n.1.1,n.1.2,n.2,t⟩
  intro x h i q v
  have t := k i ⟨_,q⟩
  rcases v with e|e
  · exact False.elim (h (e.symm ▸ t.1))
  rw [mem_singleton_iff] at e
  exact False.elim (h (e.symm ▸ t.2.1))

theorem drawing (p : PlaneDrawing P w W) (u : Unlooped w) : Trivalent (view P all) W :=
  (orient p u).some.trivalent

/-- On a directed segment the outgoing germs are the positive
multiples of its direction, based anywhere except at the terminal
point. Concatenation takes the union, so the new segment determines
the outgoing direction at a bend. -/
inductive Orients : Plane → Plane → Set Plane → Set (Plane × Plane) → Prop
  | line {a b : Plane} (ne : a ≠ b) : Orients a b (PL.interval a (b-a))
      {p | p.1 ∈ PL.interval a (b-a) ∧ p.1 ≠ b ∧ ∃ t : ℝ, 0 < t ∧ p.2 = t • (b-a)}
  | join {a b c : Plane} {A B : Set Plane} {R S : Set (Plane × Plane)}
      (left : Orients a b A R) (right : Orients b c B S)
      (meet : ∀ x ∈ A, x ∈ B → x = b) : Orients a c (A ∪ B) (R ∪ S)

theorem along (r : Arc a b A) : ∃ R, Orients a b A R := by
  induction r with
  | line n => exact ⟨_,.line n⟩
  | join _ _ m i j =>
    obtain ⟨_,p⟩ := i
    obtain ⟨_,q⟩ := j
    exact ⟨_,.join p q m⟩

def Carries (d : Directed P W) (O : Set (Plane × Plane)) : Prop :=
  ∃ R : ℕ → Set (Plane × Plane), O = ⋃ i, R i ∧
    ∀ i, (traceEdge P i = ∅ ∧ R i = ∅) ∨ Orients (d.first i) (d.last i) (traceEdge P i) (R i)

theorem outgoing (d : Directed P W) : ∃ O, Carries d O := by
  have g (i : ℕ) : ∃ R, (traceEdge P i = ∅ ∧ R = ∅) ∨
      Orients (d.first i) (d.last i) (traceEdge P i) R := by
    rcases (traceEdge P i).eq_empty_or_nonempty with e|h
    · exact ⟨∅,.inl ⟨e,rfl⟩⟩
    obtain ⟨R,r⟩ := along (d.arc i h)
    exact ⟨R,.inr r⟩
  choose R m using g
  exact ⟨_,R,rfl,m⟩

/-- An embedded web retains its oriented germs, support and trivalent
vertices. Labels and subdivisions occur only in the proof that the
web has a finite presentation. -/
structure Oriented where
  support : Set Plane
  vertices : Set Plane
  directions : Set (Plane × Plane)
  presented : ∃ P : Prescribed.Diagram, support = view P all ∧
    ∃ d : Directed P vertices, Carries d directions

def present (d : Directed P W) : Oriented :=
  ⟨view P all,W,(outgoing d).choose,P,rfl,d,(outgoing d).choose_spec⟩

theorem realized (p : PlaneDrawing P w W) (u : Unlooped w) :
    ∃ G : Oriented, G.support = view P all ∧ G.vertices = W :=
  ⟨present (orient p u).some,rfl,rfl⟩

def empty : Oriented := by
  have d : Directed [] ∅ :=
    ⟨fun _ => 0,fun _ => 0,by simp [Prescribed.Plan],finite_empty,
      by simp [traceEdge,view],by simp [traceEdge,view],by simp,by simp [traceEdge,view]⟩
  exact ⟨∅,∅,∅,[],by simp [view],d,fun _ => ∅,by simp,fun _ => .inl ⟨by simp [traceEdge,view],rfl⟩⟩

namespace Oriented
variable (G : Oriented)

theorem trivalent : Trivalent G.support G.vertices := by
  obtain ⟨_,e,d,_⟩ := G.presented
  rw [e]
  exact d.trivalent

def boundary : Boundary := ⟨(G.support,G.vertices),G.trivalent⟩

def forget : Scene.Obj := object G.boundary

theorem ext {G H : Oriented} (p : G.forget = H.forget) (q : G.directions = H.directions) :
    G = H := by
  have h : G.support = H.support := congrArg (fun O : Scene.Obj => O.val.1) p
  have v : G.vertices = H.vertices := congrArg (fun O : Scene.Obj => O.val.2) p
  cases G
  cases H
  simp only at h v q
  subst_vars
  rfl

end Oriented

theorem source_eq : empty.forget = source := rfl

theorem target_eq (d : Directed P W) (R : Representative P W) :
    (present d).forget = target d.plan d.finite R := rfl

/-- Horizontal sections use the fixed coordinates of the slab. -/
def cut (top : Bool) (S : Set Space) : Set Plane :=
  {x | atLevel x (if top then 1 else 0) ∈ S}

theorem at_cut {top : Bool} {r : ℝ} {S : Set Space} (p : 0 < r)
    (h : Scene.Collar top r S A) : cut top S = A := by
  ext x
  apply h
  · cases top <;> norm_num [slab,PL.up,atLevel]
  cases top <;> simpa [Scene.depth,PL.up,atLevel] using p.le

theorem boundary_cut {top : Bool} {F : Scene} {G : Oriented}
    (h : Scene.EdgeAt top F G.forget.val) :
    cut top F.body = G.support ∧ cut top F.seam = G.vertices ∧
      cut top {x | x ∈ F.dots} = ∅ := by
  obtain ⟨r,p,_,f,g⟩ := h
  refine ⟨at_cut p f,at_cut p g,eq_empty_of_forall_notMem ?_⟩
  intro x m
  have z := (F.valid _ m).2
  cases top <;> norm_num [PL.up,atLevel] at z

/-- The objects at a common end have to agree as oriented webs.
Each arrow retains the ordinary foam data of its slab class. -/
structure Arrow (G H : Oriented) where
  underlying : Scene.Arrow G.forget H.forget

namespace Arrow
variable {G H L M : Oriented}

def forget (G H : Oriented) : Arrow G H ≃ Scene.Arrow G.forget H.forget where
  toFun := underlying
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

def identity (G : Oriented) : Arrow G G := ⟨Scene.identity G.forget⟩

/-- In the order UV of Khovanov and Robert, V is below U. -/
def comp (U : Arrow H L) (V : Arrow G H) : Arrow G L :=
  ⟨Scene.comp V.underlying U.underlying⟩

theorem identity_comp (V : Arrow G H) : comp (identity H) V = V :=
  (forget G H).injective (Scene.comp_identity V.underlying)

theorem comp_identity (V : Arrow G H) : comp V (identity G) = V :=
  (forget G H).injective (Scene.identity_comp V.underlying)

theorem comp_assoc (U : Arrow L M) (V : Arrow H L) (X : Arrow G H) :
    comp (comp U V) X = comp U (comp V X) :=
  (forget G M).injective (Scene.comp_assoc X.underlying V.underlying U.underlying).symm

def Represents (F : Scene) (V : Arrow G H) : Prop :=
  Scene.Foam F ∧ Scene.EdgeAt false F G.forget.val ∧ Scene.EdgeAt true F H.forget.val ∧
    Quot.mk Scene.Related F = V.underlying.val.val

theorem represented (V : Arrow G H) : ∃ F, Represents F V := V.underlying.property

theorem cylinder (G : Oriented) : Represents (Scene.cylinder G.forget.val) (identity G) :=
  ⟨G.forget.property,Scene.tube _ _,Scene.tube _ _,rfl⟩

theorem stack {U : Arrow H L} {V : Arrow G H} {F J : Scene}
    (u : Represents F U) (v : Represents J V) : Represents (J.stack F) (comp U V) := by
  refine ⟨v.1.stack u.1 v.2.2.1 u.2.1 H.forget.property,v.2.1.bottom F,u.2.2.1.top J,?_⟩
  change Quot.mk Scene.Related (J.stack F) =
    Scene.compose V.underlying.val.val U.underlying.val.val
  rw [← v.2.2.2,← u.2.2.2,Scene.compose_mk]

theorem cuts {F : Scene} {V : Arrow G H} (m : Represents F V) :
    (cut false F.body = G.support ∧ cut false F.seam = G.vertices ∧
      cut false {x | x ∈ F.dots} = ∅) ∧
    (cut true F.body = H.support ∧ cut true F.seam = H.vertices ∧
      cut true {x | x ∈ F.dots} = ∅) :=
  ⟨boundary_cut m.2.1,boundary_cut m.2.2.1⟩

end Arrow

/-- The boundary valence proof supplies the whole cylinder, even
if the class of fillings is empty. No prior filling is needed. -/
def toArrow (g : Trivalent (view P all) W) :
    FullClass P W ↪ Scene.Arrow source (object ⟨webEnd P W,g⟩) where
  toFun X := ⟨asArrow X,by
    induction X using Quot.inductionOn with
    | _ B => exact ⟨_,Scene.actual B,(collared B).1,(collared B).2,rfl⟩⟩
  inj' := fun _ _ h => asArrow.injective (congrArg Subtype.val h)

theorem surjective (g : Trivalent (view P all) W) : Function.Surjective (toArrow g) := by
  intro Y
  obtain ⟨a,f,i,j,t⟩ := Y.property
  obtain ⟨B,b⟩ := Scene.complete f g.cylinder i j
  refine ⟨Quot.mk full B,Subtype.ext (Subtype.ext ?_)⟩
  exact (Quot.sound b).symm.trans t

def boundaryEquiv (g : Trivalent (view P all) W) :
    FullClass P W ≃ Scene.Arrow source (object ⟨webEnd P W,g⟩) :=
  Equiv.ofBijective (toArrow g) ⟨(toArrow g).injective,surjective g⟩

theorem agrees (d : Directed P W) (R : Representative P W) (X : FullClass P W) :
    boundaryEquiv d.trivalent X = arrowEquiv d.plan d.finite R X := rfl

/-- Identification of all collared arrows from the empty web to
any oriented planar web with the prescribed support. -/
def classes (G : Oriented) (e : G.support = view P all) :
    FullClass P G.vertices ≃ Arrow empty G := by
  cases G with
  | mk A W O h =>
    change A = _ at e
    subst A
    let H : Oriented := ⟨view P all,W,O,h⟩
    exact (boundaryEquiv H.trivalent).trans (Arrow.forget empty H).symm

theorem classes_mk (G : Oriented) (e : G.support = view P all) (R : Representative P G.vertices) :
    Arrow.Represents (scene R) (classes G e (Quot.mk full R)) := by
  cases G with
  | mk A W O h =>
    change A = _ at e
    subst A
    exact ⟨Scene.actual R,(collared R).1,(collared R).2,rfl⟩

def drawingEquiv (p : PlaneDrawing P w W) (u : Unlooped w) :
    FullClass P W ≃ Arrow empty (present (orient p u).some) :=
  classes (P:=P) (present (orient p u).some) rfl

end WebObject
end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
