/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.DiskLocal
import JFlat.RimColors

/-! Every singular point of a triangulated strip is incident to the
three classes of a vertex on one of its boundary webs. A Tait coloring
on that end therefore supplies all three limiting colors. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set MarkedInput Sewn Sewn.Film

variable {a : Input} {j : ℕ} {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!}
  {P : Strip a j X Y} (B : Film.Triangulated P)

include B

theorem strip_witness {x : Rays.XYZ} (hx : x ∈ P.support \ P.regular) :
    ∃ o, ∃ v ∈ graph a j o, ∀ e ∈ labels v, ∃ A ∈ scene a j,
      x ∈ Film.Closed A ∧ key a j A.owner = key a j (o,e) := by
  obtain ⟨s,n⟩ := hx
  have loc : ∃ L ∈ verticesOf (scene a j) ++ sidesOf (scene a j),
      Film.Incident (scene a j) x L := by
    rcases B.exhaustive x s with ⟨p,hp,rfl⟩ | ⟨e,he,h⟩ | ⟨A,m,h⟩
    · exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩),(B.vertices hp).1⟩
    · exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩),(B.edges he h).1⟩
    · exact (n (B.faces m h).2).elim
  obtain ⟨L,hL,inc⟩ := loc
  have ns : sharp a j L ≠ true := by
    intro d
    apply n
    rw [B.smooth]
    exact (Film.regular_iff B.product B.joined B.links (B.carrier ▸ s) inc).mpr d
  have q := (Bool.and_eq_true_iff.mp B.count).1
  have d := List.all_eq_true.mp (Bool.and_eq_true_iff.mp q).2 L hL
  obtain ⟨l,hl,keys⟩ := List.any_eq_true.mp
    ((Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp d).2).resolve_left ns)
  obtain ⟨o,_,g⟩ := List.mem_flatMap.mp hl
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp g
  refine ⟨o,v,hv,?_⟩
  intro e he
  have p := List.all_eq_true.mp keys _ (List.mem_map.mpr ⟨e,he,rfl⟩)
  obtain ⟨A,ha,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp p)
  exact ⟨A,((inc A).mp ha).1,((inc A).mp ha).2,eq⟩

theorem strip_near_iff (f : Components P.regular → ℕ) (k : ℕ) (x : Rays.XYZ) :
    x ∈ nearColor f k ↔ ∃ A ∈ scene a j, f (P.face A.owner) = k ∧ x ∈ Film.Closed A := by
  let _ := P.finite
  let F := fun i => if f i = k then 1 else (0 : ℕ)
  have eq : nearColor f k = closure (chosen F 0) := by
    unfold nearColor
    congr 1
    ext
    simp [chosen,F]
  rw [eq,closure_chosen,B.retained F 0]
  simp [F]

theorem strip_colors (f : Components P.regular → ℕ)
    (ink : ∀ o, ∃ c, Exhaust.Tait (graph a j o) (hue c) ∧ P.reads o c f) :
    ∀ x ∈ P.support \ P.regular, ∀ k < 3, x ∈ nearColor f k := by
  intro x hx k hk
  obtain ⟨o,v,hv,wit⟩ := strip_witness B hx
  obtain ⟨c,t,read⟩ := ink o
  obtain ⟨e,he,r⟩ : ∃ e ∈ labels v, hue c e = k := by
    have z := t v hv
    simp [labels]
    dsimp at z
    omega
  have m : e ∈ edges (graph a j o) := (unordered_perm _).mem_iff.mpr
    (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,hv,he⟩))
  obtain ⟨A,ha,u,d⟩ := wit _ he
  obtain ⟨g,eq⟩ := color_key P f B.links
  refine (strip_near_iff B f k x).mpr ⟨A,ha,?_,u⟩
  rw [← eq _ (owner_present B.joined ha),d,eq (o,e) m,read e m,r]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic

/-! The intrinsic color test is preserved by every attachment. To
recover the intermediate Tait coloring it suffices to restrict to
the old half, below the gluing plane. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Film Film.Boundary
open PL (xy atLevel)

namespace AttachColors
variable {j : ℕ} {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!}
    (P : Strip a j X Y) (o : Bool) (U : Body (Sewn.diagram (a:=a) (j:=j) X Y o))
    (t : U.Traced) (F : P.PaintAll o U)

theorem strip_map : Carries (dock U o) (P.strip o U F) F := by
  refine ⟨fun x h => .inr ⟨_,h,rfl⟩,?_⟩
  intro x m n
  have y : dock U o x ∈ P.upper o U := ⟨_,m,rfl⟩
  rw [Strip.strip,Function.comp_apply,P.moved_at o U m y rfl]
  simp only [Function.comp_apply,push_atom]

theorem base_map : Carries (Homeomorph.refl _) (P.base o U F) F :=
  ident_carries subset_union_left F

theorem only_below (x : XYZ) (h : PL.up x < U.height+1) (m : x ∈ P.smooth o U) :
    x ∈ U.regular := by
  rcases m with m|⟨y,p,rfl⟩
  · exact m
  obtain ⟨l,r⟩ := P.bounds y (P.subset p)
  change U.height + 1 + level o (PL.up y) < U.height + 1 at h
  cases o <;> simp only [level,Bool.false_eq_true,↓reduceIte] at h <;> linarith

theorem all_near {c : Paint} (B : Film.Triangulated P)
    (src : AtRim (Sewn.diagram (a:=a) (j:=j) X Y o))
    (dst : AtRim (Sewn.diagram (a:=a) (j:=j) X Y (!o)))
    (i : LocalRule U) (q : P.legal o U c F) : Full (P.whole o U) F := by
  obtain ⟨m,d,b,u,v⟩ := q
  have left := (i b.val b.property _).mp u
  have both : ∀ y, ∃ c, Exhaust.Tait (graph a j y) (hue c) ∧ P.reads y c (P.strip o U F) := by
    intro y
    rcases (show y = o ∨ y = (!o) by cases o <;> cases y <;> decide) with rfl|rfl
    · exact ⟨_,src.2.2.sound _ b.property,v⟩
    exact ⟨_,dst.2.2.sound _ m,d⟩
  have right : Full P.support (P.strip o U F) := strip_colors B _ both
  rintro x ⟨h,n⟩ k p
  rcases h with h|⟨y,h,rfl⟩
  · exact (base_map P o U F).bring (show Full U.support _ from left.2.1) h n k p
  exact (strip_map P o U F).bring right h n k p

include t in
theorem local_join (B : Film.Triangulated P) (l : U.Collared) (i : LocalRule U)
    (src : AtRim (Sewn.diagram (a:=a) (j:=j) X Y o))
    (dst : AtRim (Sewn.diagram (a:=a) (j:=j) X Y (!o)))
    (v : Visible (Sewn.diagram (a:=a) (j:=j) X Y o)) : LocalRule (P.attach o U t) := by
  let T := P.attach o U t
  intro c mc f
  have r := P.traced o U t dst.2.1 dst.2.2
  change P.PaintAll o U at f
  constructor
  · intro q
    let g : T.Color c := ⟨_,q⟩
    exact ⟨r.three g,all_near P o U f B src dst i q,fun e h u b p => r.agrees g e h u b p⟩
  · rintro ⟨b,y,z⟩
    have sub : MapsTo (Homeomorph.refl XYZ) U.support (P.whole o U) := fun _ p => .inl p
    have n : Full U.support (P.base o U f) :=
      restrict_colors l (base_map P o U f) y sub (only_below P o U)
    obtain ⟨d,s⟩ := v.recover l t (P.base o U f) src i (fun _ => b _) n
    refine ⟨mc,?_,d,s,P.forced o U t s⟩
    intro e he
    obtain ⟨x,m⟩ := dst.2.1 _ he
    have q := (P.openEdge (!o) x 0 le_rfl zero_le_one).mpr ⟨e,he,m⟩
    have eq : dock U o (atLevel x (level (!o) 0)) = T.lid x := by
      rw [at_roof,Body.lid,show T.height = U.height + 3 from rfl]
      ring_nf
    have a := strip_map P o U f
    have w := a.color _ q (a.inside q)
    rw [← P.contact (!o) e he x m q,w]
    have g : T.lid x ∈ T.regular := eq ▸ (show dock U o _ ∈ T.regular from a.inside q)
    exact (congrArg f (by apply Subtype.ext; simp only [atom]; rw [eq]; rfl)).trans (z e he x m g)

end AttachColors

theorem local_body (g : Realized G) (l : Corners a) (views : Views G)
    (h : Registered (G.sources (start C)) D) (v : Visible V) : LocalRule D := by
  induction h with
  | initial D q =>
    obtain ⟨A,_,e⟩ := q
    exact e ▸ local_carrier A
  | disk P u =>
    obtain ⟨_,_,j⟩ := v.drawn
    exact DiskColors.local_disk _ j P u
  | mark _ _ ih => exact ih v
  | @join p j X Y P use r o U h t out ih =>
    obtain ⟨B,_,src⟩ := allowed P g l use
    have w := views.along use o
    exact AttachColors.local_join P o U t B (collared G h) (ih w) (src o) out w

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic

/-! The accepted colors of a closed stack are determined by the
regular locus and the three colors at its singular points. In
particular no choice of seam cut enters the color predicate. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Film Film.Boundary
open PL (xy atLevel)

def ColoringRule (S : Sheet) := ∀ f, S.accept f ↔ (∀ i, f i < 3) ∧ Full S.support f

namespace PairColors
open Stack
variable (D E : Body V) (F : Stack.PaintAll D E)

theorem lower : Carries (Homeomorph.refl _) (Stack.first D E F) F :=
  ident_carries subset_union_left F

theorem higher : Carries (Stack.turn D E) (Stack.second D E F) F := by
  refine ⟨fun x h => .inr ⟨_,h,rfl⟩,?_⟩
  intro x m n
  have y : Stack.turn D E x ∈ Stack.upper D E := ⟨_,m,rfl⟩
  rw [Stack.second,Function.comp_apply,reflect_at D E m y rfl]
  simp only [Function.comp_apply,push_atom]

theorem bound_left (x : XYZ) (h : PL.up x < D.height+1) (m : x ∈ Stack.smooth D E) :
    x ∈ D.regular := by
  rcases m with m|⟨y,p,rfl⟩
  · exact m
  have u := (E.limits _ (E.subset p)).2
  change D.height+1+(E.height+1)-PL.up y < D.height+1 at h
  linarith

theorem bound_right (x : XYZ) (h : PL.up x < E.height+1) (m : Stack.turn D E x ∈ Stack.smooth D E) :
    x ∈ E.regular := by
  rcases m with m|m
  · have u : D.height+1+(E.height+1)-PL.up x ≤ D.height+1 := (D.limits _ (D.subset m)).2
    linarith
  exact (Stack.turn D E).injective.mem_set_image.mp m

theorem rule (a : D.Traced) (b : E.Traced)
    (l : D.Collared) (r : E.Collared) (p : LocalRule D) (q : LocalRule E)
    (v : Visible V) (o : AtRim V) :
    ColoringRule (Stack.close D E a b o.2.2) := by
  intro f
  change Stack.PaintAll D E at f
  constructor
  · intro m
    refine ⟨(Stack.close D E a b o.2.2).bounded _ m,?_⟩
    change Full (Stack.whole D E) f
    obtain ⟨⟨c,u⟩,⟨d,t⟩⟩ := m
    have left := (p c.val c.property _).mp u
    have right := (q d.val d.property _).mp t
    rintro x ⟨h,n⟩ k g
    rcases h with h|⟨y,h,rfl⟩
    · exact (lower D E f).bring (show Full D.support _ from left.2.1) h n k g
    exact (higher D E f).bring (show Full E.support _ from right.2.1) h n k g
  · rintro ⟨m,n⟩
    change Full (Stack.whole D E) f at n
    have l' := restrict_colors l (lower D E f) n (fun _ h => .inl h) (bound_left D E)
    have r' := restrict_colors r (higher D E f) n (fun _ h => .inr ⟨_,h,rfl⟩) (bound_right D E)
    exact ⟨v.recover l a _ o p (fun _ => m _) l',v.recover r b _ o q (fun _ => m _) r'⟩

end PairColors

variable {b : Bool} (m : (w,b) ∈ Disk.marked) (g : Realized G) (l : Corners a)
  (u : Views G) (v : Visible V)

include g l u v in
theorem stack_colors (o : AtRim V) (X Y : (family G C V m).Generator) :
    ColoringRule ((family G C V m).sheet X Y) :=
  PairColors.rule _ _ (Registered.properties X.property).1 (Registered.properties Y.property).1
    (collared G X.property) (collared G Y.property) (local_body g l u X.property v)
    (local_body g l u Y.property v) v o

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic

/-! Calculate a closed foam directly from its two subsets and dots.
There is no supplied coloring predicate, cellular count, choice of
drawing, or gluing decomposition in the resulting rational function. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Film Film.Boundary
open PL (xy atLevel)

open Sheet.KR

def colors (S U : Piece) := {f : Components U → ℕ // (∀ i, f i < 3) ∧ Full S f}

@[instance_reducible] def finiteColors (S U : Piece) [Finite (Components U)] :
    Fintype (colors S U) := by
  let label : colors S U → Components U → Fin 3 :=
    fun f i => ⟨f.val i,f.property.1 i⟩
  have inj : Function.Injective label :=
    fun _ _ e => Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i))
  let _ := Finite.of_injective _ inj
  exact Fintype.ofFinite _

def chi {S U : Piece} (f : colors S U) (k : ℕ) := Sweep.euler (band f.val (· ≠ k))

def raw (S U : Piece) (dots : List (↥U)) [Finite (Components U)] : Frac :=
  let _ := finiteColors S U
  ∑ f : colors S U, (dots.map fun v => var (f.val (atom v.property))).prod /
    ((var 1 + var 2)^(chi f 0 / 2) * (var 0 + var 2)^(chi f 1 / 2) *
      (var 0 + var 1)^(chi f 2 / 2))

def closed_law (S U : Piece) (dots : List (↥U)) [Finite (Components U)] :=
  (∀ f : colors S U, 2 ∣ chi f 0 ∧ 2 ∣ chi f 1 ∧ 2 ∣ chi f 2) ∧
  ∃ P : Elementary, raw S U dots = emb (insertElems P)

variable {S : Sheet}
def identify_colors (p : ColoringRule S) : S.Color ≃ colors S.support S.regular :=
  Equiv.subtypeEquivRight p

theorem raw_eq (p : ColoringRule S) (c : Evaluated S) :
    @raw S.support S.regular S.dots S.finite = rational S := by
  let _ := S.finite
  let _ := S.enumeration
  let _ := finiteColors S.support S.regular
  rw [← rational_eq c]
  symm
  exact Fintype.sum_equiv (identify_colors p) _ _ (fun _ => rfl)

theorem raw_iff (p : ColoringRule S) (c : Evaluated S) :
    @closed_law S.support S.regular S.dots S.finite ↔ ClosedFormula S := by
  rw [← formula_iff c,closed_law,Formula,raw_eq p c,rational_eq c]
  apply and_congr_left'
  exact (identify_colors p).forall_congr_right.symm

def Physical (F : Family V) :=
  (∀ X : F.Generator, LocalRule X.val ∧ Correct X.val) ∧
  ∀ X Y, let S := F.sheet X Y
    ColoringRule S ∧ Evaluated S ∧
      @raw S.support S.regular S.dots S.finite = rational S ∧
      (@closed_law S.support S.regular S.dots S.finite ↔ ClosedFormula S)

def External (F : Family V) := ∀ X Y, let S := F.sheet X Y
  @closed_law S.support S.regular S.dots S.finite

theorem use_raw {F : Family V} (i : Physical F) (h : External F) : InputAt F :=
  fun X Y _ => (i.2 X Y).2.2.2.mp (h X Y)

variable {b : Bool} (m : (w,b) ∈ Disk.marked)
  (g : Realized G) (l : Corners a) (u : Views G) (cut : ExactCuts G) (v : Visible V)

theorem realization (g : Realized G) (l : Corners a) (u : Views G) (cut : ExactCuts G)
    (v : Visible V) (o : AtRim V) (d : ExactCut V) :
    Physical (family G C V m) := by
  refine ⟨fun X => ⟨local_body g l u X.property v,realized_count g l cut X.property⟩,?_⟩
  intro X Y
  have r := stack_colors m g l u v o X Y
  have h := evaluated g l cut PageCount.disk_euler m d X Y
  exact ⟨r,h,raw_eq r h,raw_iff r h⟩

theorem all_pairs (g : Realized G) (l : Corners a) (u : Views G) (cut : ExactCuts G) :
    AtCorners G (start C) l Physical :=
  ⟨realization _ g l u cut u.x (l.x.rim _) cut.x,
   realization _ g l u cut u.y (l.y.rim _) cut.y,
   realization _ g l u cut u.z (l.z.rim _) cut.z,
   realization _ g l u cut u.w (l.w.rim _) cut.w⟩

theorem standard_input {l : Corners a} (i : AtCorners G (start C) l Physical)
    (p : AtCorners G (start C) l External) : KR G C l :=
  ⟨use_raw i.x p.x,use_raw i.y p.y,use_raw i.z p.z,use_raw i.w p.w⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic

/-! Isotopy at the endpoints of arbitrary registered histories and
both marked-square applications with the geometric closed-sum input. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Film Film.Boundary
open PL (xy atLevel)

variable {b : Bool} (m : (w,b) ∈ Disk.marked) (g : Realized G) (l : Corners a)
  (u : ExactCuts G) (p : Physical (family G C V m))
  {X Y : (family G C V m).Generator} (h : Endpoint X.val Y.val)

include g l u p in
theorem endpoint_pairing (d : h.dotted) (Z : (family G C V m).Generator) :
    Sheet.KR.rational ((family G C V m).sheet X Z) =
      Sheet.KR.rational ((family G C V m).sheet Y Z) :=
  same_fraction m g l u h d (h.transports (p.1 X).1 (p.1 Y).1) Z

include g l u p in
theorem endpoint_state (i : InputAt (family G C V m)) (P : Points.Expansion (family G C V m))
    (d : h.dotted) (J : Identification (StateDegree.ofLaw P.law)) :
    J.quotient.classOf (J.quotient.gen (Quot.mk J.step X)) =
      J.quotient.classOf (J.quotient.gen (Quot.mk J.step Y)) :=
  local_state m g l u h i P d (p.1 X).1 (p.1 Y).1 J

theorem marked_pairs :
    (∃ (t : Frame) (p : cFrame = some t),
      Drawings (c_geometry p) 1 pentagon ∧ Realized (c_geometry p) ∧ Four (c_geometry p) ∧
      Views (c_geometry p) ∧ ExactCuts (c_geometry p) ∧
      ∀ C : Selection, ∃ i : AtCorners (c_geometry p) (start C.extend) (c_corners p) Physical,
        ∀ h : AtCorners (c_geometry p) (start C.extend) (c_corners p) External,
          First p (standard_input i h)) ∧
    (∃ (t u v : Frame) (p : wFrames = some (t,u,v)),
      Notebook.Matches t.input ∧ Drawings (w_geometry p) 1 Notebook.exterior ∧
      Realized (w_geometry p) ∧ Four (w_geometry p) ∧ Views (w_geometry p) ∧ ExactCuts (w_geometry p) ∧
      ∀ C : Selection, ∃ i : AtCorners (w_geometry p) (start C.extend) (w_corners p) Physical,
        ∀ h : AtCorners (w_geometry p) (start C.extend) (w_corners p) External,
          Second p (standard_input i h)) := by
  obtain ⟨⟨_,p,d,g,b,e,y⟩,⟨_,_,_,q,n,j,m,k,t,z⟩⟩ := verified_marked
  have f := film_views _ g d
  have r := film_views _ m j
  exact ⟨⟨_,p,d,g,b,f,e.1,fun C => ⟨all_pairs g _ f e.1,fun _ => y C _⟩⟩,
    ⟨_,_,_,q,n,j,m,k,r,t.1,fun C => ⟨all_pairs m _ r t.1,fun _ => z C _⟩⟩⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
