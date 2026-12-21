/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.HistoryState

/-! At a radial seam the three incident page colors are distinct
exactly when all three colors are approached. The criterion extends
to the vertices by closedness of the union of the incident pages. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Rays Radial
namespace DiskColors
variable {p : Path} {A : Atlas w p} {c : Paint} {k : ℕ}

theorem three {U : Set ℕ} (g : ℕ → ℕ) (l : List ℕ) (len : l.length = 3)
    (nd : l.Nodup) (m : ∀ i, i ∈ l ↔ i ∈ U) :
    (InjOn g U ∧ ∀ i ∈ U, g i < 3) ↔ ∀ k < 3, ∃ i ∈ U, g i = k := by
  obtain ⟨i,j,u,rfl⟩ := List.length_eq_three.mp len
  simp at nd
  have r (v : ℕ) : v ∈ U ↔ v = i ∨ v = j ∨ v = u := by simp [← m]
  have z (k) : (∃ v ∈ U, g v = k) ↔ g i = k ∨ g j = k ∨ g u = k := by
    simp [r,or_and_right,exists_or]
  simp only [z]
  have a := (r i).mpr (.inl rfl)
  have b := (r j).mpr (.inr (.inl rfl))
  have c := (r u).mpr (.inr (.inr rfl))
  constructor
  · rintro ⟨f,t⟩ k hk
    have ij : g i ≠ g j := fun e => nd.1.1 (f a b e)
    have iu : g i ≠ g u := fun e => nd.1.2 (f a c e)
    have ju : g j ≠ g u := fun e => nd.2 (f b c e)
    have x := t i a
    have y := t j b
    have z := t u c
    omega
  · intro t
    have v := t 0 (by decide)
    have w := t 1 (by decide)
    have y := t 2 (by decide)
    constructor
    · intro x hx z hz e
      rcases (r _).mp hx with rfl|rfl|rfl <;> rcases (r _).mp hz with rfl|rfl|rfl <;> omega
    · intro x hx
      rcases (r _).mp hx with rfl|rfl|rfl <;> omega

variable (h : Aligned A) (V : View w) (f : h.FlatParts V → ℕ) (k : ℕ)

def ink := h.pageTint false (f ∘ h.common.halfParts V)
def patches := ⋃ i : {i : Page A.grid // ink h V f i.val = k},
  polygon (coords A) i.val

theorem mem_patches (x : XYZ) : x ∈ patches h V f k ↔
    ∃ i ∈ touches (coords A) A.grid x, ink h V f i = k := by
  constructor
  · intro m
    obtain ⟨⟨i,t⟩,b⟩ := mem_iUnion.mp m
    exact ⟨i.val,⟨i,rfl,b⟩,t⟩
  · rintro ⟨_,⟨i,rfl,b⟩,p⟩
    exact mem_iUnion.mpr ⟨⟨i,p⟩,b⟩

theorem closed : IsClosed (patches h V f k) :=
  isClosed_iUnion_of_finite fun i => closed_piece _ i.val

theorem seams :
    lawful (coords A) A.grid (ink h V f) ↔
      ∀ k < 3, singular (coords A) A.grid ⊆ patches h V f k := by
  constructor
  · intro t k a
    rw [← h.common.spatial.recover_seams]
    refine closure_minimal ?_ (closed h V f k)
    intro x u
    obtain ⟨l,le,n,m⟩ := u.2
    exact (mem_patches h V f k x).mpr ((three _ l le n m).mp (t x u) k a)
  · intro t x u
    obtain ⟨l,le,n,m⟩ := u.2
    apply (three _ l le n m).mpr
    intro k a
    exact (mem_patches h V f k x).mp (t k a (h.common.spatial.junction_stratum u))

theorem read (i : Page A.grid) (x : h.common.spatial.surface.Dom)
    (m : Part (coords A) i (h.common.spatial.surface.pt x)) (y : ↥(h.common.planarHalf V))
    (v : Crush.squash (h.common.baseHeight V) y.val = (h.common.belowPlane V).pt x) :
    ink h V f i.val = f (atom y.property) := by
  rw [ink,h.page_color false i x m,Function.comp_apply]
  exact congrArg f ((h.common.half_point V x (h.pressed_part false i x m)).2 y v)

theorem near_base (x : h.common.spatial.surface.Dom) :
    (h.common.slab V).pt x ∈ nearColor f k ↔ h.common.spatial.surface.pt x ∈ patches h V f k := by
  let H := h.common
  constructor
  · let U := H.spatial.surface.pt ⁻¹' patches h V f k
    have cl : IsClosed ((H.belowPlane V).pt '' U) :=
      (H.belowPlane V).embedded.isClosedMap _ ((closed h V f k).preimage H.spatial.surface.cont)
    intro m
    have sub : MapsTo (Crush.squash (H.baseHeight V))
        {y | ∃ a : y ∈ H.planarHalf V, f (atom a) = k} ((H.belowPlane V).pt '' U) := by
      rintro y ⟨a,r⟩
      obtain ⟨z,p,q⟩ := (show Crush.squash (H.baseHeight V) y ∈ H.faceRegion V from a.2)
      obtain ⟨i,j⟩ := (show H.spatial.surface.pt z ∈ regular (coords A) A.grid from p)
      have t := (read h V f i z j ⟨y,a⟩ q.symm).trans r
      exact ⟨z,mem_iUnion.mpr ⟨⟨i,t⟩,contained j⟩,q⟩
    have e := sub.closure (Crush.continuous _) m
    rw [cl.closure_eq,H.contracted] at e
    exact (H.belowPlane V).inj.mem_set_image.mp e
  · intro m
    obtain ⟨⟨i,q⟩,y,t,e⟩ := mem_iUnion.mp m
    have a : y = x.val :=
      H.spatial.restricted (mem_iUnion.mpr ⟨i,t⟩) x.property e
    subst y
    have z := h.dense (i:=i) t
    have sub : MapsTo (H.slab V).pt
        {x : H.spatial.surface.Dom | Part (coords A) i (H.spatial.surface.pt x)}
        {y | ∃ a : y ∈ H.planarHalf V, f (atom a) = k} := by
      intro u r
      have l := (H.core_smooth V u).mpr ⟨i,r⟩
      exact ⟨l,(read h V f i u r ⟨_,l⟩ (H.contracted V u)).symm.trans q⟩
    exact sub.closure (H.slab V).cont z

end DiskColors

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic

/-! In the marked views the intrinsic condition recognizes exactly
the legal colorings of every supported disk. The interior uses actual
incidences in the radial grid, and the collar uses the Tait condition. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Rays Radial
namespace DiskColors
variable {p : Path} {A : Atlas w p} {c : Paint} {k : ℕ}

open Sewn.Film Sewn.Film.Boundary

theorem above {r : Spherical.Ring} {s : ℤ} (j : Boundary.Drawing V s r)
    (o : AtRim V) (t : Exhaust.Tait w (hue c)) (tr : D.Traced)
    (l : D.Collared) (F : D.Color c) {x : XYZ} (m : x ∈ D.support \ D.regular)
    (a : D.height < PL.up x) (p : k < 3) : x ∈ nearColor F.val k := by
  have h := (D.limits _ m.1).2
  have u := (D.product (PL.xy x) _ a.le h).mp m.1
  obtain ⟨_,⟨z,⟨e,y,v⟩,rfl⟩,g⟩ := u
  have r : ∃ i < w.length, PL.xy x = Boundary.site V i := by
    by_cases q : ∃ v ∈ knots w, z = point v
    · obtain ⟨b,d,rfl⟩ := q
      obtain ⟨i,w,t⟩ := vertex_site j d
      exact ⟨i,w,g.symm.trans t⟩
    exact False.elim (m.2 ((l (PL.xy x) _ a h).mpr ⟨e,y,z,v,q,g⟩))
  obtain ⟨i,b,d⟩ := r
  obtain ⟨e,y,g⟩ := star_color t b k p
  obtain ⟨he,_,v⟩ := j.star i b e y
  have q : PL.xy x ∈ stroke V e := by rw [d,v]; exact left_mem
  have z : MapsTo (fun u => PL.atLevel u (PL.up x)) {u | rim V e u}
      {x | ∃ h : x ∈ D.regular, F.val (atom h) = k} := by
    intro u r
    have y := (l u _ a h).mpr ⟨e,he,r⟩
    obtain ⟨m,t⟩ := D.vertical l y a
    exact ⟨y,(congrArg F.val t).trans ((tr.agrees F e he u r m).trans g)⟩
  exact z.closure (by unfold PL.atLevel; fun_prop) (edge_dense j o he q)

variable (h : Aligned A) (V : View w) (f : h.FlatParts V → ℕ) (k : ℕ)

theorem core_rule :
    lawful (coords A) A.grid (ink h V f) ↔
    ∀ y ∈ h.common.sheet V \ h.common.planarHalf V, PL.up y ≤ h.common.baseHeight V →
      ∀ k < 3, y ∈ nearColor f k := by
  rw [seams]
  let H := h.common
  have mem (x : H.spatial.surface.Dom) : H.spatial.surface.pt x ∈ carrier (coords A) A.grid :=
    (H.spatial.image.subset (mem_range_self _))
  constructor
  · rintro g y ⟨m,v⟩ l k u
    obtain ⟨x,rfl⟩ := (H.core V).symm.subset ⟨m,l⟩
    apply (near_base h V f k x).mpr
    apply g k u
    by_contra n
    exact v ((H.core_smooth V x).mpr (by rw [H.spatial.complement]; exact ⟨mem x,n⟩))
  · intro g k u q t
    have hit : q ∈ carrier (coords A) A.grid := by
      obtain ⟨i,e,m,_,x,v,rfl⟩ := t
      have b := H.spatial.grid.side _ i.property e m
      exact mem_iUnion.mpr ⟨i,x,Radial.mono (b.2.2.2 _ b.1).2.1 v,rfl⟩
    obtain ⟨x,rfl⟩ := H.spatial.image.symm.subset hit
    have m := (H.core V).subset (mem_range_self x)
    have n : (H.slab V).pt x ∉ H.planarHalf V := by
      intro h
      have z := (H.core_smooth V x).mp h
      rw [H.spatial.complement] at z
      exact z.2 t
    exact (near_base _ _ _ _ x).mp (g _ ⟨m.1,n⟩ m.2 k u)

theorem local_disk {r : Spherical.Ring} {s : ℤ} (j : Boundary.Drawing V s r)
    {b : Bool} {e : Expression} (P : Supported w b e) (u : Supported.Index e) :
    LocalRule (P.exhibit V u) := by
  let D := P.exhibit V u
  let h := P.alignment u
  have tr := P.traced V u
  have l : D.Collared := fun x z a b => (disk_chart P V u).collar z x a.le b
  intro c mc f
  have read_iff : readOn (coords (P.atlas u)) (P.atlas u).grid h.common.spatial.surface.pt
      (h.common.belowPlane V).pt (h.common.planarHalf V) (Crush.squash (h.common.baseHeight V)) f ↔
      lawful (coords (P.atlas u)) (P.atlas u).grid (ink h V f) := by
    erw [ink,← h.actual_legal]
    refine h.reads_iff false _ _ _ _ _ ?_
    intro i x v
    have q := h.common.half_point V x (h.pressed_part false i x v)
    exact ⟨q.1,fun y w => congrArg f (q.2 y w)⟩
  constructor
  · intro m
    let F : D.Color c := ⟨_,m⟩
    refine ⟨tr.three F,?_,fun e a z v y => tr.agrees F e a z v y⟩
    intro x a k b
    rcases le_or_gt (PL.up x) D.height with r|r
    · exact (core_rule h V f).mp (read_iff.mp m.1) x a r k b
    exact above j (rim_of_support V P) ((Exhaust.all_eight P.marked).sound c mc) tr l F a r b
  · rintro ⟨_,z,y⟩
    refine ⟨read_iff.mpr ((core_rule _ _ _).mpr (fun x m _ => z x m)),?_⟩
    intro e a v p n t
    exact y e a _ ⟨v,p,(h.edge_open (P.rim_ok u) a p).mp n,rfl⟩ t

end DiskColors

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
