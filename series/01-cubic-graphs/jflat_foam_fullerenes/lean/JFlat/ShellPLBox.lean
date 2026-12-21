/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPLSide
import JFlat.ShellRibbon

/-! Classical surface inputs. The disk statements concern PL subsets
of a surface. The regular neighborhood is a rectangle about an arc.
None of these statements mention webs, reductions or foam charts. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.BallMap (size)
open PL.Cone (ray)
open Exhaust Cells
open scoped Classical

namespace Atlas
variable {S T D V M E : Set Space} {x y : Space}


open PL (Plane)
open Ports (Line)

def box (a b : ℝ) : Set Plane := Icc 0 1 ×ˢ Icc a b
def border (a b : ℝ) : Set Plane :=
  {q ∈ box a b | q.1 = 0 ∨ q.1 = 1 ∨ q.2 = a ∨ q.2 = b}

structure Tile (D S : Set Space) : Prop where
  poly : PL.Polyhedral D
  sphere : OnSphere D
  rim : Wires S
  param : ∃ (a b : ℝ) (f : Plane → Space), a < b ∧ Continuous f ∧ InjOn f (box a b) ∧
    f '' box a b = D ∧ f '' border a b = S

theorem Tile.patches (p : Tile D S) : Patches S D := by
  obtain ⟨a,b,f,h,c,j,rfl,rfl⟩ := p.param
  let J := Ioo (0:ℝ) 1 ×ˢ Ioo a b
  refine ⟨⟨Unit,inferInstance,fun _ => f '' J,fun _ => ?_,?_,?_,?_⟩⟩
  · exact ⟨((nonempty_Ioo.mpr zero_lt_one).prod (nonempty_Ioo.mpr h)).image _,
      (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ c.continuousOn⟩
  · intro i j
    cases i; cases j; exact .refl
  · rw [iUnion_const]
    rintro _ ⟨q,⟨⟨r,s⟩,⟨t,u⟩⟩,rfl⟩
    have m : q ∈ box a b := ⟨⟨r.le,s.le⟩,t.le,u.le⟩
    refine ⟨mem_image_of_mem _ m,?_⟩
    rintro ⟨v,⟨w,e⟩,l⟩
    cases j w m l
    exact e.elim r.ne' fun k => k.elim s.ne fun g => g.elim t.ne' u.ne
  rw [iUnion_const]
  apply Subset.trans _ (image_closure_subset_closure_image c)
  unfold J
  rw [closure_prod_eq,closure_Ioo zero_ne_one,closure_Ioo h.ne]
  exact Subset.rfl

/-- Two standard facts about a triangulated disk and its links. -/
structure Disks : Prop where
  shell : ∀ D S, Tile D S → Shelling D
  link : ∀ D S, Tile D S → DiskLinks D S

/-- Oriented PL separation of one embedded polygonal circle in the
octahedral sphere. The disk at the intervening direction is F. -/
def Separation (o : Directed.Order) :=
  ∀ S M q, Directed.Circuit S M q → ∃ D F, Tile D S ∧ Tile F S ∧
    D ∪ F = {x | size x = 1} ∧ D ∩ F = S ∧ Follows o q F

theorem cuts {o : Directed.Order} (d : Disks) (s : Separation o) : OrientedCut o := by
  intro S M q k
  obtain ⟨D,F,a,b,u,i,f⟩ := s _ _ _ k
  exact ⟨D,F,⟨u,i,(PL.Cone.uniform b.poly 0).1.isClosed,
    d.shell _ _ a,a.patches,d.link _ _ a⟩,f⟩

def horizontal (f : Plane → Space) (t : ℝ) :=
  (fun u : ℝ => f (u,t)) '' Icc (0:ℝ) 1
def vertical (f : Plane → Space) (u a b : ℝ) :=
  (fun t : ℝ => f (u,t)) '' Icc a b

/-- The coordinate rectangle for a small neighborhood in a PL
surface. The last three fields are the elementary consequences of
piecewise linearity on segments and subrectangles that we use. -/
structure Rectangle (f : Plane → Space) : Prop where
  cont : Continuous f
  inj : InjOn f (box (-1) 1)
  sphere : OnSphere (f '' box (-1) 1)
  poly : ∀ a b, -1 ≤ a → a < b → b ≤ 1 → PL.Polyhedral (f '' box a b)
  along : ∀ t ∈ Icc (-1:ℝ) 1, Line (f (0,t)) (f (1,t)) (horizontal f t)
  across : ∀ u ∈ Icc (0:ℝ) 1, ∀ a b, -1 ≤ a → a < b → b ≤ 1 →
    Line (f (u,a)) (f (u,b)) (vertical f u a b)

variable {a b : ℝ} {f : Plane → Space}

theorem box_mono (l : -1 ≤ a) (r : b ≤ 1) : box a b ⊆ box (-1) 1 :=
  prod_mono Subset.rfl (Icc_subset_Icc l r)

theorem edges_of_box (f : Plane → Space) (e : a ≤ b) :
    f '' border a b = (vertical f 0 a b ∪ vertical f 1 a b) ∪
      (horizontal f a ∪ horizontal f b) := by
  ext p
  constructor
  · rintro ⟨⟨u,t⟩,⟨⟨j,k⟩,l⟩,rfl⟩
    change u = 0 ∨ u = 1 ∨ t = a ∨ t = b at l
    rcases l with rfl|rfl|rfl|rfl
    · exact .inl (.inl ⟨_,k,rfl⟩)
    · exact .inl (.inr ⟨_,k,rfl⟩)
    · exact .inr (.inl ⟨_,j,rfl⟩)
    exact .inr (.inr ⟨_,j,rfl⟩)
  rintro ((⟨t,j,rfl⟩|⟨t,j,rfl⟩)|(⟨u,j,rfl⟩|⟨u,j,rfl⟩))
  · exact ⟨(0,t),⟨⟨⟨le_rfl,zero_le_one⟩,j⟩,.inl rfl⟩,rfl⟩
  · exact ⟨(1,t),⟨⟨⟨zero_le_one,le_rfl⟩,j⟩,.inr (.inl rfl)⟩,rfl⟩
  · exact ⟨(u,a),⟨⟨j,le_rfl,e⟩,.inr (.inr (.inl rfl))⟩,rfl⟩
  exact ⟨(u,b),⟨⟨j,e,le_rfl⟩,.inr (.inr (.inr rfl))⟩,rfl⟩

theorem Rectangle.tile (p : Rectangle f) (l : -1 ≤ a) (e : a < b) (r : b ≤ 1) :
    Tile (f '' box a b) (f '' border a b) := by
  refine ⟨p.poly _ _ l e r,p.sphere.mono (image_mono (box_mono l r)),?_,
    a,b,f,e,p.cont,p.inj.mono (box_mono l r),rfl,rfl⟩
  rw [edges_of_box _ e.le]
  exact .join (.join (p.across _ (left_mem_Icc.mpr zero_le_one) _ _ l e r).parts.2.1
    (p.across _ (right_mem_Icc.mpr zero_le_one) _ _ l e r).parts.2.1)
    (.join (p.along _ ⟨l,e.le.trans r⟩).parts.2.1 (p.along _ ⟨l.trans e.le,r⟩).parts.2.1)

/-- Two marked half-edges at the end of a distinguished arc. -/
structure Trivalent (o : Directed.Order) (T E A B : Set Space) (x : Space) : Prop where
  wire : Wires A ∧ Wires B
  part : A ⊆ T ∧ B ⊆ T
  rays : Directions.Single E x ∧ Directions.Single A x ∧ Directions.Single B x
  distinct : coneAt E x ≠ coneAt A x ∧ coneAt E x ≠ coneAt B x ∧ coneAt A x ≠ coneAt B x
  fills : coneAt T x = coneAt E x ∪ coneAt A x ∪ coneAt B x
  order : o.positive x (coneAt E x,coneAt A x,coneAt B x)

/-- A rectangle relative to the original graph T and a finite set
of marked points V. On its two short sides it follows the prescribed
germs. In the open strip only the central arc belongs to T. -/
structure Adapted (f : Plane → Space) (T V E A B C D : Set Space) (x y : Space)
    : Prop extends Rectangle f where
  first : f (0,0) = x
  last : f (1,0) = y
  center : horizontal f 0 = E
  tl : vertical f 0 0 1 ⊆ A
  bl : vertical f 0 (-1) 0 ⊆ B
  br : vertical f 1 (-1) 0 ⊆ C
  tr : vertical f 1 0 1 ⊆ D
  graph : ∀ q ∈ box (-1) 1, f q ∈ T → q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0
  marks : ∀ q ∈ box (-1) 1, f q ∈ V → f q = x ∨ f q = y

/-- Relative regular neighborhoods of polygonal arcs in a surface,
in coordinates adapted to two trivalent ends. -/
def Collars (o : Directed.Order) :=
  ∀ (T V E A B C D : Set Space) (x y : Space), Wires T → OnSphere T → V.Finite →
    Line x y E → E ⊆ T → E ∩ V ⊆ {x,y} →
    (∀ z ∈ E, z ≠ x → z ≠ y → coneAt T z = coneAt E z) →
    Trivalent o T E A B x → Trivalent o T E C D y →
    ∃ f, Adapted f T V E A B C D x y

/-- Cyclic invariance of orientations of triples of rays. -/
def Cyclic (o : Directed.Order) :=
  ∀ x I A O, o.positive x (I,A,O) → o.positive x (A,O,I)

end Atlas
end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
