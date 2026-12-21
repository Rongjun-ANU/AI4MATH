/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellTerminal

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

theorem at_origin (m : x ∈ S) : (0:Space) ∈ coneAt S x := by
  exact test.mpr ⟨1,zero_lt_one,by intros; simpa using m⟩

theorem no_cone (x : Space) : coneAt ∅ x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y m
  obtain ⟨b,h,u⟩ := test.mp m
  exact u b ⟨h,le_rfl⟩

def rename : Space ≃ₜ Space where
  toFun v := (v.1,v.2.2,v.2.1)
  invFun v := (v.1,v.2.2,v.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem rename_pair : rename '' legs [0,2] = legs [0,1] := by
  ext v
  constructor
  · rintro ⟨x,⟨i,m,t,b,rfl⟩,rfl⟩
    simp at m
    rcases m with rfl|rfl
    · exact ⟨0,by decide,t,b,rfl⟩
    · exact ⟨1,by decide,t,b,rfl⟩
  · rintro ⟨i,m,t,b,rfl⟩
    simp at m
    rcases m with rfl|rfl
    · exact ⟨_,⟨0,by decide,t,b,rfl⟩,rfl⟩
    · exact ⟨_,⟨2,by decide,t,b,rfl⟩,rfl⟩

def line (s : Site) (low : Bool) := if low then s.star.lower else s.star.upper
def strandSite (l : List ℕ) := if l.length = 3 then Site.vertex else Site.edge

theorem reindex (s : Site) (low : Bool) (e : line s low ≠ []) :
    ∃ f : Space ≃ₜ Space, (∀ v : Space, ∀ t : ℝ, 0 ≤ t → f (t • v) = t • f v) ∧
      f '' legs (line s low) = legs (strandSite (line s low)).star.lower := by
  have h : line s low = [0,1] ∨ line s low = [0,2] ∨ line s low = [0,1,2] := by
    cases low <;> cases s <;> simp [line,Site.star] at *
  rcases h with h|h|h
  · rw [h]; exact ⟨Homeomorph.refl _,fun _ _ _ => rfl,image_id _⟩
  · rw [h]; exact ⟨rename,fun _ _ _ => rfl,rename_pair⟩
  · rw [h]; exact ⟨Homeomorph.refl _,fun _ _ _ => rfl,image_id _⟩

theorem Rows.wall {s : Site} (d : Rows x J₀ s) (low : Bool)
    (q : S = if low then J₀.inner else J₀.outer) (m : x ∈ S)
    (b : (line s low).length = 3 ↔ x ∈ V) :
    RowsAt ⟨S,S,∅⟩ V x := by
  have part : coneAt S x ⊆ localRows x J₀ := by
    cases low <;> simp [localRows,q]
    grind
  have e : d.f '' coneAt S x = legs (line s low) := by
    cases low
    · simpa [q,line] using d.high
    · simpa [q,line] using d.low
  have ne : line s low ≠ [] := by
    intro i
    have k := e.subset (mem_image_of_mem _ (at_origin m))
    simp [i,legs] at k
  obtain ⟨f,t,h⟩ := reindex _ _ ne
  have a : (f ∘ d.f) '' coneAt S x = legs (strandSite (line s low)).star.lower := by
    rw [Set.image_comp,e,h]
  refine ⟨strandSite (line s low),⟨⟨f ∘ d.f,d.back ∘ f.symm,
    f.continuous.comp d.cont,d.inv.comp f.symm.continuous,?_,?_,a,?_,?_⟩⟩,?_⟩
  · intro u t' k
    simp only [Function.comp_apply,d.radial u t' k,t _ t' k]
  · intro u j
    simp only [localRows,no_cone,union_empty,union_self] at j
    simpa using d.left u (part j)
  · unfold strandSite
    split_ifs <;> simp [no_cone,Site.star,angles]
  · unfold strandSite at *
    split_ifs at a ⊢ <;> exact a
  · unfold strandSite
    split_ifs with y
    · simp [Site.kind,b.mp y]
    · simp [Site.kind,mt b.mpr y]

end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

/-- One common angular coordinate system at the level. The vertex set
is read from the upper valence. A final trace has no trivalent vertices
on its lower side. -/
def SectorData (Q : Board) (V M : Set Space) (last : Bool) :=
  let j := Q.read all
  ∀ x ∈ j.inner ∪ j.panel ∪ j.outer,
    ∃ s : Site, Nonempty (Rows x j s) ∧ (s.kind = .regular ↔ x ∉ M) ∧
      (s.star.upper.length = 3 ↔ x ∈ V) ∧ (last → s.star.lower.length ≠ 3)

theorem SectorData.panel {last : Bool} (d : SectorData Q V M last) :
    PanelRows Q V M := by
  constructor
  · intro x h
    obtain ⟨s,⟨f⟩,_,k,_⟩ := d _ (.inr h)
    exact f.wall false rfl h k
  · intro x m
    obtain ⟨s,f,t,_⟩ := d _ m
    exact ⟨s,f,t⟩

theorem SectorData.cap (d : SectorData Q V M true) (z : Patch)
    (c : Nonempty (PL.Rim ≃ₜ showAt all Q.inner)) : RingRows z Q := by
  constructor
  · rw [← relabel _ _ (plain z)]
    exact c
  · rw [← relabel _ _ (plain z)]
    intro x h
    obtain ⟨s,⟨f⟩,_,_,k⟩ := d _ (.inl (.inl h))
    exact f.wall true rfl h ⟨fun m => (k rfl m).elim,fun m => m.elim⟩

/-- A face is selected by an incoming dart and the turn permutation.
The supporting disk is the closure of its complement component. -/
def chosen (w : Web) (R : Sketch) (V : Set Space) (z : Patch) (x : Space) :=
  ∃ u : Vertex, (corners z)[0]? = some u ∧ Rotation.Side w R V u x ∧
    FlatPanel (closure (openFace R x))

theorem atlas_select (b : Rotation.Atlas w R V) (s : Step w z v l) (h : z.r.length ≠ 1) :
    ∃ x, chosen w R V z x ∧ EmptySector R V z x := by
  have i := Rotation.face_circuit s h
  obtain ⟨u,m⟩ := i.first
  have p := i.orbit u m
  obtain ⟨x,f,d⟩ := b.sides u (Rotation.occurs s ((p u).mp .refl))
  have e := (Rotation.corners_list s h).1
  refine ⟨x,⟨u,m,f,d _ i m⟩,d _ i m,?_,?_⟩
  · intro k j
    rw [← e] at j
    obtain ⟨v,y,rfl⟩ := List.mem_map.mp j
    exact f.near v ((p v).mpr y)
  · intro y t a k
    obtain ⟨v,g,j⟩ := f.boundary _ t _ k
    rcases j with ⟨o,rfl⟩|j
    · rw [← e]
      exact .inl ⟨o,List.mem_map.mpr ⟨_,(p _).mp g,rfl⟩⟩
    · exact .inr ⟨_,(p _).mp g,j⟩

end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

open Rotation
variable {fs : List Web} {t₀ : Vertex} {q : Web}

/-- The graph is given by cyclic triples of edge labels. Counting
orbits counts faces, including both sides of a parallel pair. -/
structure SphereTable (w : Web) (fs : List Web) : Prop where
  present : w ≠ []
  loopless : Unlooped w
  paired : Terminal.Paired w
  connected : ∀ u ∈ w.flatMap flags, ∀ v ∈ w.flatMap flags,
    Relation.ReflTransGen (fun a b => turn a = b ∨ Rotation.next w a = some b) u v
  cover : fs.flatten.Perm (w.flatMap flags)
  boundary : ∀ q ∈ fs, q ≠ [] ∧ q.Nodup ∧ ∀ u ∈ q, ∀ v, Travels w u v ↔ v ∈ q
  euler : w.length + fs.length = (edges w).length + 2

def PlanarWeb (w : Web) := ∃ fs, SphereTable w fs

theorem PlanarWeb.paired (j : PlanarWeb w) : Terminal.Paired w := j.choose_spec.paired
theorem PlanarWeb.loopless (j : PlanarWeb w) : Unlooped w := j.choose_spec.loopless

def SimpleOrbit (q : Web) := (q.map (fun u => u.2.2)).Nodup ∧
  ∀ u ∈ q, ∀ v ∈ q, v ∈ flags u → u = v

theorem SphereTable.identify (j : SphereTable w fs) (f : q ∈ fs) (m : t₀ ∈ q)
    {k : Web} (b : Circuit w k) (a : k[0]? = some t₀) : q.Perm k ∧ SimpleOrbit q := by
  have t := (j.boundary _ f).2
  have h := (List.perm_ext_iff_of_nodup t.1 (List.Nodup.of_map _ b.2.1)).mpr
    (fun v => (t.2 _ m v).symm.trans (b.orbit _ a v))
  exact ⟨h,(h.map (fun u => u.2.2)).nodup_iff.mpr b.2.1, fun u i v r =>
    b.2.2.1 u (h.mem_iff.mp i) v (h.mem_iff.mp r)⟩

theorem SphereTable.selected (j : SphereTable w fs) (s : Step w z v l) (k : z.r.length ≠ 1) :
    ∃ q ∈ fs, q.Perm (corners z) ∧ SimpleOrbit q := by
  have t := face_circuit s k
  obtain ⟨u,m⟩ := t.first
  obtain ⟨q,e,h⟩ := List.mem_flatten.mp (j.cover.mem_iff.mpr
    (occurs s ((t.orbit u m u).mp .refl)))
  exact ⟨q,e,j.identify e h t m⟩

/-- One complement region per orbit, before choosing any move. -/
def FaceAtlas (w : Web) (R : Sketch) (V : Set Space) :=
  Drawing w R V ∧ Terminal.Embedded w R V ∧
  ∃ fs, SphereTable w fs ∧ ∀ q ∈ fs, ∃ x,
    (∀ u ∈ q, Side w R V u x) ∧ (SimpleOrbit q → FlatPanel (closure (openFace R x)))

theorem FaceAtlas.atlas (d : FaceAtlas w R V) : Rotation.Atlas w R V := by
  obtain ⟨a,_,fs,j,h⟩ := d
  refine ⟨a,j.loopless,?_⟩
  intro u m
  obtain ⟨q,e,k⟩ := List.mem_flatten.mp (j.cover.mem_iff.mpr m)
  obtain ⟨x,y,t⟩ := h _ e
  exact ⟨x,y u k,fun _ b o => t (j.identify e k b o).2⟩

end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}
/-- Complete paths on connected loopless spherical rotation systems. -/
inductive History : Web → Bool → Path → Prop
  | fill {w : Web} {z : Patch} {b : Bool} (admissible : PlanarWeb w)
      (zip : (z.r.length == 1) = b) (nz : z.cap ≠ 0)
      (last : Step w z [] [z.cap]) : History w b [z]
  | add {w v : Web} {z : Patch} {b : Bool} {p : Path} (admissible : PlanarWeb w)
      (zip : (z.r.length == 1) = b) (nc : z.cap = 0)
      (step : Step w z v []) (tail : History v false p) : History w b (z::p)

variable {Good : Web → Sketch → Set Space → Prop}

theorem History.start (j : History w b₀ p) : PlanarWeb w := by cases j <;> assumption

theorem History.complete (j : History w b₀ p) : Complete w b₀ p := by
  induction j with
  | fill _ g u s => exact .fill g u s
  | add _ g u s _ ih => exact .add g u s ih

/-- The remaining one-move geometric construction. For a polygon the
algorithm already chooses the face. For the initial smoothing one
must still draw the two wings. The terminal circle is derived from the
individual arcs, their contacts and the combinatorial splice. -/
structure PlaneLaws (Good : Web → Sketch → Set Space → Prop) : Prop where
  embedding : ∀ {w R V}, Good w R V → FaceAtlas w R V
  draw : ∀ w, PlanarWeb w → ∃ R V, Good w R V
  polygon : ∀ {w R V z v l}, PlanarWeb w → Good w R V → Step w z v l →
    z.r.length ≠ 1 → (l = [] → PlanarWeb v) →
    ((l = [] ∧ z.cap = 0) ∨ (v = [] ∧ l = [z.cap] ∧ z.cap ≠ 0)) →
    ∀ x, chosen w R V z x →
    let Q := removeRim R z (closure (openFace R x))
    SectorData Q V (ridges R V z) (!l.isEmpty) ∧
      (l = [] → ∃ W, Good v (push z Q.inner) W)
  zip : ∀ {w z v l}, PlanarWeb w → Step w z v l → z.r.length = 1 → (l = [] → PlanarWeb v) →
    ((l = [] ∧ z.cap = 0) ∨ (v = [] ∧ l = [z.cap] ∧ z.cap ≠ 0)) →
    ∃ R V Q, Drawing w R V ∧ Terminal.Smoothing w R V z Q ∧
      SectorData Q V (ridges R V z) (!l.isEmpty) ∧
      (l = [] → ∃ W, Good v (push z Q.inner) W)

theorem PlaneLaws.polygons (d : PlaneLaws Good) (i : History w b₀ p)
    (nz : b₀ = false) (a : Good w R V) : Framed w b₀ p R V := by
  induction i generalizing R V with
  | @fill w z b j g u s =>
    have h : z.r.length ≠ 1 := by simpa using g.trans nz
    obtain ⟨x,q,f⟩ := atlas_select (d.embedding a).atlas s h
    obtain ⟨k,_⟩ := d.polygon j a s h (by simp) (.inr ⟨rfl,rfl,u⟩) x q
    exact .fill g u s j.loopless (d.embedding a).1 (.polygon h f) k.panel
      (k.cap z (Terminal.polygon_loop s h j.paired (d.embedding a).1 (d.embedding a).2.1 _))
  | @add w v z b p j g u s l ih =>
    have h : z.r.length ≠ 1 := by simpa using g.trans nz
    obtain ⟨x,q,f⟩ := atlas_select (d.embedding a).atlas s h
    obtain ⟨k,m⟩ := d.polygon j a s h (fun _ => l.start) (.inl ⟨rfl,u⟩) x q
    obtain ⟨W,t⟩ := m rfl
    exact .add g u s j.loopless (d.embedding a).1 (.polygon h f) k.panel (ih rfl t)

theorem PlaneLaws.coordinates (d : PlaneLaws Good) (i : History w b₀ p) :
    ∃ R V, Framed w b₀ p R V := by
  cases b₀ with
  | false =>
    obtain ⟨R,V,a⟩ := d.draw _ i.start
    exact ⟨R,V,d.polygons i rfl a⟩
  | true =>
    cases i with
    | @fill w z _ j g u s =>
      obtain ⟨R,V,Q,a,b,k,_⟩ :=
        d.zip j s (by simpa using g) (by simp) (.inr ⟨rfl,rfl,u⟩)
      exact ⟨R,V,.fill g u s j.loopless a b.window k.panel
        (k.cap z (b.loop s u j.paired j.loopless a))⟩
    | @add w v z _ p j g u s l =>
      obtain ⟨R,V,Q,a,b,k,m⟩ :=
        d.zip j s (by simpa using g) (fun _ => l.start) (.inl ⟨rfl,u⟩)
      obtain ⟨W,t⟩ := m rfl
      exact ⟨R,V,.add g u s j.loopless a b.window k.panel (d.polygons l rfl t)⟩

/-- One realization, with its dots and its closed extension, from
one-step geometric data along admissible paths. -/
theorem PlaneLaws.realization (d : PlaneLaws Good) (i : History w b₀ p) :
    ∃ (R : Sketch) (V : Set Space) (L : Camera 1) (A : Tape) (Z : Set Space), Framed w b₀ p R V ∧ Clear L R ∧
      PL.Polygonal (L.diagram (showAt all R)) ∧
      StackProof w b₀ p R A V Z ∧ Charted A V Z ∧ RealizedOn w b₀ p R V L A Z ∧
      Joined (half L p A) (half L p A) (L.diagram (showAt all R)) ∧
      Classified (Shell.Boundary.joint (half L p A) (half L p A))
        (Shell.Boundary.joint (threads L p Z) (threads L p Z)) := by
  obtain ⟨R,V,r⟩ := d.coordinates i
  obtain ⟨L,h,f,j⟩ := framed_result r.path.start.2.curves
  obtain ⟨A,Z,D,t,g,_,k,_⟩ := j _ _ _ _ r
  exact ⟨R,V,L,A,Z,r,h,f,D,t,g,k.1,k.2⟩

end Joint
end
end JFlat.Disk.Unbounded.Shell
