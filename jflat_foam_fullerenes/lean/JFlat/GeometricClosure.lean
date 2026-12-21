/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.TesterCells
import JFlat.ClosedSheet
import JFlat.SewnRealization

/-! Start with any class of collared cellular testers, add the projected
disks, allow three dots on a regular rail and sew in either direction.
Every sewing step carries the embedding, link and Euler certificates
of its actual triangle complex. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open MarkedInput Sewn Set Rays Radial
variable {w : Web} {V : View w} {b : Bool} {e : Expression} {a : Input}

structure Selection where
  accepts : ∀ {w : Web} {V : View w}, Tester V → Prop

def initial (Q : Selection) : Testers := fun B =>
  ∃ D : Tester _, Q.accepts D ∧ D.body = B.val

theorem realize_tester {Q : Selection} (G : Geometry a) (D : Tester V)
    (m : Q.accepts D) (rim : AtRim V) : Registered (G.sources (initial Q)) D.body :=
  .initial (D.place rim) ⟨D,m,rfl⟩

structure DiskChart (P : Supported w b e) (V : View w) (u : Supported.Index e) : Prop where
  core : ∀ z ∈ (P.exhibit V u).support, PL.up z ≤ (P.exhibit V u).height →
    let H := (P.alignment u).common
    ∃ x : H.spatial.surface.Dom, (H.slab V).pt x = z ∧
      (z ∈ (P.exhibit V u).regular ↔ H.spatial.surface.pt x ∈ regular (coords (P.atlas u)) (P.atlas u).grid) ∧
      (VertexLink.Face (coords (P.atlas u)) (P.atlas u).grid x.val ∨
       VertexLink.Side (coords (P.atlas u)) (P.atlas u).grid (Fixed.top (P.atlas u)) x.val ∨
       VertexLink.Center (coords (P.atlas u)) (P.atlas u).grid (Fixed.top (P.atlas u)) x.val) ∧
      ∃ U : Set XYZ, IsOpen U ∧ z ∈ U ∧
        ∀ y : H.spatial.surface.Dom, (H.slab V).pt y ∈ U →
          ∀ i : Page (P.atlas u).grid, y.val ∈ Radial.Closed (coords (P.atlas u)) (face i) →
            x.val ∈ Radial.Closed (coords (P.atlas u)) (face i)
  collar : ∀ z : ℝ, ∀ u' : PL.Plane,
    (P.exhibit V u).height ≤ z → z ≤ (P.exhibit V u).height + 1 →
      (PL.atLevel u' z ∈ (P.exhibit V u).regular ↔ ∃ i ∈ edges w, rim V i u')

theorem disk_chart (P : Supported w b e) (V : View w) (u : Supported.Index e) :
    DiskChart P V u :=
  ⟨P.projected_links V u,fun _ => P.collar_links V u⟩

inductive Built (Q : Selection) : {w : Web} → {V : View w} → Body V → Prop
  | input {w : Web} {V : View w} (D : Tester V) (q : Q.accepts D) : Built Q D.body
  | disk {w : Web} {V : View w} {b : Bool} {e : Expression}
      (P : Supported w b e) (u : Supported.Index e) (h : DiskChart P V u) :
      Built Q (P.exhibit V u)
  | mark {w : Web} {V : View w} {D : Body V} (m : Built Q D) (R : Body.Track D) :
      Built Q R.add
  | sew {a : Input} {j : ℕ} {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!}
      (P : Strip a j X Y) (B : Film.Triangulated P) (H : Model a)
      (R : Ready a j) (o : Bool) (l : AtRim (diagram (a:=a) (j:=j) X Y o))
      (r : AtRim (diagram (a:=a) (j:=j) X Y (!o)))
      {D : Body (diagram (a:=a) (j:=j) X Y o)} (m : Built Q D) (h : D.Traced) :
      Built Q (P.attach o D h)

variable {Q : Selection} {G : Geometry a} {D : Body V}

theorem allowed {p : Input} {j : ℕ} {X : View p.web[j]!} {Y : View p.web[(j+1)%4]!}
    (P : Strip p j X Y) (g : Realized G) (c : Corners a) (use : Uses G P) :
    Film.Triangulated P ∧ Model p ∧ ∀ o, AtRim (diagram (a:=p) (j:=j) X Y o) := by
  cases use with
  | ih => exact ⟨g.ih,g.model,by rintro (_|_); exact c.x.rim _; exact c.y.rim _⟩
  | unzip => exact ⟨g.unzip,g.model,by rintro (_|_); exact c.y.rim _; exact c.z.rim _⟩
  | saddle => exact ⟨g.saddle,g.model,by rintro (_|_); exact c.z.rim _; exact c.w.rim _⟩
  | zip => exact ⟨g.zip,g.model,by rintro (_|_); exact c.w.rim _; exact c.x.rim _⟩

theorem geometric (g : Realized G) (c : Corners a)
    (m : Registered (G.sources (initial Q)) D) : Built Q D := by
  induction m with
  | initial B q =>
    obtain ⟨A,h,e⟩ := q
    exact e ▸ Built.input A h
  | disk P u => exact .disk P u (disk_chart _ _ _)
  | mark _ R ih => exact .mark ih R
  | join P use r o _ h out ih =>
    obtain ⟨k,l,t⟩ := allowed P g c use
    exact .sew P k l r o (t o) out ih h

/-- The class of closed carriers to which the KR result is applied. -/
inductive Assembled (Q : Selection) : Sheet → Prop
  | close {w : Web} {V : View w} {D E : Body V} (a : D.Traced) (b : E.Traced)
      (ok : Exhaust.Exact w (enumerate w).toList)
      (left : Built Q D) (right : Built Q E) :
      Assembled Q (Stack.close D E a b ok)

def Evaluation (Q : Selection) := ∀ S : Sheet, Assembled Q S → S.Admissible ∧ S.Polynomiality

theorem apply_closed (g : Realized G) (c : Corners a) (kr : Evaluation Q)
    (V : View w) (m : (w,b) ∈ Disk.marked) :
    ((G.sources (initial Q)).family V m).ClosedInput := by
  rw [Family.external_iff]
  intro x y
  exact kr _ (.close _ _ _ (geometric g c x.property) (geometric g c y.property))

theorem four_closed (g : Realized G) (c : Corners a) (kr : Evaluation Q) :
    MarkedInput.Closed G (initial Q) c :=
  ⟨apply_closed g c kr _ _,apply_closed g c kr _ _,apply_closed g c kr _ _,apply_closed g c kr _ _⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary
