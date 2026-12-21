/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellRays
import JFlat.ShellOrientation
import JFlat.ShellFoam
import JFlat.NerveEvaluation

/-! Combine the orientation, the initial edge neighborhood and the
coordinate on boundary-relative classes. The plane drawing is fixed
before the path, as are its cyclic order and its embedding. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z T U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]


open Exhaust Cells Splice Splice.Directed
variable {o : Order} {w : Web} {p : Path} {b : Bool} {R : Sketch} {V : Set Space}

/-- The topological nerve theorem and homeomorphism invariance of
ordinary Euler characteristic suffice. Both inputs are explicit.
Only finite covers by compact convex sets are used. -/
theorem from_nerve (χ : Set Space → ℤ) (n : Intrinsic.NerveLaw χ)
    (inv : ∀ S T : Set Space, Covered S → Covered T → (S ≃ₜ T) → χ S = χ T) :
    HomeoEuler := by
  have eq (U : Set Space) (a : Covered U) : Sweep.euler U = χ U := by
    obtain ⟨L,h,rfl⟩ := Sweep.Nerve.exists_cover a
    exact (Sweep.Nerve.formula h).trans (n _ h).symm
  intro S T s t j
  rw [eq S s,eq T t]
  exact inv S T s t j

def Initial (w : Web) (b : Bool) (p : Path) (R : Sketch) (V : Set Space) :=
  b = true → ∀ z t, p = z :: t → ∃ Q E, Ports.Neighborhood w R V z Q E

theorem make_frame (law : PolygonLaw o) (k : Compatible o w R V) (d : Net w R V)
    (g : Upright (showAt all R) V) (j : History w b p) (a : Initial w b p R V) :
    Framed w b p R V := by
  cases b with
  | false => exact Directed.polygon law k d g j
  | true =>
    cases p with
    | nil => cases j
    | cons z p =>
      obtain ⟨_,_,e⟩ := a rfl z p rfl
      exact Directed.smoothing law k d g j e

/-- One application of a polygonal disk theorem, at each simple
oriented circle. Only the cyclic order is tested at the original vertices.
The wall coordinates are constructed from the lifted arcs. An initial edge neighborhood is required only at a zip. -/
theorem path_formula (t : HomeoEuler) (law : PolygonLaw o)
    (d : Prescribed.PlaneDrawing P w W) (j : History w b p)
    {h : ℝ} (m : Prescribed.Positioned h P R) (u : Curves R) (v : Uses w R)
    (k : Compatible o w R (Prescribed.put h '' W))
    (a : Initial w b p R (Prescribed.put h '' W)) : Formula t P w p W :=
  framed t d m (make_frame law k (lift_net d j.start.loopless m (d.drawing m u v))
    (Directions.wall_charts d m j.start.loopless (d.drawing m u v)) j a)

/-- For a polygon path the original lift itself suffices.
Only cyclic compatibility at that lift is required. -/
theorem plane (t : HomeoEuler) (law : PolygonLaw o) (d : Prescribed.PlaneDrawing P w W) :
    ∃ h, Prescribed.Positioned h P (Prescribed.raise h P) ∧
      Prescribed.large h '' Prescribed.lens.diagram (Prescribed.put h '' W) = W ∧
      (Compatible o w (Prescribed.raise h P) (Prescribed.put h '' W) →
       ∀ p, History w false p → Formula t P w p W) := by
  obtain ⟨h,m,a,_,e,_⟩ := d.prepare_lift
  refine ⟨h,m,e,?_⟩
  intro k p j
  exact path_formula t law d j m a.curves a.uses k (by simp [Initial])

/-- The coordinate is independent of the choice of representative
of the same arrow, even when compared inside the larger category. -/
theorem arrow_coordinate (t : HomeoEuler) {X Y : FullClass P W}
    (e : asArrow X = asArrow Y) (w : Web) (c : Paint) (s : Specialization K) :
    fullValue t w c s X = fullValue t w c s Y :=
  congrArg _ (asArrow.injective e)

/-- The arrow and the representative are fixed before the coloring.
Only the last statement, comparing coordinates for *other*
representatives under continuous isotopy, needs the Euler input. -/
def ArrowFormula (P : Prescribed.Diagram) (W : Set Plane) (w : Web) (p : Path)
    (a : Prescribed.Plan P) (g : W.Finite) :=
  ∀ ds ∈ dots (p.countP fun z => z.r.length == 2),
    ∃ A : Representative P W, A.marks.length = ds.sum ∧
      (∃ F G, Extension P W A.support A.seams A.regular F G ∧
        CellularModel P W A.support A.seams F G) ∧
      ∃ X : Scene.Arrow source (target a g A), embed a g A (Quot.mk full A) = X ∧
      ∀ f, Tait w f → ∃ c, (∀ i ∈ edges w, hue c i = f i) ∧
        (Passes p f ↔ ∃! u, Color w P A.regular A.seams c u) ∧
        ∀ {K : Type} [Field K] (s : Specialization K),
          A.value w c s = s.coordinate p c ds ∧
          (Passes p f → A.value w c s = s.product c p ds) ∧
          (¬Passes p f → A.value w c s = 0) ∧
          (∀ B : Representative P W, related A B → B.value w c s = A.value w c s) ∧
          (HomeoEuler → ∀ B : Representative P W, embed a g A (Quot.mk full B) = X →
            B.value w c s = A.value w c s)

theorem arrows (a : Prescribed.Plan P) (g : W.Finite) (u : ClassFormula P w p W) :
    ArrowFormula P W w p a g := by
  intro ds i
  obtain ⟨A,m,e,_,h⟩ := u ds i
  refine ⟨A,m,e,_,rfl,?_⟩
  intro f k
  obtain ⟨c,t,j,_,_,r⟩ := h _ k
  refine ⟨c,t,j,?_⟩
  intro K inst s
  obtain ⟨z,l,n⟩ := r s
  refine ⟨z,l,n,?_,fun t B y => (well_defined t a g A B y.symm w c s).symm⟩
  intro B y
  have v := congrArg (coordinate w c s) (Quot.sound y)
  exact v.symm

/-- The entire path, including the optional initial smoothing, on
one prescribed boundary. No recursive drawing hypothesis occurs. -/
theorem realization (law : PolygonLaw o)
    (d : Prescribed.PlaneDrawing P w W) (j : History w b p)
    {h : ℝ} (m : Prescribed.Positioned h P R) (u : Curves R) (v : Uses w R)
    (k : Compatible o w R (Prescribed.put h '' W))
    (a : Initial w b p R (Prescribed.put h '' W)) :
    ClassFormula P w p W ∧ ArrowFormula P W w p d.plan d.finite := by
  have n := d.drawing m u v
  have r := make_frame law k (lift_net d j.start.loopless m n)
    (Directions.wall_charts d m j.start.loopless n) j a
  obtain ⟨A,Z,y,i⟩ := r.stack
  have t := Standard.realizes (m.half y i)
  rw [Prescribed.project m.pos (fun x j => m.fits x (d.subset j))] at t
  have e := on_quotient (t.cellular d.plan d.finite)
  exact ⟨e,arrows d.plan d.finite e⟩

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
