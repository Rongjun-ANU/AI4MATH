/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.VietorisTransport
import JFlat.ShellPLResult
import JFlat.ShellMotion
import JFlat.ShellWebObject

/-! Euler counts, degrees and coordinates under continuous isotopies.
The homotopy comparison of finite samples removes the topological
Euler input for the entire slab quotient. -/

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


theorem homeoEuler : HomeoEuler :=
  fun _ _ => Vietoris.homeomorphic

theorem image_count (a : Covered S) (b : Covered T) (f : Space ≃ₜ Space)
    (e : f '' S = T) : Sweep.euler S = Sweep.euler T :=
  homeoEuler _ _ a b (f.subtype fun _ => by rw [← e,f.injective.mem_set_image])

namespace Scene
variable {a b : Scene}

def degree (a : Scene) :=
  2 * (a.dots.length : ℤ) - 2 * Sweep.euler a.body - Sweep.euler a.seam

theorem counts (i : Foam a) (j : Foam b) (k : Related a b) :
    Sweep.euler a.body = Sweep.euler b.body ∧
    Sweep.euler a.seam = Sweep.euler b.seam ∧ a.dots.length = b.dots.length := by
  obtain ⟨D,h,m,L,p,g⟩ := k
  exact ⟨image_count (covered i.flat) (covered j.flat) _ h,
    image_count (covered i.wires.poly) (covered j.wires.poly) _ m,
    g.length_eq.trans p.length_eq⟩

theorem degree_eq (i : Foam a) (j : Foam b) (k : Related a b) : degree a = degree b := by
  obtain ⟨h,u,t⟩ := counts i j k
  rw [degree,degree,h,u,t]

end Scene

theorem band_eq (h : Bridge A B) (f : Components B.regular → ℕ) (k : ℕ) :
    Sweep.euler (Spherical.Fixed.band f (· ≠ k)) =
    Sweep.euler (Spherical.Fixed.band (h.pull f) (· ≠ k)) :=
  h.count homeoEuler f k

theorem isotopy_invariant (e : full A B) (w : Web) (c : Paint) (s : Specialization K) :
    A.value w c s = B.value w c s :=
  full_invariant homeoEuler e w c s

theorem simultaneous (e : Scene.Simultaneous (scene A) (scene B))
    (w : Web) (c : Paint) (s : Specialization K) :
    Scene.degree (scene A) = Scene.degree (scene B) ∧ A.value w c s = B.value w c s := by
  have j := (Scene.related_iff_simultaneous (Scene.actual A).distinct
    (Scene.actual B).distinct).mpr e
  exact ⟨Scene.degree_eq (Scene.actual A) (Scene.actual B) j,isotopy_invariant j w c s⟩

def classValue (w : Web) (c : Paint) (s : Specialization K) : FullClass P W → K :=
  fullValue homeoEuler w c s

theorem classValue_mk (w : Web) (c : Paint) (s : Specialization K) (A : Representative P W) :
    classValue w c s (Quot.mk full A) = A.value w c s := rfl

namespace WebObject
variable {G H : Oriented}

def degree (V : Arrow G H) : ℤ :=
  Scene.degree (Arrow.represented V).choose

theorem degree_mk {V : Arrow G H} {F : Scene} (h : Arrow.Represents F V) :
    degree V = Scene.degree F := by
  obtain ⟨a,_,_,k⟩ := (Arrow.represented V).choose_spec
  exact Scene.degree_eq a h.1 (Scene.exact_iff.mp (k.trans h.2.2.2.symm))

def evaluation (e : G.support = Prescribed.view P all)
    (w : Web) (c : Paint) (s : Specialization K) (X : Arrow empty G) : K :=
  classValue w c s ((classes G e).symm X)

theorem evaluation_mk (e : G.support = Prescribed.view P all)
    (w : Web) (c : Paint) (s : Specialization K) (A : Representative P G.vertices) :
    evaluation e w c s (classes G e (Quot.mk full A)) = A.value w c s := by
  rw [evaluation,Equiv.symm_apply_apply,classValue_mk]

theorem evaluation_at (e : G.support = Prescribed.view P all)
    (w : Web) (c : Paint) (s : Specialization K) (A : Representative P G.vertices)
    {X : Arrow empty G} (h : Quot.mk Scene.Related (scene A) = X.underlying.val.val) :
    evaluation e w c s X = A.value w c s := by
  have j := classes_mk G e A
  have k : X = classes G e (Quot.mk full A) :=
    (Arrow.forget _ _).injective (Subtype.ext (Subtype.ext (h.symm.trans j.2.2.2)))
  rw [k,evaluation_mk]

end WebObject

open Exhaust Cells Splice
variable {o : Directed.Order} {w : Web} {p : Path} {b : Bool} {R : Sketch} {h : ℝ}

theorem isotopy_formula (ds : Atlas.Triangulation) (s : Atlas.Separation o)
    (nb : b = true → Atlas.Cyclic o ∧ Atlas.Collars o) (d : Prescribed.PlaneDrawing P w W)
    (m : Prescribed.Positioned h P R) (u : Curves R) (v : Uses w R)
    (k : Directed.Compatible o w R (Prescribed.put h '' W)) (j : History w b p) :
    Formula homeoEuler P w p W :=
  on_full homeoEuler (Atlas.realization ds s nb d m u v k j).1

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
