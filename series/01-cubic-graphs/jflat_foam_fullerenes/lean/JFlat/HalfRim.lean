/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.HalfSpace

/-! The boundary test is made inside the boundary plane. It is
equivalent to the three-color condition on the added vertical seams.
All comparisons use the components of the original support. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Extension
open PL (xy atLevel)

namespace Half
variable (A : Half V) (h : PL.Polygonal V.diagram)

def nearRim (f : Components A.regular → ℕ) (k : ℕ) :=
  closure {u | ∃ m : atLevel u A.level ∈ A.regular, f (atom m) = k}

def Legal (c : Paint) (f : Components A.regular → ℕ) :=
  (∀ i, f i < 3) ∧ (∀ x ∈ A.singular, ∀ k < 3, x ∈ nearColor f k) ∧
  (∀ u ∈ A.sites, ∀ k < 3, u ∈ A.nearRim f k) ∧
  ∀ e ∈ edges w, ∀ u, rim V e u → ∀ m : atLevel u A.level ∈ A.regular,
    f (atom m) = hue c e

def restrict (g : Components (A.collar h).regular → ℕ) := g ∘ A.parts h

theorem exposed {u : PL.Plane} {t : ℝ} (a : A.level ≤ t) (b : t ≤ A.level + 1) :
    atLevel u t ∈ (A.collar h).regular ↔ atLevel u A.level ∈ A.regular := by
  rw [A.padded]
  exact Extension.top a b

variable (g : Components (A.collar h).regular → ℕ)

theorem same {x : XYZ} (r : x ∈ (A.collar h).regular) (m : flatten A.level x ∈ A.regular) :
    A.restrict h g (atom m) = g (atom r) :=
  congrArg g (extend_back A.flat (A.padded h) m r)

theorem raised {u : PL.Plane} {t : ℝ} (a : A.level ≤ t)
    (m : atLevel u A.level ∈ A.regular) (r : atLevel u t ∈ (A.collar h).regular) :
    A.restrict h g (atom m) = g (atom r) := by
  have e : flatten A.level (atLevel u t) = atLevel u A.level := by
    change atLevel u (min t A.level) = _
    rw [min_eq_right a]
  have n := (A.padded h ▸ r : atLevel u t ∈ pad A.level A.regular)
  exact Eq.trans (congrArg (A.restrict h g) (by apply Subtype.ext; simp [atom,e]))
    (A.same h g r n.2)

theorem base_near {x : XYZ} (m : PL.up x ≤ A.level) (k : ℕ) :
    x ∈ nearColor g k ↔ x ∈ nearColor (A.restrict h g) k := by
  constructor
  · intro n
    have z : MapsTo (flatten A.level)
        {y | ∃ r : y ∈ (A.collar h).regular, g (atom r) = k}
        {y | ∃ r : y ∈ A.regular, A.restrict h g (atom r) = k} := by
      rintro y ⟨r,e⟩
      have u := (A.padded h ▸ r : y ∈ pad A.level A.regular)
      exact ⟨u.2,(A.same h g r u.2).trans e⟩
    have p := z.closure (Extension.continuous A.level) n
    rwa [Extension.fixed m] at p
  · intro n
    refine closure_mono ?_ n
    rintro y ⟨r,e⟩
    have u : y ∈ (A.collar h).regular := by rw [A.padded]; exact into A.flat r
    exact ⟨u,(congrArg g (extend_at A.flat (A.padded h) r u)).symm.trans e⟩

theorem high_near (u : PL.Plane) (t : ℝ) (a : A.level < t) (b : t ≤ A.level + 1) (k : ℕ) :
    atLevel u t ∈ nearColor g k ↔ u ∈ A.nearRim (A.restrict h g) k := by
  constructor
  · intro n
    have p : IsOpen {x : XYZ | A.level < PL.up x} :=
      isOpen_lt continuous_const (by unfold PL.up; fun_prop)
    have z : MapsTo xy ({x : XYZ | A.level < PL.up x} ∩
        {y | ∃ r : y ∈ (A.collar h).regular, g (atom r) = k})
        {v | ∃ r : atLevel v A.level ∈ A.regular, A.restrict h g (atom r) = k} := by
      rintro y ⟨m,r,e⟩
      change A.level < PL.up y at m
      have s : atLevel (xy y) A.level ∈ A.regular :=
        (A.exposed h m.le r.1.1).mp r
      exact ⟨s,(A.raised h g m.le s r).trans e⟩
    exact z.closure (by unfold xy; fun_prop) (p.inter_closure ⟨a,n⟩)
  · intro n
    have z : MapsTo (fun v => atLevel v t)
        {v | ∃ r : atLevel v A.level ∈ A.regular, A.restrict h g (atom r) = k}
        {y | ∃ r : y ∈ (A.collar h).regular, g (atom r) = k} := by
      rintro v ⟨r,e⟩
      have s := (A.exposed h a.le b).mpr r
      exact ⟨s,(A.raised h g a.le r s).symm.trans e⟩
    exact z.closure (by unfold atLevel; fun_prop) n

theorem legal (c : Paint) : (A.collar h).Legal c g ↔ A.Legal c (A.restrict h g) := by
  have up : A.level < A.level+1 := by linarith
  constructor
  · rintro ⟨l,s,d⟩
    refine ⟨fun i => l _,fun x m k b => (A.base_near h g (A.wires x m) k).mp
      (s x (into A.wires m) k b),?_,?_⟩
    · intro u m k b
      exact (A.high_near h g u _ up le_rfl k).mp
        (s _ ((Extension.top up.le le_rfl).mpr m) k b)
    · intro e he u r m
      have n := (A.exposed h up.le le_rfl).mpr m
      exact (A.raised h g up.le m n).trans (d e he u r n)
  · rintro ⟨l,s,z,d⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := (A.parts h).surjective i
      exact l j
    · intro x m k b
      rcases le_or_gt (PL.up x) A.level with y|y
      · have t := (show x ∈ pad A.level A.singular from m).2
        rw [Extension.fixed y] at t
        exact (A.base_near h g y k).mpr (s _ t k b)
      · have t := (show x ∈ pad A.level A.singular from m).1
        exact (A.high_near h g (xy x) _ y t k).mpr
          (z _ ((Extension.top (u := xy x) y.le t).mp m) k b)
    · intro e he u r m
      have n := (A.exposed h up.le le_rfl).mp m
      exact (A.raised h g up.le n m).symm.trans (d e he u r n)

def colors (c : Paint) : (A.collar h).body.Color c ≃ {f // A.Legal c f} :=
  (Equiv.arrowCongr (A.parts h).symm (Equiv.refl ℕ)).subtypeEquiv (fun f => A.legal h f c)

end Half

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
