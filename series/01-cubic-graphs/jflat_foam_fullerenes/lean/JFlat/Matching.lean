/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Surface

namespace JFlat.Matching

/- A matched black/white pair is indexed by i. At either end ports 0 and 1
are the two remaining edges in positive order after the matching edge.
In a graph route is a bijection of port sets. The identities below require
only the incidence equations, so they work for every such bijection. -/
variable {ι : Type}
abbrev Wiring (ι : Type) := ι → Bool → ι × Bool
abbrev Phase (ι : Type) := ι → Bool

def Valid (route : Wiring ι) (b w : Phase ι) : Prop :=
  ∀ i p, (b i ^^ p) = (w (route i p).1 ^^ (route i p).2)

def Cancels (b w : Phase ι) : Prop := ∀ i, b i = !(w i)

/-- Each matching has a common face bit h on both sides. At an endpoint
the three sectors after M, port 0, port 1 are h, !h, h. The two equations
identify opposite sectors at either end of every complementary edge. -/
def FaceBits (route : Wiring ι) (h : Phase ι) : Prop :=
  ∀ i p, ((!h i) ^^ p) = (h (route i p).1 ^^ (route i p).2) ∧
    (h i ^^ p) = ((!h (route i p).1) ^^ (route i p).2)

/-- A swap mask is constant on each connected component of the complement. -/
def ByComponents (route : Wiring ι) (b w b' w' : Phase ι) : Prop :=
  ∃ s t : Phase ι, (∀ i p, s i = t (route i p).1) ∧
    (∀ i, b' i = (b i ^^ s i)) ∧ ∀ i, w' i = (w i ^^ t i)

theorem component_swaps {route : Wiring ι} {b w u v : Phase ι}
    (h : Valid route b w) (k : Valid route u v) : ByComponents route b w u v := by
  have compat : ∀ a b c d p q : Bool, (a ^^ p) = (b ^^ q) →
      (c ^^ p) = (d ^^ q) → (a ^^ c) = (b ^^ d) := by decide
  have inv : ∀ a u : Bool, u = (a ^^ (a ^^ u)) := by decide
  exact ⟨fun i => b i ^^ u i, fun i => w i ^^ v i,
    fun i p => compat _ _ _ _ _ _ (h i p) (k i p), fun _ => inv _ _, fun _ => inv _ _⟩

theorem face_iff {route : Wiring ι} {h : Phase ι} :
    FaceBits route h ↔ Valid route (fun i => !(h i)) h := by
  have sides : ∀ a b p q : Bool, ((!a) ^^ p) = (b ^^ q) →
      (a ^^ p) = ((!b) ^^ q) := by decide
  exact ⟨fun k i p => (k i p).1,fun k i p => ⟨k i p, sides _ _ _ _ (k i p)⟩⟩

def eps (p : Bool) : Int := if p then -1 else 1
def V (is : List ι) (b w : Phase ι) : Int :=
  (is.map fun i => eps (b i) + eps (w i)).sum

theorem cancels_zero {b w : Phase ι} (c : Cancels b w) (is : List ι) :
    V is b w = 0 := by
  induction is with
  | nil => rfl
  | cons i l ih =>
    have e : ∀ p : Bool, eps (!p) + eps p = 0 := by decide
    simp only [V, List.map_cons, List.sum_cons, c i, e, Int.zero_add] at *
    exact ih

/-- The fixed-matching step of Theorem 6.4 in both directions. -/
theorem fixed_matching {route : Wiring ι} {b w : Phase ι} (c : Valid route b w) :
    (∃ h, FaceBits route h) ↔
    ∃ u v, Valid route u v ∧ Cancels u v ∧ ByComponents route b w u v ∧
      ∀ is, V is u v = 0 := by
  constructor
  · rintro ⟨h,f⟩
    have v := face_iff.mp f
    exact ⟨_,_,v,fun _ => rfl,component_swaps c v,cancels_zero (fun _ => rfl)⟩
  · rintro ⟨u,v,h,e,_⟩
    have he : u = fun i => !(v i) := funext e
    exact ⟨v,face_iff.mpr (he ▸ h)⟩

/-- Connectedness after contracting the matching. -/
def Connected (route : Wiring ι) : Prop :=
  ∀ f : Phase ι, (∀ i p, f i = f (route i p).1) → ∀ i j, f i = f j

theorem complement {route : Wiring ι} {h : Phase ι} (f : FaceBits route h) :
    FaceBits route (fun i => !(h i)) := by
  intro i p
  simpa only [Bool.not_not] using And.intro (f i p).2 (f i p).1

/-- Remark 6.5. A nonempty connected map with one face labeling has
exactly two. The white phase uniquely determines the black phase. -/
theorem exactly_two {route : Wiring ι} (conn : Connected route) (base : ι)
    {h : Phase ι} (f : FaceBits route h) :
    let h' := fun i => !(h i)
    h ≠ h' ∧ ∀ k, FaceBits route k ↔ k = h ∨ k = h' := by
  have diff : ∀ a b c d p q : Bool, ((!a) ^^ p) = (b ^^ q) →
      ((!c) ^^ p) = (d ^^ q) → (a ^^ c) = (b ^^ d) := by decide
  constructor
  · intro eq
    have s := congrFun eq base
    exact (show ∀ a : Bool, a ≠ !a by decide) _ s
  · intro k
    constructor
    · intro g
      have t := conn (fun i => h i ^^ k i) (fun i p =>
        diff _ _ _ _ _ _ (f i p).1 (g i p).1)
      cases e : (h base ^^ k base) with
      | false =>
        left
        exact funext fun i => (show ∀ a b : Bool, (a ^^ b) = false → b = a by decide)
          _ _ ((t i base).trans e)
      | true =>
        right
        exact funext fun i => (show ∀ a b : Bool, (a ^^ b) = true → b = !a by decide)
          _ _ ((t i base).trans e)
    · rintro (rfl | rfl)
      · exact f
      · exact complement f

def crosses (b w : Bool) : Int := if b = w then 1 else 0

/-- Arithmetic of the mod-two crossing count in Theorem 6.4. -/
theorem crossing_charge (is : List ι) (b w : Phase ι) :
    V is b w % 4 = (2 * (is.map fun i => crosses (b i) (w i)).sum) % 4 := by
  induction is with
  | nil => rfl
  | cons i l ih =>
    have r : ∀ a c : Bool, (eps a + eps c) % 4 = 2 * crosses a c % 4 := by decide
    specialize r (b i) (w i)
    simp only [V, List.map_cons, List.sum_cons] at *
    omega

end JFlat.Matching
