/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Boundary

/-! Negative degrees in the ordinary universal construction. The finite
incidence counts and the local replacements are geometric inputs. The
corner identity, the existence of a short disk or sphere, and the descent
to the two kinds of boundary collars follow from these inputs. -/
namespace JFlat.ShortFacet
noncomputable section

/-- Count sides on the compactification, with multiplicity. An entire
circle without a vertex has no sides. -/
structure Facet where
  genus : ℕ
  components : ℕ
  web : ℕ
  seam : ℕ

namespace Facet
variable (P : Facet)

def chi : ℤ := 2 - 2 * (P.genus : ℤ) - (P.components : ℤ)

def corners : ℕ := P.web + P.seam

def excess : ℤ := 4 * P.chi - (P.corners : ℤ)

def Disk : Prop := P.genus = 0 ∧ P.components = 1

/-- A closed walk along the seam graph carries the two parts of its
bipartition, including at both occurrences of the initial vertex. -/
def Alternating : Prop :=
  ∃ side : ℕ → Bool, side P.seam = side 0 ∧ ∀ i < P.seam, side (i+1) ≠ side i

theorem even (a : P.Alternating) : P.seam % 2 = 0 := by
  obtain ⟨side,e,step⟩ := a
  have test (n : ℕ) (h : n ≤ P.seam) : side n = side 0 ↔ n % 2 = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have flip (x y z : Bool) (ne : x ≠ y) : x = z ↔ y ≠ z := by
        cases x <;> cases y <;> cases z <;> simp_all
      rw [flip _ _ _ (step n h), ne_eq, ih (by omega)]
      omega
  exact (test _ le_rfl).mp e

/-- The five possible patches with positive excess. The two boundary
patches contain one web edge and respectively zero and one tetrahedron. -/
inductive Patch : Prop where
  | sphere (g : P.genus = 0) (b : P.components = 0)
  | ring (d : P.Disk) (w : P.web = 0) (s : P.seam = 0)
  | digon (d : P.Disk) (w : P.web = 0) (s : P.seam = 2)
  | zip (d : P.Disk) (w : P.web = 1) (s : P.seam = 1)
  | ih (d : P.Disk) (w : P.web = 1) (s : P.seam = 2)

theorem classify (h : 0 < P.excess) (collar : P.web ≤ P.seam)
    (cycle : P.Disk → P.web = 0 → P.Alternating) : P.Patch := by
  unfold excess chi corners at h
  have g : P.genus = 0 := by omega
  by_cases b : P.components = 0
  · exact .sphere g b
  have d : P.Disk := ⟨g,by omega⟩
  by_cases w : P.web = 0
  · have parity := P.even (cycle d w)
    rcases (show P.seam = 0 ∨ P.seam = 2 by omega) with s | s
    · exact .ring d w s
    · exact .digon d w s
  · have one : P.web = 1 := by omega
    rcases (show P.seam = 1 ∨ P.seam = 2 by omega) with s | s
    · exact .zip d one s
    · exact .ih d one s

end Facet

structure Counts where
  facets : List Facet
  dots : ℕ
  vertices : ℕ
  edges : ℕ
  tetra : ℕ
  intervals : ℕ
  rings : ℕ

namespace Counts
variable (C : Counts)

def singularChi : ℤ := (C.vertices : ℤ) + C.tetra - C.intervals
def foamChi : ℤ := C.singularChi - C.edges + (C.facets.map Facet.chi).sum

/-- The endpoints count incidences at trivalent boundary and tetrahedral
interior vertices. Every web side lies on one facet and every seam
interval has three pages. The collar separates successive web sides. -/
structure Incidence (d : ℤ) : Prop where
  webEnds : 2 * C.edges = 3 * C.vertices
  seamEnds : 2 * C.intervals = C.vertices + 4 * C.tetra
  webSides : (C.facets.map Facet.web).sum = C.edges
  seamSides : (C.facets.map Facet.seam).sum = 3 * C.intervals
  collar : ∀ P ∈ C.facets, P.web ≤ P.seam
  cycle : ∀ P ∈ C.facets, P.Disk → P.web = 0 → P.Alternating
  grading : d = 2 * (C.dots : ℤ) - 2 * C.foamChi - C.singularChi

theorem total (l : List Facet) :
    (l.map Facet.excess).sum =
      4 * (l.map Facet.chi).sum - ((l.map Facet.web).sum : ℤ) -
        ((l.map Facet.seam).sum : ℤ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Facet.excess, Facet.corners, Nat.cast_add]
    omega

theorem identity {d : ℤ} (h : C.Incidence d) :
    (C.facets.map Facet.excess).sum = 4 * (C.dots : ℤ) - 2 * d := by
  rw [total, h.webSides, h.seamSides, h.grading]
  unfold foamChi singularChi
  have w := h.webEnds
  have s := h.seamEnds
  omega

theorem positive (l : List Facet) (h : 0 < (l.map Facet.excess).sum) :
    ∃ P ∈ l, 0 < P.excess := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons] at h
    by_cases e : 0 < p.excess
    · exact ⟨p,List.mem_cons_self,e⟩
    obtain ⟨q,m,y⟩ := ih (by omega)
    exact ⟨q,List.mem_cons_of_mem _ m,y⟩

theorem short {d : ℤ} (h : C.Incidence d) (hd : d < 0) :
    ∃ P ∈ C.facets, P.Patch := by
  obtain ⟨P,m,e⟩ := positive C.facets (by rw [C.identity h]; omega)
  exact ⟨P,m,P.classify e (h.collar P m) (h.cycle P m)⟩

end Counts

variable {A : Boundary} {degree : A.Foam → ℤ} {U : Submodule F (A.Foam → F)}

/-- A local replacement holds in every closure. Only terms of the same
degree occur in the ordinary theory, and the zero combination is allowed. -/
def Replaces (A : Boundary) (degree : A.Foam → ℤ) (x : A.Foam)
    (lower : A.Foam → Prop) : Prop :=
  A.closed x ∈ Submodule.span F {v | ∃ y, degree y = degree x ∧ lower y ∧ A.closed y = v}

/-- The geometric input includes the ordinary empty-coloring rule, the
surface census, and three local reductions. The link of a ring disk is
two circles. The link of a two-corner internal disk admits a basis using
digons and a circle. The two remaining hypotheses test the individual
boundary collars against the specified subspace of closed rows. -/
structure Data (A : Boundary) (degree : A.Foam → ℤ)
    (U : Submodule F (A.Foam → F)) where
  count : A.Foam → Counts
  colored : A.Foam → Prop
  empty : ∀ x, ¬ colored x → A.closed x = 0
  census : ∀ x, colored x → (count x).Incidence (degree x)
  sphere : ∀ x, colored x → ∀ P ∈ (count x).facets, P.genus = 0 → P.components = 0 →
    Replaces A degree x fun y => (count y).tetra = (count x).tetra ∧
      (count y).rings = (count x).rings ∧ (count y).facets.length < (count x).facets.length
  ring : ∀ x, colored x → ∀ P ∈ (count x).facets, P.Disk → P.web = 0 → P.seam = 0 →
    Replaces A degree x fun y => (count y).tetra = (count x).tetra ∧
      (count y).rings < (count x).rings
  digon : ∀ x, colored x → ∀ P ∈ (count x).facets, P.Disk → P.web = 0 → P.seam = 2 →
    Replaces A degree x fun y => (count y).tetra < (count x).tetra
  zip : ∀ x, colored x → degree x < 0 →
    ∀ P ∈ (count x).facets, P.Disk → P.web = 1 → P.seam = 1 → A.closed x ∈ U
  ih : ∀ x, colored x → degree x < 0 →
    ∀ P ∈ (count x).facets, P.Disk → P.web = 1 → P.seam = 2 → A.closed x ∈ U

theorem collect {x : A.Foam} {lower : A.Foam → Prop} (r : Replaces A degree x lower)
    (h : ∀ y, degree y = degree x → lower y → A.closed y ∈ U) : A.closed x ∈ U := by
  refine (Submodule.span_le.mpr ?_ : Submodule.span F
    {v | ∃ y, degree y = degree x ∧ lower y ∧ A.closed y = v} ≤ U) r
  rintro _ ⟨y,e,l,rfl⟩
  exact h y e l

theorem reduce (D : Data A degree U) (x : A.Foam) (h : degree x < 0) :
    A.closed x ∈ U := by
  classical
  by_cases c : D.colored x
  · obtain ⟨P,m,s⟩ := (D.count x).short (D.census x c) h
    cases s with
    | sphere g b =>
      refine collect (D.sphere x c P m g b) ?_
      rintro y e ⟨t,r,l⟩
      exact reduce D y (e.trans_lt h)
    | ring d w a =>
      refine collect (D.ring x c P m d w a) ?_
      rintro y e ⟨t,r⟩
      exact reduce D y (e.trans_lt h)
    | digon d w a =>
      refine collect (D.digon x c P m d w a) ?_
      intro y e t
      exact reduce D y (e.trans_lt h)
    | zip d w a => exact D.zip x c h P m d w a
    | ih d w a => exact D.ih x c h P m d w a
  · rw [D.empty x c]
    exact U.zero_mem
termination_by ((D.count x).tetra, (D.count x).rings, (D.count x).facets.length)
decreasing_by
  · rw [t,r]
    exact Prod.Lex.right _ (Prod.Lex.right _ l)
  · rw [t]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ r)
  · exact Prod.Lex.left _ _ t

end
end JFlat.ShortFacet
