/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RegisteredParity

/-! State the closed-foam input on global colorings of the glued
carrier. Take one factor per actual dot. Use the Euler counts of the
retained cells, subtracting the interface cells. No open evaluation,
boundary dot product or freeness appears in the polynomiality input. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Family
noncomputable section
open Roots Points W4Index
variable {w : Web} {V : View w} (C : Family V) (a b : C.Generator)

abbrev Coloring := Stack.Color a.val b.val

@[instance_reducible] def colors : Fintype (C.Coloring a b) := by
  classical
  exact Fintype.ofList _ (Stack.occurs _ _ (C.trace _ a.property) (C.trace _ b.property) C.exactColors)

def chi (f : C.Coloring a b) (i : ℕ) :=
  Stack.counts a.val b.val (C.trace _ a.property) (C.trace _ b.property) C.exactColors f i

def colorDegree (f : C.Coloring a b) : ℤ :=
  2 * ((Stack.sites a.val b.val).length : ℤ) - (C.chi a b f 0 + C.chi a b f 1 + C.chi a b f 2)

def contribution (p : Point) (f : C.Coloring a b) :=
  ((Stack.sites a.val b.val).map (fun v => p.color (f.val (atom v.property)))).prod /
    ((p.b+p.c)^(C.chi a b f 0 / 2) * (p.a+p.c)^(C.chi a b f 1 / 2) *
      (p.a+p.b)^(C.chi a b f 2 / 2))

def stateSum (p : Point) :=
  let _ := C.colors a b
  ∑ f, C.contribution a b p f

/-- Closed polynomiality in elementary symmetric variables. When there
are no colorings the empty list is the zero polynomial. -/
def Polynomiality : Prop :=
  ∀ (a b : C.Generator) (f : C.Coloring a b), ∃ q : List Vertex,
    (∀ u ∈ q, wt u = C.colorDegree a b f) ∧
    ∀ p : Point, p.regular → C.stateSum a b p = valueAt p.symm q

def term (f : C.Coloring a b) :=
  Stack.cellTerm a.val b.val (C.trace _ a.property) (C.trace _ b.property) C.exactColors f

theorem occurs (f : C.Coloring a b) : C.term a b f ∈ C.observed a b :=
  List.mem_map.mpr ⟨f,Stack.occurs _ _ _ _ _ f,rfl⟩

theorem degree (f : C.Coloring a b) : C.colorDegree a b f = a.val.degree + b.val.degree := by
  have count : (Stack.sites a.val b.val).length = (C.term a b f).mass := by
    have eq := congrArg List.length (Stack.sites_read a.val b.val (C.trace _ a.property)
      (C.trace _ b.property) C.exactColors f)
    simpa only [List.length_map,List.length_flatMap,List.length_replicate,term,Term.mass] using eq
  have mem := C.occurs a b f
  rw [observed,Stack.observed_eq _ _ _ _ _ C.double] at mem
  rw [colorDegree,count]
  exact Stack.graded _ _ (C.graded _ a.property) (C.graded _ b.property) mem

theorem ungroup (p : Point) (l : List (ℕ × ℕ)) :
    ((l.flatMap fun t => List.replicate t.2 t.1).map p.color).prod = p.marks l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons,List.map_append,List.prod_append,List.map_replicate,
      List.prod_replicate,ih]
    rfl

theorem read_dots (p : Point) (f : C.Coloring a b) :
    C.contribution a b p f = p.closed (C.term a b f) := by
  have e := congrArg (fun l => (List.map p.color l).prod)
    (Stack.sites_read a.val b.val (C.trace _ a.property) (C.trace _ b.property) C.exactColors f)
  simp only [List.map_map,Function.comp_def,ungroup] at e
  rw [contribution,e]
  rfl

theorem read_sum (p : Point) : C.stateSum a b p = ((C.observed a b).map p.closed).sum := by
  classical
  let _ := C.colors a b
  let l := Stack.allColors a.val b.val (C.trace _ a.property) (C.trace _ b.property) C.exactColors
  have full : l.toFinset = Finset.univ := by
    ext f
    exact iff_of_true (List.mem_toFinset.mpr (Stack.occurs _ _ _ _ _ f)) (Finset.mem_univ _)
  change (∑ f, C.contribution a b p f) = _
  rw [← full,List.sum_toFinset _ (Stack.once _ _ _ _ _),observed,Stack.observed,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun f _ => C.read_dots a b p f)

theorem polynomial (H : C.Polynomiality) : ∃ q : List Vertex,
    (∀ u ∈ q, wt u = a.val.degree + b.val.degree) ∧
    ∀ p : Point, p.regular → ((C.observed a b).map p.closed).sum = valueAt p.symm q := by
  by_cases h : Nonempty (C.Coloring a b)
  · obtain ⟨q,deg,v⟩ := H a b h.some
    rw [C.degree] at deg
    exact ⟨q,deg,fun p hp => (C.read_sum a b p).symm.trans (v p hp)⟩
  · refine ⟨[],by simp,fun p _ => ?_⟩
    let _ := C.colors a b
    rw [← C.read_sum,stateSum]
    exact Fintype.sum_eq_zero _ fun f => False.elim (h ⟨f⟩)

variable {S : Sources} {m : Bool} {hw : (w,m) ∈ Disk.marked}

def expand (ok : S.ParityOK) (H : (S.family V hw).Polynomiality) :
    Expansion (S.family V hw) where
  monomials a b := ((S.family V hw).polynomial a b H).choose
  weight a b := ((S.family V hw).polynomial a b H).choose_spec.1
  even := ok.even
  value a b p hp := ((S.family V hw).polynomial a b H).choose_spec.2 p
    (hp.elim (fun e => e.symm ▸ parameters.2.2.1) (fun e => e.symm ▸ parameters.2.2.2))

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Family
