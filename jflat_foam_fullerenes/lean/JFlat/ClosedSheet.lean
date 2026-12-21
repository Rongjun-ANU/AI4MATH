/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedClose

/-! State the external evaluation on a closed carrier, independently
of all cuts, diagrams and bases. Finiteness and the color bound of the
stack are proved using actual connected components. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Set Topology Rays Radial Roots Points W4Index

structure Sheet where
  support : Set XYZ
  compact : IsCompact support
  polyhedral : PL.Polyhedral support
  regular : Set XYZ
  subset : regular ⊆ support
  finite : Finite (Components regular)
  dots : List (↥regular)
  distinct : dots.Nodup
  accept : (Components regular → ℕ) → Prop
  bounded : ∀ f, accept f → ∀ i, f i < 3
  enumeration : Fintype {f // accept f}
  chi : {f // accept f} → ℕ → ℤ

namespace Sheet
variable (S : Sheet)
abbrev Color := {f // S.accept f}

def deg (f : S.Color) : ℤ := 2 * (S.dots.length : ℤ) - (S.chi f 0 + S.chi f 1 + S.chi f 2)

def sum (p : Point) :=
  let _ := S.enumeration
  ∑ f : S.Color, ((S.dots.map fun v => p.color (f.val (atom v.property))).prod /
    ((p.b+p.c)^(S.chi f 0 / 2) * (p.a+p.c)^(S.chi f 1 / 2) * (p.a+p.b)^(S.chi f 2 / 2)))

def Admissible := ∀ f : S.Color, 2 ∣ S.chi f 0 ∧ 2 ∣ S.chi f 1 ∧ 2 ∣ S.chi f 2

def Polynomiality := ∀ f : S.Color, ∃ q : List Vertex,
  (∀ u ∈ q, wt u = S.deg f) ∧ ∀ p : Point, p.regular → S.sum p = valueAt p.symm q

end Sheet

variable {w : Web} {V : View w}
namespace Stack
variable (D E : Body V)

def joinParts : Components D.regular ⊕ Components E.regular → Components (smooth D E) :=
  Sum.elim (push (show D.regular ⊆ smooth D E from subset_union_left))
    (push (show upper D E ⊆ smooth D E from subset_union_right) ∘ reflectParts D E)

theorem onto : Function.Surjective (joinParts D E) := by
  intro i
  refine components_induction (P:=fun k => ∃ a, joinParts D E a = k) ?_ i
  intro x hx
  rcases hx with h|h
  · exact ⟨.inl (atom h),push_atom (show D.regular ⊆ smooth D E from subset_union_left) h⟩
  · obtain ⟨j,e⟩ := (reflectParts D E).surjective (atom h)
    refine ⟨.inr j,?_⟩
    simp only [joinParts,Sum.elim_inr,Function.comp_apply,e,push_atom]

theorem finite_parts : Finite (Components (smooth D E)) := by
  let _ := D.finite
  let _ := E.finite
  exact Finite.of_surjective _ (onto D E)

theorem bounded (a : D.Traced) (b : E.Traced) (f : Color D E) (i : Components (smooth D E)) :
    f.val i < 3 := by
  obtain ⟨j,rfl⟩ := onto D E i
  obtain ⟨c,h⟩ := f.property.1
  obtain ⟨d,k⟩ := f.property.2
  cases j with
  | inl i => exact a.three (c:=c.val) ⟨_,h⟩ i
  | inr i => exact b.three (c:=d.val) ⟨_,k⟩ i

def close (a : D.Traced) (b : E.Traced) (ok : Exhaust.Exact w (enumerate w).toList) : Sheet where
  support := whole D E
  compact := compact D E
  polyhedral := flat D E
  regular := smooth D E
  subset := by
    rintro x (h|⟨y,h,rfl⟩)
    · exact .inl (D.subset h)
    · exact .inr ⟨_,E.subset h,rfl⟩
  finite := finite_parts D E
  dots := sites D E
  distinct := sites_distinct D E
  accept F := valid D (first D E F) ∧ valid E (second D E F)
  bounded F h := bounded D E a b ⟨F,h⟩
  enumeration := by classical exact Fintype.ofList _ (occurs D E a b ok)
  chi := counts D E a b ok

end Stack

namespace Family
variable (C : Family V)

def sheet (a b : C.Generator) :=
  Stack.close a.val b.val (C.trace _ a.property) (C.trace _ b.property) C.exactColors

theorem external_iff : C.ClosedInput ↔ ∀ a b : C.Generator,
    (C.sheet a b).Admissible ∧ (C.sheet a b).Polynomiality := by
  constructor
  · intro h a b
    exact ⟨h.even a b,h.poly a b⟩
  · intro h
    exact ⟨fun a b => (h a b).1,fun a b => (h a b).2⟩

end Family
end
end JFlat.Disk.Spherical.Fixed.Ordinary
