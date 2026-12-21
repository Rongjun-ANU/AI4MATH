/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PointRank
import JFlat.PointLaw
import JFlat.W4Ordinary

/-! Lift the finite certificates to the projected bodies and compare the
resulting vectors with the unrestricted space of ordinary testers. -/
namespace JFlat.Disk.Points
noncomputable section
open Matrix Submodule Module Spherical.Fixed Spherical.Fixed.Ordinary W4Index

variable {a : Input} {s : Sample} {D : View a.web[0]!} {C : Ordinary.Family D}

/-- Every supported disk is in the family, independently of selection. -/
def Includes {w : Web} {D : View w} (C : Ordinary.Family D) (b : Bool) :=
  ∀ {e : Expression}, ∀ (P : Supported w b e) u, C.included (P.exhibit D u)

def realize (inc : Includes C true) {u : Word} (h : Supported a.web[0]! true (one u)) :
    C.Generator := ⟨h.exhibit D (token u),inc h _⟩

theorem realize_degree (inc : Includes C true) {u : Word}
    (h : Supported a.web[0]! true (one u)) :
    (realize inc h).val.degree = u.deg := h.exhibit_degree D (token u)

theorem realize_entry (inc : Includes C true) (dim : (enumerate a.web[0]!).size = 180)
    {u : Word} (h : Supported a.web[0]! true (one u)) (p : Point) (i : Fin 180) :
    Expansion.observe C p (realize inc h) i = entry p u (enumerate a.web[0]!)[i.val]! := by
  have lt : i.val < (enumerate a.web[0]!).size := dim.symm ▸ i.isLt
  change p.total ((h.exhibit D (token u)).entries i.val) = _
  rw [h.records_eq,Supported.summand,dite_eq_left lt,Aligned.cellsOf_eq]
  exact congrArg p.total (h.table_entry (token u) lt)

theorem words_range {α β : Type} (v : β → V) (f : α → β) :
    words (K:=K) v (Set.range f) = span K (Set.range (v ∘ f)) := by
  unfold words
  congr 1
  ext z
  constructor
  · rintro ⟨⟨_,i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,i,rfl⟩,rfl⟩

namespace Data
variable (H : Data a s) (inc : Includes C true)

theorem dim (H : Data a s) : (enumerate a.web[0]!).size = 180 := H.colors ▸ H.size

def evens (H : Data a s) (inc : Includes C true) := fun i => realize inc (H.even i)
def negatives (H : Data a s) (inc : Includes C true) := fun i => realize inc (H.neg i)

include H in
theorem span_eq {n : ℕ} {u : Fin n → Word} (h : ∀ i, Supported a.web[0]! true (one (u i)))
    (p : Point) : words (K:=K) (Expansion.observe C p) (Set.range fun i => realize inc (h i)) =
      space (vectors a.colors[0]! p u) := by
  rw [words_range,space,H.colors,vectors]
  apply congrArg (span K)
  apply congrArg Set.range
  funext i j
  exact realize_entry inc H.dim (h i) p j

include H in
theorem low_eq :
    words (K:=K) (Expansion.observe C y) (Set.range (H.negatives inc ∘ firstTen)) =
      space ((vectors a.colors[0]! y s.neg).submatrix id firstTen) := by
  rw [words_range,space,H.colors,vectors]
  apply congrArg (span K)
  apply congrArg Set.range
  funext i j
  exact realize_entry inc H.dim (H.neg _) y j

variable (P : Expansion C) (B : Coordinates P.law 180)

theorem move_dim {U W : Submodule K V} {d : ℕ}
    (h : U = W) (e : finrank K W = d) : finrank K U = d := h.symm ▸ e

theorem regular (H : Data a s) (inc : Includes C true) :
    ∀ v ∈ words (K:=K) (Expansion.observe C x) (Set.range (H.evens inc)),
    (∀ w ∈ words (K:=K) (Expansion.observe C x) (Set.range (H.evens inc)),
      dotProduct v w = 0) → v = 0 := by
  unfold evens
  rw [H.span_eq inc H.even]
  exact H.ranks.regular

set_option maxRecDepth 3500 in
def evaluations (H : Data a s) (inc : Includes C true) {m : ℕ} (dim : m = (enumerate a.web[0]!).size) :
    Evaluations ((B.free dim).tests bits) V where
  s := x.symm
  t := y.symm
  dual := dotProductEquiv K (Fin 180)
  second := (dotProductEquiv K (Fin 180)).toLinearMap
  x := Expansion.observe C x
  y := Expansion.observe C y
  closed a b := by
    refine ⟨P.monomials a b,P.weight a b,P.observed H.dim a b x (.inl rfl),
      P.observed H.dim a b y (.inr rfl),?_⟩
    exact (congrArg bits (B.pairing a b 0).symm).trans (at_origin (P.monomials a b))
  E := Set.range (H.evens inc)
  N := Set.range (H.negatives inc)
  U := Set.range (H.negatives inc ∘ firstTen)
  even := by
    rintro _ ⟨i,rfl⟩
    change (realize inc (H.even i)).val.degree % 2 = 0
    rw [realize_degree,H.parity]
  negative := by
    rintro _ ⟨i,rfl⟩
    change (realize inc (H.neg i)).val.degree < 0 ∧ (realize inc (H.neg i)).val.degree % 2 = 1
    rw [realize_degree]
    exact H.negative i
  subset := Set.range_comp_subset_range _ _
  low := by
    rintro _ ⟨i,rfl⟩
    change (realize inc (H.neg (firstTen i))).val.degree = -3
    rw [realize_degree,H.low]
  ambient := by rw [finrank_pi,Fintype.card_fin]
  evens := move_dim (H.span_eq inc H.even x) H.ranks.even
  restricted := H.regular inc
  nx := move_dim (H.span_eq inc H.neg x) H.ranks.nx
  ny := move_dim (H.span_eq inc H.neg y) H.ranks.ny
  small := move_dim (H.low_eq inc) H.ranks.low

end Data
end
end JFlat.Disk.Points
