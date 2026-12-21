import Tait.NanotubeConnectivity

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Eliminating a tube prefix preserves all connections between the remaining
vertices when each pair of connected cut ports is joined. -/
namespace ParityTunneling.Separator
open Tait.Nanotube.Connectivity (Path)
variable {I B N : Type}
abbrev Whole (I B N : Type) := I ⊕ (B ⊕ N)
def leftVertex : I ⊕ B → Whole I B N
  | .inl i => .inl i
  | .inr b => .inr (.inl b)

inductive Glued (L : I ⊕ B → I ⊕ B → Prop) (R : B ⊕ N → B ⊕ N → Prop) :
    Whole I B N → Whole I B N → Prop
  | left {a b} : L a b → Glued L R (leftVertex a) (leftVertex b)
  | right {a b} : R a b → Glued L R (.inr a) (.inr b)

inductive Compressed (L : I ⊕ B → I ⊕ B → Prop) (R : B ⊕ N → B ⊕ N → Prop) :
    B ⊕ N → B ⊕ N → Prop
  | prefixPath {a b : B} : Path L (.inr a) (.inr b) → Compressed L R (.inl a) (.inl b)
  | right {a b} : R a b → Compressed L R a b

private def connected (A : X → X → Prop) : Setoid X where
  r := Path A
  iseqv := ⟨.refl,fun h => .symm h,fun a b => .trans a b⟩

private theorem map_path {A : X → X → Prop} {C : Y → Y → Prop} (f : X → Y)
    (e : ∀ {v w}, A v w → Path C (f v) (f w)) {v w} (p : Path A v w) : Path C (f v) (f w) := by
  induction p with
  | refl => exact .refl _
  | edge h => exact e h
  | symm _ ih => exact .symm ih
  | trans _ _ a b => exact .trans a b

variable (L : I ⊕ B → I ⊕ B → Prop) (R : B ⊕ N → B ⊕ N → Prop)
private abbrev Classes := Quotient (connected (Compressed L R))
private noncomputable def leftClass (x : I⊕B) : Option (Classes L R) :=
  open Classical in if h : ∃ b : B, Path L x (.inr b) then
    some (Quotient.mk _ (.inl h.choose)) else none

private theorem reaches_class {x : I⊕B} {b : B} (h : Path L x (.inr b)) :
    leftClass L R x=some (Quotient.mk _ (.inl b)) := by
  classical
  have present : ∃ c : B, Path L x (.inr c) := ⟨b,h⟩
  rw [leftClass,dif_pos present]
  apply congrArg some
  exact Quotient.sound (Path.edge (Compressed.prefixPath (.trans (.symm present.choose_spec) h)))

private theorem left_agrees {x y} (h : Path L x y) : leftClass L R x=leftClass L R y := by
  classical
  by_cases ex : ∃ b : B, Path L x (.inr b)
  · obtain ⟨b,p⟩ := ex
    exact (reaches_class L R p).trans (reaches_class L R (.trans (.symm h) p)).symm
  · have no : ¬∃ b : B, Path L y (.inr b) := fun ⟨b,p⟩ => ex ⟨b,.trans h p⟩
    simp only [leftClass,dif_neg ex,dif_neg no]

private noncomputable def wholeClass : Whole I B N → Option (Classes L R)
  | .inl i => leftClass L R (.inl i)
  | .inr v => some (Quotient.mk _ v)

private theorem left_value (x : I⊕B) : wholeClass L R (leftVertex x)=leftClass L R x := by
  cases x with
  | inl => rfl
  | inr b => exact (reaches_class L R (Path.refl (Sum.inr b : I⊕B))).symm

/-- Paths in the entire physical graph induce precisely the paths in the
compressed graph, including when the discarded part has closed cycles
disjoint from the cut. -/
theorem compress_iff (x y : B⊕N) :
    Path (Glued L R) (.inr x) (.inr y) ↔ Path (Compressed L R) x y := by
  constructor
  · intro h
    have consistent {u v} (p : Path (Glued L R) u v) : wholeClass L R u=wholeClass L R v := by
      induction p with
      | refl => rfl
      | edge e => cases e with
        | left le => rw [left_value,left_value]; exact left_agrees L R (.edge le)
        | right re => exact congrArg some (Quotient.sound (Path.edge (Compressed.right re)))
      | symm _ ih => exact ih.symm
      | trans _ _ a b => exact a.trans b
    exact Quotient.exact (Option.some.inj (consistent h))
  · apply map_path (Sum.inr : B⊕N → Whole I B N)
    intro a b edge
    cases edge with
    | right e => exact .edge (.right e)
    | prefixPath p => exact map_path leftVertex (fun e => .edge (Glued.left e)) p
end ParityTunneling.Separator
