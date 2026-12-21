/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutEuler
import JFlat.ClosedEquality

/-! Reindex the actual coloring sum by restriction to the identical
regular locus. The quotient comparison also covers non-polynomial
formal data, for which the definition of quotient defaults to zero. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut
noncomputable section
open Set Topology Rays Radial Roots Interface

variable {S T : Sheet}

def Agrees (S T : Sheet) (f : Components S.regular → ℕ) (g : Components T.regular → ℕ) :=
  ∀ x y, ∀ hx : x ∈ S.regular, ∀ hy : y ∈ T.regular,
    x = y → f (atom hx) = g (atom hy)

theorem correspondence (q : S.regular = T.regular)
    (h : ∀ f g, Agrees S T f g → (S.accept f ↔ T.accept g)) :
    ∃ e : S.Color ≃ T.Color, ∀ F, Agrees S T F.val (e F).val := by
  let a := Equiv.cast (congrArg (fun u : Set XYZ => Components u → ℕ) q)
  have r (f : Components S.regular → ℕ) : Agrees S T f (a f) := by
    suffices ∀ (U V : Set XYZ) (m : U = V) (F : Components U → ℕ),
        ∀ x y, ∀ hx : x ∈ U, ∀ hy : y ∈ V, x = y → F (atom hx) =
          Equiv.cast (congrArg (fun u : Set XYZ => Components u → ℕ) m) F (atom hy) from
      this _ _ q f
    rintro U _ rfl F x _ hx hy rfl
    rfl
  exact ⟨a.subtypeEquiv (fun f => h _ _ (r f)),fun F => r F.val⟩

structure Same (S T : Sheet) : Prop where
  support : S.support = T.support
  regular : S.regular = T.regular
  dots : S.dots.map Subtype.val = T.dots.map Subtype.val
  colors : ∃ e : S.Color ≃ T.Color, ∀ f,
    Agrees S T f.val (e f).val ∧ (∀ k < 3, S.chi f k = T.chi (e f) k) ∧
    S.dots.map (fun x => f.val (atom x.property)) =
      T.dots.map (fun x => (e f).val (atom x.property))

theorem same (C : Cut) : Same C.left C.right := by
  obtain ⟨e,h⟩ := correspondence (S:=C.left) (T:=C.right) C.regular
    (fun _ _ h => Together.accept (C:=C) h)
  refine ⟨C.support,C.regular,C.dots,e,fun f => ⟨h f,?_,?_⟩⟩
  · have t := Together.term (C:=C) (F:=f) (G:=e f) (h f)
    intro k hk
    interval_cases k
    · exact congrArg Term.c0 t
    · exact congrArg Term.c1 t
    · exact congrArg Term.c2 t
  · have t := Together.term (C:=C) (F:=f) (G:=e f) (h f)
    exact (Stack.sites_read C.A C.E C.l C.e C.y f).trans
      ((congrArg (fun u : Term => u.dots.flatMap fun z => List.replicate z.2 z.1) t).trans
        (Stack.sites_read C.D C.B C.d C.r C.x (e f)).symm)

theorem Same.fraction (h : Same S T) : Sheet.KR.rational S = Sheet.KR.rational T := by
  obtain ⟨e,u⟩ := h.colors
  apply Sheet.fraction_congr e
  intro f
  obtain ⟨_,k,v⟩ := u f
  exact ⟨k 0 (by decide),k 1 (by decide),k 2 (by decide),List.Perm.of_eq v⟩

theorem Same.formula (h : Same S T) (a : Sheet.KR.ClosedFormula S) : Sheet.KR.ClosedFormula T := by
  obtain ⟨e,u⟩ := h.colors
  obtain ⟨r,p,b⟩ := a
  refine ⟨?_,p,h.fraction.symm.trans b⟩
  intro g
  obtain ⟨f,rfl⟩ := e.surjective g
  have k := (u f).2.1
  rw [← k 0 (by decide),← k 1 (by decide),← k 2 (by decide)]
  exact r f

theorem Same.scalar (h : Same S T) : S.ordinary = T.ordinary :=
  Sheet.scalar_congr h.fraction

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut
