/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RationalKR

/-! Permuting colors and dots, with the three Euler counts held fixed,
preserves the full state sum and its ordinary specialization. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sheet
noncomputable section
variable {S T : Sheet}

def hues (S : Sheet) (f : S.Color) := S.dots.map fun x => f.val (atom x.property)

theorem fraction_congr (e : S.Color ≃ T.Color)
    (k : ∀ f, S.chi f 0 = T.chi (e f) 0 ∧ S.chi f 1 = T.chi (e f) 1 ∧
      S.chi f 2 = T.chi (e f) 2 ∧ (S.hues f).Perm (T.hues (e f))) :
    KR.rational S = KR.rational T := by
  let _ := S.enumeration
  let _ := T.enumeration
  apply Fintype.sum_equiv e
  intro f
  obtain ⟨a,b,c,d⟩ := k f
  have u := (d.map KR.var).prod_eq
  simp only [hues,List.map_map,Function.comp_def] at u
  rw [a,b,c,u]

theorem scalar_congr (h : KR.rational S = KR.rational T) : S.ordinary = T.ordinary := by
  have q (p : KR.R) : S.Divides p ↔ T.Divides p := by
    rw [← KR.polynomial_iff,← KR.polynomial_iff,h]
  unfold ordinary
  apply congrArg (MvPolynomial.eval (fun _ => (0:F)))
  by_cases a : ∃ p, S.Divides p
  · obtain ⟨p,l⟩ := a
    rw [quotient_eq l,quotient_eq ((q p).mp l)]
  · have b : ¬∃ p, T.Divides p := fun m => a ⟨_,(q _).mpr m.choose_spec⟩
    simp [quotient,a,b]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sheet
