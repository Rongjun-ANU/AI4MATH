/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.OrdinaryValue

/-! Translate polynomials in the three elementary symmetric functions
to lists of monomials over the binary field. No degree bound is needed. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR
noncomputable section
open MvPolynomial

abbrev Elementary := MvPolynomial (Fin 3) F

def elem (i : Fin 3) := if i = 0 then e₁ else if i = 1 then e₂ else e₃
def insertElems : Elementary →+* R := eval₂Hom C elem

def bump (i : Fin 3) (a : Vertex) : Vertex :=
  if i = 0 then (a.1+1,a.2) else if i = 1 then (a.1,a.2.1+1,a.2.2)
  else (a.1,a.2.1,a.2.2+1)

theorem bump_sum (i : Fin 3) (q : List Vertex) :
    expansion (q.map (bump i)) = expansion q * elem i := by
  induction q with
  | nil => simp [expansion]
  | cons a q ih =>
    unfold expansion at *
    simp only [List.map_cons,List.sum_cons,add_mul,ih]
    apply congrArg (· + _)
    fin_cases i <;> simp [bump,elem,pow_succ] <;> ring

theorem express (P : Elementary) : ∃ q : List Vertex, insertElems P = expansion q := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : c = 0 ∨ c = 1 := by revert c; decide
    rcases h with rfl | rfl
    · exact ⟨[],by simp [expansion]⟩
    · exact ⟨[(0,0,0)],by simp [expansion]⟩
  | add f g ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a ++ b,by rw [map_add,ha,hb]; simp [expansion]⟩
  | mul_X f i ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨a.map (bump i),by rw [map_mul,ha,bump_sum]; simp [insertElems]⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sheet.KR
