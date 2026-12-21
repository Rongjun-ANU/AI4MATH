/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Specialize

namespace JFlat.Disk
noncomputable section
open Module Submodule

variable {A : Boundary} {n : ℕ}

/-- Every ordinary class with a homogeneous representative, and all
linear combinations of these classes in the given degree. -/
def piece (X : Character A) (d : ℤ) : Submodule F A.State :=
  span F {v | ∃ (x : A.Free) (a : Column), X.represents x a ∧ a.degree = d ∧
    v = A.classOf x}

def selected (A : Boundary) (s : Fin n → A.Free) (c : Fin n → Column) (d : ℤ) :
    Submodule F A.State :=
  span F {v | ∃ j, (c j).degree = d ∧ v = A.classOf (s j)}

theorem incompatible {X : Character A} {x y : A.Free} {a b : Column}
    (hx : X.represents x a) (hy : X.represents y b) (ne : a.degree + b.degree ≠ 0) :
    A.testing y (A.classOf x) = 0 := by
  obtain ⟨q,h,_,zero⟩ := X.polynomial hx hy
  rw [zero,constant_term h,ite_eq_right ne]

/-- Projection onto matching basis degrees preserves all tests of the
opposite degree and kills the others. Thus saturation controls arbitrary
homogeneous representatives, even if the selected family omitted them. -/
theorem piece_eq {X : Character A} {s : Fin n → A.Free} {c : Fin n → Column}
    (reps : ∀ i, X.represents (s i) (c i))
    (onto : Function.Surjective (A.sample s)) (sep : Function.Injective (A.probes s))
    (d : ℤ) : piece X d = selected A s c d := by
  let V := selected A s c d
  let m (i : Fin n) : V := if h : (c i).degree = d then
    ⟨A.classOf (s i),subset_span ⟨i,h,rfl⟩⟩ else 0
  let P := (Pi.basisFun F (Fin n)).constr F m
  have Pbasis (i : Fin n) : V.subtype (P ((Pi.basisFun F (Fin n)) i)) =
      if (c i).degree = d then A.classOf (s i) else 0 := by
    unfold P
    rw [Basis.constr_basis]
    by_cases h : (c i).degree = d <;> simp [m,h]
  have key (i : Fin n) :
      (A.testing (s i)).comp (V.subtype.comp P) =
      if d + (c i).degree = 0 then (A.testing (s i)).comp (A.sample s) else 0 := by
    apply (Pi.basisFun F (Fin n)).ext
    intro j
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Pbasis]
    by_cases h : d + (c i).degree = 0
    · rw [ite_eq_left h,LinearMap.comp_apply,A.sample_apply]
      split
      · rfl
      · rw [map_zero,incompatible (reps j) (reps i) (by omega)]
    · rw [ite_eq_right h,LinearMap.zero_apply]
      split
      · exact incompatible (reps j) (reps i) (by omega)
      · exact map_zero _
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨x,a,hx,deg,rfl⟩
    obtain ⟨v,hv⟩ := onto (A.classOf x)
    have e : V.subtype (P v) = A.classOf x := by
      apply sep
      funext i
      change ((A.testing (s i)).comp (V.subtype.comp P)) v = A.testing (s i) (A.classOf x)
      rw [key]
      split
      · rw [LinearMap.comp_apply,hv]
      · rw [LinearMap.zero_apply,incompatible hx (reps i) (by omega)]
    rw [← e]
    exact (P v).property
  · apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact subset_span ⟨_,_,reps i,hi,rfl⟩

end
end JFlat.Disk
