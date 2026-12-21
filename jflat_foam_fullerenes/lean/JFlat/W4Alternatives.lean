/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IndexGram
import JFlat.IntegralTests

/-! The two-point argument only needs to bound the test functions of
ordinary generators. There is no need to assume a dual family, a
factorization through a prescribed quotient, or the dimension after a
hypothetical enlargement. -/
namespace JFlat.Disk.W4Index
noncomputable section
open Matrix Integral Submodule Module
variable {t small enlarged : Frame} {z : WResult}
  {K β : Type} [Field K] {H T U : Sq (Fin 180)} (D : Tests K β H)

def Columns (t : Frame) (T : Sq (Fin 180)) : Prop :=
  ∀ i, D.Graded (T.col i) (degree t 0 i)

theorem graded_alternatives (h : Data t z) (cert : W4Certificate z)
    (form : rawGram t z = Tᵀ * H * T) (g : Columns D t T) :
    T.det = 1 ∨ (T.det = Polynomial.X ∧ H.det = 1 ∧
      ((∃ U, Replaced T U first) ∨ (∃ U, Replaced T U last))) := by
  apply Integral.alternatives (by decide : first ≠ last) form (determinants h cert).1
    (null h h.p) (null h h.q)
  intro unit
  exact D.separate unit (by rw [h.dp,h.dq]; decide) (g first) (g last)

theorem negative (i : Fin 180) : i ∈ minusOne t ↔ degree t 0 i = -1 := by
  simp [minusOne,List.mem_finRange]

theorem twenty (h : Data t z) (g : Columns D t T)
    (unit : H.det = 1) (rep : Replaced T U last)
    (Y : Submodule K (β → K)) [FiniteDimensional K Y]
    (gen : ∀ a, D.deg a = -1 → D.observe (D.reduce (D.vec a)) ∈ Y) :
    20 ≤ finrank K Y := by
  have absent : last ∉ minusOne t := fun m => by
    have := (negative last).mp m
    rw [h.dq] at this
    exact (by decide : (5 : ℤ) ≠ -1) this
  have nd : (last :: minusOne t).Nodup :=
    List.nodup_cons.mpr ⟨absent,(List.nodup_finRange 180).filter _⟩
  have gr : ∀ i ∈ last :: minusOne t, D.Graded (U.col i) (-1) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · have a := D.quotient_weight (g last) rep.numerator
      rw [h.dq] at a
      exact a
    · have ne : i ≠ last := fun e => absent (e ▸ m)
      have a := g i
      rw [rep.unchanged ne,(negative i).mp m] at a
      exact a
  have bound := D.count rep.unit unit Y gen _ nd gr
  rw [List.length_cons,h.count] at bound
  exact bound

/-- The ambient spaces for the two evaluations may contain many
representatives of one ordinary class. The transfer condition concerns
only the chosen words, tested against the full degree-one family. -/
structure TwoPoint (D : Tests K β H) (V α : Type) [AddCommGroup V] [Module K V] where
  dual : V ≃ₗ[K] Module.Dual K V
  even : Submodule K V
  neg : Submodule K V
  low : Submodule K V
  x : α → V
  y : α → V
  atX : V →ₗ[K] (β → K)
  atY : V →ₗ[K] (β → K)
  ambient : finrank K V = 180
  evens : finrank K even = 120
  separate : Disjoint even neg
  orth : neg.map dual.toLinearMap ≤ (even ⊔ neg).dualAnnihilator
  sampled : span K (Set.range x) ≤ neg
  nx : finrank K (span K (Set.range x)) = 30
  ny : finrank K (span K (Set.range y)) = 29
  small : finrank K low = 10
  sub : low ≤ span K (Set.range y)
  vanish : low ≤ LinearMap.ker atY
  transfer : ∀ i, atX (x i) = atY (y i)
  generators : ∀ a, D.deg a = -1 → D.observe (D.reduce (D.vec a)) ∈ neg.map atX

variable {V α : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem upper (P : TwoPoint D V α) : finrank K (P.neg.map P.atX) ≤ 19 :=
  arbitrary_testers P.dual P.even P.neg P.low P.x P.y P.atX P.atY P.ambient P.evens
    P.separate P.orth P.sampled P.nx P.ny P.small P.sub P.vanish P.transfer

theorem exhaust (h : Data t z) (cert : W4Certificate z)
    (form : rawGram t z = Tᵀ * H * T) (g : Columns D t T) (P : TwoPoint D V α) :
    T.det = 1 ∨ (T.det = Polynomial.X ∧ H.det = 1 ∧ ∃ U, Replaced T U first) := by
  rcases graded_alternatives D h cert form g with a|⟨b,c,left|right⟩
  · exact .inl a
  · exact .inr ⟨b,c,left⟩
  obtain ⟨U,rep⟩ := right
  have bad := twenty D h g c rep _ P.generators
  have limit := upper D P
  omega

end
end JFlat.Disk.W4Index
