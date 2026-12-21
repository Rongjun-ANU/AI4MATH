/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Linear

/-! The degree-one kernel and the pairing radical of the larger list.
The rank of the incoming columns is measured after taking the pairing
quotient. The smaller list gives a different quotient of dimension one. -/
namespace JFlat.Disk.W4Index
open Module Submodule

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {K N R : Submodule F V} {r : V}

/-- A family detected by linear tests that vanish on the radical is
independent in the pairing quotient. -/
theorem independent_mod_radical {ι : Type} {c : ι → V} (observe : V →ₗ[F] W)
    (kill : R ≤ LinearMap.ker observe) (indep : LinearIndependent F (observe ∘ c)) :
    LinearIndependent F (fun i => R.mkQ (c i)) := by
  apply LinearIndependent.of_comp (R.liftQ observe kill)
  exact indep

/-- Any two nonzero elements of a binary line are equal. -/
theorem binary_line_eq (dim : finrank F V = 1) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    x = y := by
  obtain ⟨a,e⟩ := (finrank_eq_one_iff_of_ne_zero' y hy).mp dim x
  have two : ∀ t : F, t = 0 ∨ t = 1 := by decide
  rcases two a with rfl|rfl
  · rw [zero_smul] at e
    exact (hx e.symm).elim
  rw [one_smul] at e
  exact e.symm

variable [FiniteDimensional F V]

/-- For the full lists as well as individual degrees, disjointness and
equal dimensions make the smaller list map isomorphically to the quotient. -/
theorem pairing_quotient (faithful : Disjoint N R)
    (dims : finrank F N = finrank F (V ⧸ R)) :
    Function.Bijective (R.mkQ.domRestrict N) := by
  have inj : Function.Injective (R.mkQ.domRestrict N) := by
    rw [LinearMap.injective_domRestrict_iff,Submodule.ker_mkQ]
    exact faithful
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj⟩

/-- Vanishing of the consecutive composition places the columns in the
kernel. Full observed rank then gives both equality and disjointness. -/
theorem incoming_spans {n : ℕ} {c : Fin n → V}
    (dimK : finrank F K = n) (vanish : ∀ i, c i ∈ K)
    (indep : LinearIndependent F (fun i => R.mkQ (c i))) :
    span F (Set.range c) = K ∧ Disjoint K R := by
  have li : LinearIndependent F c := LinearIndependent.of_comp R.mkQ indep
  have inc : span F (Set.range c) ≤ K := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact vanish i
  have eq := Submodule.eq_of_le_of_finrank_eq inc (by
    rw [finrank_span_eq_card li,Fintype.card_fin,dimK])
  refine ⟨eq,?_⟩
  have rank : finrank F (K.map R.mkQ) = n := by
    rw [← eq,Submodule.map_span,← Set.range_comp]
    exact (finrank_span_eq_card indep).trans (Fintype.card_fin n)
  have sep := Submodule.disjoint_ker_of_finrank_le (L:=K) R.mkQ (dimK.trans rank.symm).le
  rwa [Submodule.ker_mkQ] at sep

/-- The two quotients tell apart the kernel direction and the radical
direction. Here K is the outgoing kernel, N the smaller span and R the radical. -/
structure KernelComparison (K N R : Submodule F V) (r : V) (c : Fin 4 → V) : Prop where
  span_eq : span F (Set.range c) = K
  disjoint : Disjoint K R
  radical_not_kernel : r ∉ K
  radical_outside : r ∉ N
  radical_dies : R.mkQ r = 0
  line : R = F ∙ r
  codim : finrank F (V ⧸ N) = 1
  column_outside : ∃ i, c i ∉ N
  witness : ∃ z ∈ K, z ∉ N ∧ z + r ∈ N ∧ R.mkQ z ≠ 0
  survives : ∀ z ∈ K, z ≠ 0 → R.mkQ z ≠ 0
  quotient : ∀ z ∈ K, z ∉ N → z + r ∈ N ∧ N.mkQ z = N.mkQ r ∧ R.mkQ z ≠ R.mkQ r
  bijective : Function.Bijective (R.mkQ.domRestrict N)

variable {c : Fin 4 → V}

theorem kernel_radical (dimV : finrank F V = 20) (dimN : finrank F N = 19)
    (dimK : finrank F K = 4) (dimKN : finrank F ↥(K ⊓ N) = 3)
    (faithful : Disjoint N R) (hr : r ∈ R) (ne : r ≠ 0)
    (vanish : ∀ i, c i ∈ K) (indep : LinearIndependent F (fun i => R.mkQ (c i))) :
    KernelComparison K N R r c := by
  obtain ⟨eq,sep⟩ := incoming_spans dimK vanish indep
  have outside : r ∉ N := fun m => ne (Submodule.disjoint_def.mp faithful r m hr)
  have dies : R.mkQ r = 0 := (Submodule.Quotient.mk_eq_zero R).mpr hr
  have qr : N.mkQ r ≠ 0 := fun h => outside ((Submodule.Quotient.mk_eq_zero N).mp h)
  have codim : finrank F (V ⧸ N) = 1 := by
    have t := N.finrank_quotient_add_finrank
    omega
  have line : R = F ∙ r := by
    have inc : F ∙ r ≤ R := (span_singleton_le_iff_mem r R).mpr hr
    have low := Submodule.finrank_mono inc
    have high := (N ⊔ R).finrank_le
    have sum := Submodule.finrank_sup_add_finrank_inf_eq N R
    rw [faithful.eq_bot,finrank_bot] at sum
    rw [finrank_span_singleton ne] at low
    exact (Submodule.eq_of_le_of_finrank_eq inc (by rw [finrank_span_singleton ne]; omega)).symm
  have col : ∃ i, c i ∉ N := by
    by_contra! h
    have sub : K ≤ N := by
      rw [← eq]
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact h i
    rw [inf_eq_left.mpr sub,dimK] at dimKN
    contradiction
  have survives : ∀ z ∈ K, z ≠ 0 → R.mkQ z ≠ 0 := by
    intro z hz hn h
    exact hn (Submodule.disjoint_def.mp sep z hz ((Submodule.Quotient.mk_eq_zero R).mp h))
  have compare (z : V) (hz : z ∈ K) (hn : z ∉ N) :
      z + r ∈ N ∧ N.mkQ z = N.mkQ r ∧ R.mkQ z ≠ R.mkQ r := by
    have qz : N.mkQ z ≠ 0 := fun e => hn ((Submodule.Quotient.mk_eq_zero N).mp e)
    have same := binary_line_eq codim qz qr
    have nz : z ≠ 0 := fun e => hn (e.symm ▸ N.zero_mem)
    refine ⟨(Submodule.Quotient.mk_eq_zero N).mp ?_,same,by rw [dies]; exact survives z hz nz⟩
    change N.mkQ (z + r) = 0
    rw [map_add,same,← one_smul F (N.mkQ r),← add_smul,show (1:F) + 1 = 0 by decide,zero_smul]
  refine ⟨eq,sep,fun k => ne (Submodule.disjoint_def.mp sep r k hr),outside,dies,line,
    codim,col,?_,survives,compare,pairing_quotient faithful ?_⟩
  · obtain ⟨i,h⟩ := col
    have t := compare _ (vanish i) h
    exact ⟨_,vanish i,h,t.1,by rw [← dies]; exact t.2.2⟩
  · have t := R.finrank_quotient_add_finrank
    have d : finrank F R = 1 := by rw [line,finrank_span_singleton ne]
    omega

end JFlat.Disk.W4Index
