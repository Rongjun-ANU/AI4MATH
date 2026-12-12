import HomologicalSnark.VertexPotential

/-! Connectivity after removing any two labels and the exact support of a bad coordinate facet.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

theorem three_exit_aux (large : 6 ≤ Fintype.card V) (no : ∀ S, ¬ InternalTight H S)
    (A : Finset V) (pos : 0 < A.card) (outside : 3 ≤ Aᶜ.card) :
    3 ≤ (H.cut A).card := by
  by_contra! few
  rcases Nat.even_or_odd A.card with even | odd
  · have choose : ∃ v ∉ A, ((H.cut A).filter fun e => ¬ H.Incident v e).card ≤ 1 := by
      by_cases h : (H.cut A).Nonempty
      · obtain ⟨e,he⟩ := h
        have existsEnd : ∃ v ∉ A, H.Incident v e := by
          rcases (H.mem_cut _ _).mp he with ⟨l,r⟩|⟨l,r⟩
          · exact ⟨_,r,.inr rfl⟩
          · exact ⟨_,l,.inl rfl⟩
        obtain ⟨v,hv,hit⟩ := existsEnd
        refine ⟨v,hv,?_⟩
        have strict := Finset.card_lt_card (Finset.filter_ssubset.mpr
          (show ∃ d ∈ H.cut A, ¬ ¬ H.Incident v d from ⟨e,he,not_not.mpr hit⟩))
        omega
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < Aᶜ.card by omega)
      exact ⟨v,Finset.mem_compl.mp hv,by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩
    obtain ⟨v,hv,h⟩ := choose
    let T := insert v A
    have eq : T.card = A.card + 1 := Finset.card_insert_of_notMem hv
    have c := Finset.card_add_card_compl T
    have a := Finset.card_add_card_compl A
    obtain ⟨k,hk⟩ := even
    apply no T
    refine ⟨⟨k,by omega⟩,by omega,by omega,fun M => ?_⟩
    obtain ⟨e,_,uniq⟩ := M.property v
    have sub : M.val ∩ H.cut T ⊆ insert e ((H.cut A).filter fun d => ¬ H.Incident v d) := by
      intro d hd
      obtain ⟨mem,hit⟩ := Finset.mem_inter.mp hd
      rw [Finset.mem_insert,Finset.mem_filter]
      by_cases eq : H.Incident v d
      · exact .inl (uniq _ ⟨mem,eq⟩)
      right
      refine ⟨?_,eq⟩
      simp only [mem_cut,Crosses,T,Finset.mem_insert] at hit ⊢
      unfold Incident at eq
      grind
    have b := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    obtain ⟨i,hi⟩ := matching_cut_size H M T
    rw [onCut_iff,cut_number,Nat.cast_eq_one]
    omega
  · by_cases one : A.card = 1
    · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp one
      have eq : H.cut {v} = Finset.univ.filter (H.Incident v) := by
        ext e
        have := H.loopless e
        simp only [mem_cut,Crosses,Finset.mem_singleton,Finset.mem_filter,Finset.mem_univ,
          true_and,Incident]
        grind
      rw [eq] at few
      exact not_lt_of_ge (vertex_degree_ge_three H (by omega) no _) few
    apply no A
    refine ⟨odd,by omega,by omega,fun M => ?_⟩
    have b := Finset.card_le_card (show M.val ∩ H.cut A ⊆ H.cut A from Finset.inter_subset_right)
    obtain ⟨i,hi⟩ := matching_cut_size H M A
    obtain ⟨k,hk⟩ := odd
    rw [onCut_iff,cut_number,Nat.cast_eq_one]
    omega

theorem resilient (large : 6 ≤ Fintype.card V) (no : ∀ S, ¬ InternalTight H S)
    (e d : E) (P : V → Prop) (pres : ∀ a, a ≠ e → a ≠ d → (P (H.left a) ↔ P (H.right a)))
    (v w : V) (hv : P v) : P w := by
  by_contra hw
  let A := Finset.univ.filter P
  have pos := Finset.card_pos.mpr (show A.Nonempty from ⟨v,by simp [A,hv]⟩)
  have out := Finset.card_pos.mpr (show Aᶜ.Nonempty from ⟨w,by simp [A,hw]⟩)
  have ge : 3 ≤ (H.cut A).card := by
    by_cases h : 3 ≤ Aᶜ.card
    · exact three_exit_aux H large no A pos h
    have := Finset.card_add_card_compl A
    simpa using three_exit_aux H large no Aᶜ out (by rw [compl_compl]; omega)
  have sub : H.cut A ⊆ {e,d} := by
    intro a ha
    by_contra miss
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
    have eq := pres a miss.1 miss.2
    simp only [mem_cut,Crosses,A,Finset.mem_filter,Finset.mem_univ,true_and] at ha
    tauto
  have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le e {d})
  rw [Finset.card_singleton] at bound
  omega

theorem brick_joined [Nonempty E] (large : 6 ≤ Fintype.card V)
    (no : ∀ S, ¬ InternalTight H S) : Joined H := by
  obtain ⟨e⟩ := ‹Nonempty E›
  exact fun P pres => resilient H large no e e P (fun a _ _ => pres a)

/-- If the two labels always occur together, their coordinate difference is a
vertex potential. Removing both leaves a bipartite graph. -/
theorem single_drop (fail : Failure H) (large : 6 ≤ Fintype.card V)
    (no : ∀ S, ¬ InternalTight H S) {e} (coord : Coordinate H e) :
    ∀ d, d ≠ e → d ∈ allowed H e := by
  letI := fail.edges
  intro d ne
  by_contra miss
  have off (x) (mem : x ∈ realSpace H) (hz : x e = 0) : x d = 0 :=
    (projection_of_face H coord mem hz).1 d miss
  obtain ⟨M,hit⟩ := fail.covered d
  have both : e ∈ M.val := by
    by_contra he
    exact miss ((allowed_iff H).mpr ⟨M,he,hit⟩)
  let L : (E → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj d : (E → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj e
  have zero (x) (deg : ∀ v, H.degree x v = 0) : L x = 0 := by
    have y := (realSpace H).sub_mem (brick_direction H fail.even fail.covered no x deg)
      ((realSpace H).smul_mem (x e) (Submodule.subset_span (Set.mem_range_self M)))
    have eq := off _ y (by simp [indicator,both])
    simpa [L,indicator,hit] using eq
  obtain ⟨f,hf⟩ := vertex_potential H L zero
  have opp (a) (ae : a ≠ e) (ad : a ≠ d) : f (H.left a) + f (H.right a) = 0 := by
    rw [hf]
    simp [L,Pi.single_apply,ae.symm,ad.symm]
  have nz : ∃ v, f v ≠ 0 := by
    by_contra! h
    have eq := hf d
    simp [L,h,Pi.single_apply,ne.symm] at eq
  obtain ⟨v,hv⟩ := nz
  have nonzero (w) : f w ≠ 0 :=
    resilient H large no e d (fun t => f t ≠ 0)
      (fun a ae ad => by have := opp a ae ad; dsimp; constructor <;> intro h <;> intro z <;> apply h <;> linarith) v w hv
  let g (w) : ℤ := if 0 < f w then 1 else -1
  letI : Nonempty V := ⟨v⟩
  apply (coordinate_descent H fail coord).2.fails
  apply saturated_of_degree _ (deletion_covered H e)
  apply degree_of_sign _ (f:=g) (by intro w; unfold g; split <;> simp)
  intro a
  have o := opp a.val (fun t => dropped H e ((congrArg (fun q => q ∈ allowed H e) t).mp a.property)) (fun t => miss (by rw [← t]; exact a.property))
  have n := nonzero (H.left a.val)
  change g (H.left a.val) + g (H.right a.val) = 0
  unfold g
  split_ifs <;> first | norm_num; done | exfalso; apply n; linarith

theorem deletion_joined (fail : Failure H) (large : 6 ≤ Fintype.card V)
    (no : ∀ S, ¬ InternalTight H S) {e} (coord : Coordinate H e) :
    Joined (deletion H e) := by
  intro P pres
  exact resilient H large no e e P fun a ne _ => pres ⟨a,single_drop H fail large no coord a ne⟩

end HomologicalSnark.ActiveEdmonds
end
