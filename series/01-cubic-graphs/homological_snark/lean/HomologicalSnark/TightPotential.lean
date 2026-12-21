import HomologicalSnark.SingleDeletion

/-! A tight contraction with an unsaturated side forces a bipartite opposite shore.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

theorem span_eq_tight {A} (tight : ∀ M, M ∈ onCut H A) {x} (mem : x ∈ realSpace H) (v) :
    mass H A x = degrees H x v := by
  unfold realSpace at mem
  induction mem using Submodule.span_induction with
  | mem _ hp =>
    obtain ⟨M,rfl⟩ := hp
    exact ((onCut_iff H _ _).mp (tight M)).trans (H.degree_indicator M v).symm
  | zero => simp
  | add _ _ _ _ a b => simp [a,b]
  | smul r _ _ h => simp [h]

theorem span_in_tight {A} (tight : ∀ M, M ∈ onCut H A) :
    realSpace H ≤ faceSpace H A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨M,rfl⟩
  exact Submodule.subset_span ⟨M,tight M,rfl⟩

structure Polar (A : Finset V) (s : V → ℤ) : Prop where
  unit : ∀ v, s v = 1 ∨ s v = -1
  inside : ∀ e, H.left e ∈ A → H.right e ∈ A → s (H.left e) + s (H.right e) = 0
  left : ∀ e, H.left e ∈ A → H.right e ∉ A → s (H.left e) = 1
  right : ∀ e, H.left e ∉ A → H.right e ∈ A → s (H.right e) = 1

theorem Polar.bipartite {H : LooplessGraph V E} {A} {s} (p : Polar H A s)
    (cover : ∀ e, ∃ N ∈ onCut H A, e ∈ N.val) : Saturated (H.onSide A) := by
  let g : Option ↥A → ℤ := fun w => w.elim (-1) fun v => s v.val
  apply saturated_of_degree _ (covered_side H cover)
  apply degree_of_sign _ (f:=g)
  · rintro (_|v)
    · exact Or.inr rfl
    · exact p.unit _
  rintro ⟨e,he⟩
  change g (sideMap A (H.left e)) + g (sideMap A (H.right e)) = 0
  by_cases l : H.left e ∈ A <;> by_cases r : H.right e ∈ A
  · simpa [sideMap,l,r,g] using p.inside e l r
  · simp [sideMap,l,r,g,p.left e l r]
  · simp [sideMap,l,r,g,p.right e l r]
  · exact False.elim (he.elim l r)

theorem polar_complement (fail : Failure H) (conn : Joined H) (full : FullDirections H)
    {A} (tight : InternalTight H A) (bad : Failure (H.onSide A)) :
    ∃ s, Polar H Aᶜ s := by
  obtain ⟨_,a,b,all⟩ := tight
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨f,col⟩ := vertex_potential H (mass H A) (fun x deg =>
    (span_eq_tight H all (full _ deg) v).trans (deg v))
  simp_rw [mass_unit] at col
  let g (w) := if w ∈ A then f w else 0
  let t := ∑ w, g w
  have port (e) (hc : H.Crosses A e) : g (H.left e) + g (H.right e) = t := by
    obtain ⟨M,he⟩ := fail.covered e
    have sum := weighted_degree H (H.indicator M) g
    simp only [degree_indicator,one_mul] at sum
    unfold t
    rw [sum,Finset.sum_eq_single e]
    · simp [indicator,he]
    · intro d _ ne
      by_cases hd : d ∈ M.val
      · have miss : ¬ H.Crosses A d := by
          intro h
          obtain ⟨z,_,uniq⟩ := (one_port H _ _).mp (all M)
          exact ne ((uniq d ⟨hd,h⟩).trans (uniq e ⟨he,hc⟩).symm)
        have zero := col d
        rw [if_neg miss] at zero
        by_cases l : H.left d ∈ A <;> by_cases r : H.right d ∈ A
        · simp [g,l,r,zero]
        · exact False.elim (miss (.inl ⟨l,r⟩))
        · exact False.elim (miss (.inr ⟨l,r⟩))
        · simp [g,l,r]
      · simp [indicator,hd]
    · simp
  let k : Option ↥A → ℝ := fun w => w.elim (-t) fun u => f u.val
  have opp (d : Kept H A) : k ((H.onSide A).left d) + k ((H.onSide A).right d) = 0 := by
    obtain ⟨e,he⟩ := d
    change k (sideMap A (H.left e)) + k (sideMap A (H.right e)) = 0
    by_cases l : H.left e ∈ A <;> by_cases r : H.right e ∈ A
    · simpa [k,sideMap,l,r,Crosses] using col e
    · have h := port e (.inl ⟨l,r⟩)
      simp [g,k,sideMap,l,r] at h ⊢
      linarith
    · have h := port e (.inr ⟨l,r⟩)
      simp [g,k,sideMap,l,r] at h ⊢
      linarith
    · exact False.elim (he.elim l r)
  have nz := no_sign _ bad (conn.side A (Finset.card_pos.mp (by omega))) opp
  have inside (w) (hw : w ∈ A) : f w = 0 := nz (some ⟨w,hw⟩)
  have lport (e) (l : H.left e ∉ A) (r : H.right e ∈ A) : f (H.left e) = 1 := by
    simpa [inside _ r,Crosses,l,r] using col e
  have rport (e) (l : H.left e ∈ A) (r : H.right e ∉ A) : f (H.right e) = 1 := by
    simpa [inside _ l,Crosses,l,r] using col e
  have outer (e) (l : H.left e ∉ A) (r : H.right e ∉ A) : f (H.left e) + f (H.right e) = 0 := by
    simpa [Crosses,l,r] using col e
  have signs (w) (hw : w ∉ A) : f w = 1 ∨ f w = -1 := by
    let P (u) := u ∈ A ∨ f u = 1 ∨ f u = -1
    refine (conn P (fun e => ?_) v w (.inl hv)).resolve_left hw
    unfold P
    by_cases l : H.left e ∈ A <;> by_cases r : H.right e ∈ A
    · simp [l,r]
    · simp [l,r,rport e l r]
    · simp [l,r,lport e l r]
    · rw [eq_neg_of_add_eq_zero_left (outer e l r)]
      simp [l,r,neg_eq_iff_eq_neg,or_comm]
  let s (w) : ℤ := if f w = 1 then 1 else -1
  refine ⟨s,fun w => by simp only [s]; split <;> simp,?_,?_,?_⟩
  · simp only [Finset.mem_compl]
    intro e l r
    have := outer e l r
    rcases signs _ l with f1|f1 <;> rcases signs _ r with f2|f2 <;>
      first | norm_num [s,f1,f2]; done | linarith
  · simp only [Finset.mem_compl,not_not]
    exact fun e l r => by simp [s,lport e l r]
  · simp only [Finset.mem_compl,not_not]
    exact fun e l r => by simp [s,rport e l r]

end HomologicalSnark.ActiveEdmonds
end
