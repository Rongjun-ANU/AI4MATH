import HomologicalSnark.CoordinateFacet

/-! Lifting all zero-degree directions through a tight cut or a maximal cut.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

def FaceDirections (A : Finset V) := ∀ x : E → ℝ, (∀ v, H.degree x v = 0) →
  H.cutMass x A = 0 → x ∈ faceSpace H A

theorem face_full_tight (full : FullDirections H) {A}
    (tight : ∀ M, M ∈ onCut H A) : FaceDirections H A := by
  intro x deg _
  have sub : realSpace H ≤ faceSpace H A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨N,rfl⟩
    exact Submodule.subset_span ⟨N,tight N,rfl⟩
  exact sub (full _ deg)

theorem face_full_maximal [Nonempty E] (even : Even (Fintype.card V))
    (full : FullDirections H) {A} (a : MaximalCut H A) : FaceDirections H A := by
  intro x deg zero
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨k,hk⟩ := a.odd
  apply in_face H even a hk (H.left e) (full _ deg)
  have eq := cutLevel_on_span H hk (H.left e) (full _ deg)
  change 2 * _ = H.cutMass x _ - H.degree x _ at eq
  rw [deg,zero] at eq
  linarith

theorem face_full_compl {A} (full : FaceDirections H A) : FaceDirections H Aᶜ := by
  intro x deg zero
  unfold faceSpace
  rw [on_comp]
  exact full x deg (by simpa [cutMass] using zero)

theorem project_face {A} {x} (h : x ∈ faceSpace H A) :
    (fun d : Kept H A => x d.val) ∈ realSpace (H.onSide A) := by
  unfold faceSpace at h
  induction h using Submodule.span_induction with
  | mem _ hp =>
    obtain ⟨M,on,rfl⟩ := hp
    obtain ⟨N,eq⟩ := restrict_perfect H A M on
    exact Submodule.subset_span ⟨N,by funext d; simp [indicator,eq]⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ a b => exact Submodule.add_mem _ a b
  | smul r _ _ a => exact Submodule.smul_mem _ r a

theorem match_ports {A} (cover : ∀ e, ∃ N ∈ onCut H A, e ∈ N.val)
    (x : E → ℝ) (zero : H.cutMass x A = 0) :
    ∃ y ∈ faceSpace H A, (∀ e ∈ H.cut A, y e = x e) ∧ (∀ v, H.degree y v = 0) := by
  choose N on hit using cover
  let y := ∑ e ∈ H.cut A, x e • H.indicator (N e)
  refine ⟨y,Submodule.sum_mem _ (fun e _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨N e,on e,rfl⟩)),?_,?_⟩
  · intro e he
    rw [show y e = ∑ d ∈ H.cut A, x d * H.indicator (N d) e by
      simp [y,Finset.sum_apply],Finset.sum_eq_single_of_mem e he]
    · simp [indicator,hit]
    intro d hd diff
    obtain ⟨p,_,uniq⟩ := (one_port H _ _).mp (on d)
    have miss : e ∉ (N d).val := fun h => diff ((uniq d ⟨hit d,(H.mem_cut _ _).mp hd⟩).trans
      (uniq e ⟨h,(H.mem_cut _ _).mp he⟩).symm)
    simp [indicator,miss]
  · intro v
    change degrees H y v = 0
    have atV (d) : degrees H (H.indicator (N d)) v = 1 := H.degree_indicator _ _
    simpa [y,map_sum,Finset.sum_apply,atV,cutMass] using
      (show degrees H y v = H.cutMass x A by simp [y,map_sum,Finset.sum_apply,atV,cutMass]).trans zero

theorem shore_directions {A} (cover : ∀ e, ∃ N ∈ onCut H A, e ∈ N.val)
    (full : FaceDirections H A) : FullDirections (H.onSide A) := by
  intro z deg
  let x (e : E) := if h : H.left e ∈ A ∨ H.right e ∈ A then z ⟨e,h⟩ else 0
  have eq : (fun e : Kept H A => x e.val) = z := by
    funext e
    simp [x,e.property]
  have zero := H.onSide_degree_none A x
  rw [eq,deg] at zero
  obtain ⟨y,mem,ports,dy⟩ := match_ports H cover x zero.symm
  let u (e : E) := if H.left e ∈ A ∨ H.right e ∈ A then x e - y e else 0
  have res : (fun e : Kept H A => u e.val) = z - (fun e : Kept H A => y e.val) := by
    rw [← eq]; funext e; simp only [u,if_pos e.property,Pi.sub_apply]
  have vanish (e) (hc : H.Crosses A e) : u e = 0 := by
    simp [u,ports e ((H.mem_cut _ _).mpr hc)]
  have du (v) : H.degree u v = 0 := by
    by_cases hv : v ∈ A
    · let w : ↥A := ⟨v,hv⟩
      have a := H.onSide_degree_some A u w
      rw [res] at a
      have dy' : degrees (H.onSide A) (fun e => y e.val) (some w) = 0 :=
        (H.onSide_degree_some A y w).trans (dy _)
      change degrees (H.onSide A) _ (some w) = _ at a
      rw [map_sub,Pi.sub_apply,dy',sub_zero] at a
      exact a.symm.trans (deg _)
    · unfold degree
      apply Finset.sum_eq_zero
      intro e _
      split
      next h =>
        by_cases c : H.Crosses A e
        · exact vanish e c
        have outside : ¬ (H.left e ∈ A ∨ H.right e ∈ A) := by
          unfold Incident at h; unfold Crosses at c; grind
        exact if_neg outside
      · rfl
  have masszero : H.cutMass u A = 0 :=
    Finset.sum_eq_zero fun e h => vanish e ((H.mem_cut _ _).mp h)
  have h := project_face H (full u du masszero)
  rw [res] at h
  simpa only [sub_add_cancel] using (realSpace (H.onSide A)).add_mem h (project_face H mem)

end HomologicalSnark.ActiveEdmonds
end
