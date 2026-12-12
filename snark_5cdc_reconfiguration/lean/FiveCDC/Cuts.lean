-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Graph
namespace FiveCDC.Graph
variable {V E : Type} {L : Stars V E} {v : V}

def Cross (L : Stars V E) (b : V → Bool) (e : E) :=
  ∃ u w, hit L u e ∧ hit L w e ∧ b u ≠ b w

-- A graph remains connected upon deletion of any two edges (possibly equal).
def Strong (L : Stars V E) := ∀ (b : V → Bool) (e f : E),
  (∀ d, Cross L b d → d = e ∨ d = f) → ∀ u w, b u = b w

noncomputable def retract (v : V) (b : New v → Bool) (w : V) : Bool := by
  classical
  exact if h : w = v then b (.inr 0) else b (.inl ⟨w,h⟩)

theorem endpoint {b : New v → Bool} {w : V} {e : E} (h : hit L w e) :
    ∃ u, hit (trunc L v) u (.inl e) ∧
      (b u = retract v b w ∨ (∃ i, u = .inr i ∧ w = v ∧ L v i = e)) := by
  classical
  by_cases t : w = v
  · subst w
    obtain ⟨i,rfl⟩ := h
    exact ⟨.inr i,incidence_fresh.mpr rfl,.inr ⟨i,rfl,rfl,rfl⟩⟩
  exact ⟨.inl ⟨w,t⟩,incidence_old.mpr h,.inl (by simp [retract,t])⟩

theorem retract_cross {b : New v → Bool} {e : E}
    (g : ∀ i, L v i = e → b (.inr i) = b (.inr 0))
    (h : Cross L (retract v b) e) : Cross (trunc L v) b (.inl e) := by
  have lift (u : V) (hu : hit L u e) : ∃ z, hit (trunc L v) z (.inl e) ∧
      b z = retract v b u := by
    obtain ⟨z,hz,eq|⟨i,rfl,rfl,hi⟩⟩ := endpoint (b := b) hu
    · exact ⟨z,hz,eq⟩
    exact ⟨_,hz,by simpa [retract] using g i hi⟩
  obtain ⟨u,w,hu,hw,ne⟩ := h
  obtain ⟨a,ha,ea⟩ := lift u hu
  obtain ⟨d,hd,ed⟩ := lift w hw
  exact ⟨a,d,ha,hd,by rwa [ea,ed]⟩

theorem strong_trunc (c : Cubic L) (s : Strong L) (v : V) : Strong (trunc L v) := by
  intro b e f h
  have same : ∀ i, b (.inr i) = b (.inr 0) := by
    by_contra n
    have split : ∃ i j : Port, i ≠ j ∧ Cross (trunc L v) b (.inr i) ∧
        Cross (trunc L v) b (.inr j) := by
      have edge (a u w : Port) (hu : u ≠ a) (hw : w ≠ a) (ne : b (.inr u) ≠ b (.inr w)) :
          Cross (trunc L v) b (.inr a) :=
        ⟨_,_,incidence_internal.mpr hu,incidence_internal.mpr hw,ne⟩
      by_cases q : b (.inr 1) = b (.inr 0)
      · have r : b (.inr 2) ≠ b (.inr 0) := by
          intro t; apply n; intro i; fin_cases i <;> first | rfl | exact q | exact t
        exact ⟨0,1,by decide,edge 0 2 1 (by decide) (by decide) (q.symm ▸ r),
          edge 1 2 0 (by decide) (by decide) r⟩
      by_cases r : b (.inr 2) = b (.inr 0)
      · exact ⟨0,2,by decide,edge 0 1 2 (by decide) (by decide) (r.symm ▸ q),
          edge 2 1 0 (by decide) (by decide) q⟩
      exact ⟨1,2,by decide,edge 1 2 0 (by decide) (by decide) r,
        edge 2 1 0 (by decide) (by decide) q⟩
    obtain ⟨i,j,ij,ci,cj⟩ := split
    have away (a : E) : ¬ Cross (trunc L v) b (.inl a) := by
      intro k
      have := h _ ci
      have := h _ cj
      have := h _ k
      grind
    have co : ∀ a, Cross L (retract v b) a → a = L v 1 ∨ a = L v 2 := by
      intro a ha
      by_contra hn
      apply away a
      apply retract_cross _ ha
      intro u hu
      fin_cases u
      · rfl
      · exact False.elim (hn (.inl hu.symm))
      · exact False.elim (hn (.inr hu.symm))
    apply n
    intro a
    obtain ⟨w,nw,hw⟩ := other c (show hit L v (L v a) from ⟨a,rfl⟩)
    have heq := s _ _ _ co w v
    have eq : b (.inl ⟨w,nw⟩) = b (.inr 0) := by simpa [retract,nw] using heq
    rw [← eq]
    exact Classical.byContradiction fun hn =>
      away _ ⟨_,_,incidence_fresh.mpr rfl,incidence_old.mpr hw,hn⟩
  let old : Up E → E := Sum.elim id (fun _ => L v 0)
  have co : ∀ a, Cross L (retract v b) a → a = old e ∨ a = old f := by
    intro a ha
    rcases h _ (retract_cross (fun i _ => same i) ha) with eq|eq
    · exact .inl (congrArg old eq)
    · exact .inr (congrArg old eq)
  have eq (a : New v) : b a = retract v b (collapse v a) := by
    cases a with
    | inl w => simp [collapse,retract,w.property]
    | inr i => simpa [collapse,retract] using same i
  intro u w
  exact (eq u).trans ((s _ _ _ co _ _).trans (eq w).symm)

def containsCycle (L : Stars V E) (b : V → Bool) (t : Bool) :=
  ∃ x : Bits E, Circuit (code L) x ∧ ∀ e, x e = true → ∀ u, hit L u e → b u = t

def CyclicThree (L : Stars V E) := Strong L ∧
  ∃ b, containsCycle L b false ∧ containsCycle L b true ∧
    ∃ d e f, d ≠ e ∧ d ≠ f ∧ e ≠ f ∧ ∀ g, Cross L b g ↔ g = d ∨ g = e ∨ g = f

def side (v : V) : New v → Bool
  | .inl _ => false
  | .inr _ => true

theorem cyclic_three [Fintype E] (c : Cubic L) (s : Strong L) (v : V)
    (n : NoFour (code L)) {A : Lab E} (h : Valid (code L) A) :
    CyclicThree (trunc L v) := by
  obtain ⟨σ,r⟩ := frame_exists (star L v) h
  obtain ⟨x,k,sub⟩ := subcircuit (h.1 (σ 4)) (n A h (σ 4))
  have z (i : Port) : x (L v i) = false :=
    Bool.eq_false_iff.mpr fun y => by
      have q := sub _ y
      rw [r] at q; contradiction
  let H := patch (L v) x false
  have ev : (expand (code L) (L v)).even H := ⟨k.1,false,fun _ => rfl⟩
  have le : Sub x (down H) := fun _ t => t
  have circ := lift_circuit (star L v) ev k le
  refine ⟨strong_trunc c s v, side v, ?_, ?_, .inl (L v 0),.inl (L v 1), .inl (L v 2),
    fun h => ?_,fun h => ?_,fun h => ?_,?_⟩
  · refine ⟨piece (L v) H x,by rw [code_trunc]; exact circ,?_⟩
    rintro (e|a) h (u|i) t
    · rfl
    · rw [← incidence_fresh.mp t] at h
      exact False.elim (Bool.noConfusion ((z i).symm.trans h))
    · rfl
    · simp [piece,touches,z] at h
  · refine ⟨triangle,by rw [code_trunc]; exact triangle_circuit _ _,?_⟩
    rintro (e|a) h (u|i) t <;> first | rfl | contradiction | exact (incidence_none t).elim
  · exact (by decide : (0 : Port) ≠ 1) (c.slots v (Sum.inl.inj h))
  · exact (by decide : (0 : Port) ≠ 2) (c.slots v (Sum.inl.inj h))
  · exact (by decide : (1 : Port) ≠ 2) (c.slots v (Sum.inl.inj h))
  · have cross (i : Port) : Cross (trunc L v) (side v) (.inl (L v i)) := by
      obtain ⟨w,nw,hw⟩ := other c (show hit L v (L v i) from ⟨i,rfl⟩)
      exact ⟨.inr i,.inl ⟨w,nw⟩,incidence_fresh.mpr rfl,incidence_old.mpr hw,by simp [side]⟩
    intro g
    constructor
    · rintro ⟨u,w,hu,hw,d⟩
      have q : ∃ i, g = Sum.inl (L v i) := by
        cases g <;> cases u <;> cases w <;> first
          | exact (d rfl).elim
          | exact (incidence_none hu).elim
          | exact (incidence_none hw).elim
          | exact ⟨_,congrArg Sum.inl (incidence_fresh.mp hu).symm⟩
          | exact ⟨_,congrArg Sum.inl (incidence_fresh.mp hw).symm⟩
      obtain ⟨i,rfl⟩ := q
      fin_cases i <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
    · rintro (rfl|rfl|rfl) <;> apply cross

end FiveCDC.Graph
