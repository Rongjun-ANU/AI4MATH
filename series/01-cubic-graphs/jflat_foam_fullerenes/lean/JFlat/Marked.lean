/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Identify
import JFlat.Results

namespace JFlat.Disk
noncomputable section

/-- The incoming foam sets are unrestricted. The form at each corner
factors through the reduction of a T-dimensional space. -/
structure Reductions (D : Diagram) (n : Quad) : Prop where
  x : Reduced D.L0 n.a
  y : Reduced D.L1 n.b
  z : Reduced D.K0 n.c
  w : Reduced D.K1 n.d

theorem Reductions.capacity {D : Diagram} {n : Quad} (r : Reductions D n) :
    D.Capacity n :=
  ⟨reduced_bound r.x,reduced_bound r.y,reduced_bound r.z,reduced_bound r.w⟩

/-- Propositions 5.1 and 5.4 use these data to identify the marked examples.
All four maps in the conclusion are constructed by gluing and descent. -/
theorem c30_ordinary {D : Diagram} {t : Frame} (trace : cFrame = some t)
    (realization : Geometric D t false) (reduced : Reductions D cDims) :
    D.Ordinary cDims cRanks cHom := by
  obtain ⟨s,e,h⟩ := c30_certificate
  have v := (Bool.and_eq_true_iff.mp four_replay).1
  rw [trace,e] at v
  obtain ⟨src,ok⟩ := Bool.and_eq_true_iff.mp v
  exact D.descend_chain reduced.capacity (identify realization src ok) h.1 h.2

def hL (D : Diagram) := quotientDim D.d.induced D.a.induced
def hK (D : Diagram) := quotientDim D.b.induced D.c.induced

theorem c30_unequal {D : Diagram} {t : Frame} (trace : cFrame = some t)
    (realization : Geometric D t false) (reduced : Reductions D cDims) :
    hL D = 0 ∧ hK D = 4 ∧ hL D ≠ hK D := by
  have h := c30_ordinary trace realization reduced
  have e : hL D = 0 := h.1.2.2.2.2
  have f : hK D = 4 := h.2.2.1.2.2.2.2
  exact ⟨e,f,by omega⟩

/-- The M case requires the actual reduced form to pull back from the
raw 180-dimensional Gram matrix. We deduce the bound 178 from its rank. -/
theorem w4_sample {D : Diagram} {r t u : Frame}
    (trace : wFrames = some (r,t,u)) (realization : Geometric D t false)
    (targets : Reduced D.L1 168 ∧ Reduced D.K0 72 ∧ Reduced D.K1 84)
    {z : WResult} (e : w4FromRotation = some z)
    (raw : D.L0.Pullback (decode 180 180 z.base[0]!)) :
    D.Ordinary wSmall wRanks wHom := by
  obtain ⟨q,eq,h⟩ := w4_certificate
  have same := Option.some.inj (eq.symm.trans e)
  subst q
  have v := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,e] at v
  simp only [wPass,Bool.and_eq_true] at v
  obtain ⟨⟨⟨⟨_,src⟩,ok⟩,_⟩,_⟩ := v
  have a := D.L0.pullback_bound raw
  rw [h.reducedGram] at a
  have cap : D.Capacity wSmall := ⟨a,reduced_bound targets.1,
    reduced_bound targets.2.1,reduced_bound targets.2.2⟩
  exact D.descend_chain cap (identify realization src ok) h.pairedForm h.paired

theorem w4_enlarged {D : Diagram} {r t u : Frame}
    (trace : wFrames = some (r,t,u)) (realization : Geometric D u true)
    (reduced : Reductions D wDims) : D.Ordinary wDims wGeneric acyclic := by
  obtain ⟨z,e,h⟩ := w4_certificate
  have v := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,e] at v
  exact D.descend_chain reduced.capacity
    (identify realization (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp v).1).2
      (Bool.and_eq_true_iff.mp v).2) h.liftOneForm h.liftOne

/-- Both surviving cases, with their different hypotheses kept separate. -/
theorem w4_vanishing {D : Diagram} {r t u : Frame}
    (trace : wFrames = some (r,t,u)) {z : WResult} (e : w4FromRotation = some z)
    (targets : Reduced D.L1 168 ∧ Reduced D.K0 72 ∧ Reduced D.K1 84)
    (cases' : (D.L0.Pullback (decode 180 180 z.base[0]!) ∧ Nonempty (Geometric D t false)) ∨
      (Reduced D.L0 180 ∧ Nonempty (Geometric D u true))) :
    (D.Ordinary wSmall wRanks wHom ∨ D.Ordinary wDims wGeneric acyclic) ∧
    hL D = 0 ∧ hK D = 0 := by
  rcases cases' with ⟨raw,⟨geo⟩⟩ | ⟨full,⟨geo⟩⟩
  · have h := w4_sample trace geo targets e raw
    exact ⟨Or.inl h,h.1.2.2.2.2,h.2.2.1.2.2.2.2⟩
  · have h := w4_enlarged trace geo ⟨full,targets.1,targets.2.1,targets.2.2⟩
    exact ⟨Or.inr h,h.1.2.2.2.2,h.2.2.1.2.2.2.2⟩

end
end JFlat.Disk
