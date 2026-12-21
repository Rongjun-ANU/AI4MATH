/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Marked
import JFlat.Span
import JFlat.Supports

namespace JFlat.Disk
noncomputable section

/-- The successful finite checks actually supply the frames used by the
conditional ordinary theorems. No foam data are required here. -/
theorem actual_frames :
    (∃ t, cFrame = some t) ∧ (∃ r t u, wFrames = some (r,t,u)) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp four_replay
  constructor
  · cases h : cFrame with
    | none => rw [h] at a; contradiction
    | some t => exact ⟨t,rfl⟩
  · cases h : wFrames with
    | none => rw [h] at b; contradiction
    | some fs =>
      obtain ⟨r,t,u⟩ := fs
      exact ⟨r,t,u,rfl⟩

/-- An ordinary spanning condition on the raw W4 family, with its
representative values before reduction. No independence is assumed. -/
def Generated (A : Boundary) (r : Frame) : Prop :=
  A.Symmetric ∧ ∃ (X : Character A) (xs : Fin 180 → A.Free),
    A.Covers xs ∧ ∀ i, X.represents (xs i) (r.v 0 i.val)

theorem raw_pullback {r t u : Frame} {z : WResult} {A : Boundary}
    (trace : wFrames = some (r,t,u)) (e : w4FromRotation = some z) (raw : Generated A r) :
    A.Pullback (decode 180 180 z.base[0]!) := by
  obtain ⟨symm,X,x,covers,obs⟩ := raw
  have v := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,e] at v
  simp only [wPass,Bool.and_eq_true] at v
  exact Boundary.gram_pullback symm covers
    (block_read (xs:=r.values[0]!) (ys:=r.values[0]!) X obs obs v.1.1.1.1.1.1)

theorem w4_ordinary_cases {D : Diagram} {r t u : Frame}
    (trace : wFrames = some (r,t,u))
    (targets : Reduced D.L1 168 ∧ Reduced D.K0 72 ∧ Reduced D.K1 84)
    (cases' : (Generated D.L0 r ∧ Nonempty (Geometric D t false)) ∨
      (Reduced D.L0 180 ∧ Nonempty (Geometric D u true))) :
    (D.Ordinary wSmall wRanks wHom ∨ D.Ordinary wDims wGeneric acyclic) ∧
    hL D = 0 ∧ hK D = 0 := by
  obtain ⟨z,e,_⟩ := w4_certificate
  apply w4_vanishing trace e targets
  exact cases'.imp (fun ⟨generated,geo⟩ => ⟨raw_pullback trace e generated,geo⟩) id

end
end JFlat.Disk
