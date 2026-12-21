/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Marked
import JFlat.Grading

namespace JFlat.Disk
noncomputable section
open Module Submodule

variable {D : Diagram} {t : Frame} {lift : Bool}

/-- The slice uses the degrees attached to the verified 84 representatives. -/
def degreeZero (A : Boundary) (s : Fin 84 → A.Free) (t : Frame) : Submodule F A.State :=
  span F {x | ∃ j : Fin 84, (t.v 3 j.val).degree = 0 ∧ x = A.classOf (s j)}

def NoZeroCycles (D : Diagram) (t : Frame) (X : Character D.K1) : Prop :=
  ∃ w : Fin 84 → D.K1.Free, Function.Bijective (D.K1.sample w) ∧
    piece X 0 = degreeZero D.K1 w t ∧
    ∀ v ∈ piece X 0, D.d.induced v = 0 → v = 0

theorem restrict_to_four {A : Boundary} {a : Bits} (checked : minorCase t a = true)
    (w : Fin 84 → A.Free) :
    degreeZero A w t ≤ LinearMap.range (A.sample (w ∘ src4)) := by
  apply span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 j (List.mem_finRange j)
  have h := eq_of_beq hit
  rw [hj] at h
  have hit := List.any_eq_true.mp (h.symm.trans (by decide))
  obtain ⟨k,_,hk⟩ := hit
  have e : src4 k = j := eq_of_beq hk
  subst j
  exact ⟨(Pi.basisFun F (Fin 4)) k, A.sample_apply _ k⟩

theorem no_zero_cycles {n : ℕ} {a g : Bits} (geo : Geometric D t lift) (hn : 60 ≤ n)
    (sp : t.prepared 0 n lift = true) (tp : t.prepared 3 84 false = true)
    (gb : compareBlock 84 84 t.values[3]! t.values[3]! g = true)
    (rank : (decode 84 84 g).rank = 84) (cap : Reduced D.K1 84)
    (minor : minorCase t a = true) (full : (decode 4 4 a).rank = 4) :
    NoZeroCycles D t geo.w := by
  obtain ⟨x,vx,_⟩ := construct geo.a geo.collars sp
  obtain ⟨w,vw,uw⟩ := construct geo.d geo.collars tp
  have sat := D.K1.saturation (reduced_bound cap) (block_read geo.w vw vw gb) rank
  have whole : piece geo.w 0 = degreeZero D.K1 w t :=
    piece_eq (c:=fun i : Fin 84 => t.v 3 i.val) vw sat.1.2 sat.2.1.1 0
  let ys := x ∘ probe4 n hn
  have im : D.d.Images (w ∘ src4) ys (decode 4 4 a) := by
    intro i j
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp minor).2 j (List.mem_finRange j)
    have k := List.all_eq_true.mp h i (List.mem_finRange i)
    simp only [agreesBit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at k
    unfold ys
    simp only [Function.comp_apply]
    rw [read_pair geo.x (uw (src4 j)) (vx (probe4 n hn i)) k.1]
    unfold decode digit
    rw [← k.2]
    simp [probe4]
  have onto : Function.Surjective (decode 4 4 a).mulVecLin := by
    change Function.Surjective (decode 4 4 a).mulVec
    exact Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by rw [full,Fintype.card_fin])
  have inj : Function.Injective (decode 4 4 a).mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr onto
  rw [← D.d.image_eq im] at inj
  refine ⟨w,sat.1,whole,?_⟩
  intro v hv cycle
  rw [whole] at hv
  obtain ⟨u,rfl⟩ := restrict_to_four minor w hv
  have hu : u = 0 := inj (by rw [map_zero, LinearMap.comp_apply,
    LinearMap.comp_apply,cycle,map_zero])
  rw [hu,map_zero]

theorem w4_zero_slice {r u : Frame}
    (trace : wFrames = some (r,t,u)) (cap : Reduced D.K1 84) :
    (∀ geo : Geometric D t false, NoZeroCycles D t geo.w) ∧
    (∀ geo : Geometric D u true, NoZeroCycles D u geo.w) := by
  obtain ⟨z,e,h⟩ := w4_certificate
  have v := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,e] at v
  simp only [wPass,Frame.source,Frame.valid,Bool.and_eq_true] at v
  obtain ⟨⟨⟨⟨⟨⟨_,m⟩,p⟩,s⟩,b⟩,y⟩,c⟩ := v
  exact ⟨fun geo => no_zero_cycles (n:=178) geo (by decide) s.1.1.1.2 s.2
      b.1.1.1.1.2 h.pairedForm.2.2.1.1 cap m h.minor,
    fun geo => no_zero_cycles (n:=180) geo (by decide) y.1.1.1.2 y.2
      c.1.1.1.1.2 h.liftOneForm.2.2.1.1 cap p h.minor⟩

end
end JFlat.Disk
