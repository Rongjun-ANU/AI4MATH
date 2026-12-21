/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Dart
import JFlat.Marked

namespace JFlat.Disk.Dart
noncomputable section

variable {D : Diagram} {t : Frame} {lift : Bool}

def Witness (geo : Geometric D t lift) : Prop :=
  ∃ (x : Fin 4 → D.K1.Free) (y : Fin 4 → D.L0.Free),
    (∀ i, geo.w.represents (x i) (read t 3 (src i)) ∧ (read t 3 (src i)).degree = 0 ∧
      geo.x.represents (y i) (read t 0 (test i)) ∧ (read t 0 (test i)).degree = -1 ∧
      geo.x.represents (D.d.onFree (x i)) (read t 0 ⟨markedZip,(src i).dots⟩)) ∧
    D.d.Images x y (decode 4 4 printed) ∧
    Function.Injective (D.d.induced.comp (D.K1.sample x))

theorem realizes (geo : Geometric D t lift) (ok : checkedFrame t = true)
    (rank : (decode 4 4 printed).rank = 4) : Witness geo := by
  obtain ⟨words,table⟩ := Bool.and_eq_true_iff.mp ok
  have ready (i : Fin 4) := List.all_eq_true.mp words i (List.mem_finRange i)
  simp only [prepared,Word.valid,Bool.and_eq_true,beq_iff_eq,
    List.contains_iff_mem,decide_eq_true_eq] at ready
  have incoming (i : Fin 4) :
      ∃ x, geo.w.represents x (read t 3 (src i)) := by
    have a := (ready i).1.1.1.1.1
    exact geo.d.disk (src i) (realize (sound a.1.1) geo.collars) a.2
  have probes (i : Fin 4) :
      ∃ y, geo.x.represents y (read t 0 (test i)) := by
    have b := (ready i).1.1.1.1.2
    exact geo.a.disk (test i) (realize (sound b.1.1) geo.collars) b.2
  choose x hx using incoming
  choose y hy using probes
  have moved (j : Fin 4) := geo.d.motion _ _ (hx j)
  have im : D.d.Images x y (decode 4 4 printed) := by
    intro i j
    have col := List.all_eq_true.mp table j (List.mem_finRange j)
    have v := List.all_eq_true.mp col i (List.mem_finRange i)
    simp only [agreesBit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
    rw [read_pair geo.x (moved j) (hy i) v.1]
    unfold decode digit
    rw [← v.2]
    simp
  have onto : Function.Surjective (decode 4 4 printed).mulVecLin := by
    change Function.Surjective (decode 4 4 printed).mulVec
    exact Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by rw [rank,Fintype.card_fin])
  have inj : Function.Injective (decode 4 4 printed).mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr onto
  rw [← D.d.image_eq im] at inj
  refine ⟨x,y,?_,im,fun _ _ h => inj (congrArg (D.L0.probes y) h)⟩
  intro i
  refine ⟨hx i,(ready i).1.1.2,hy i,(ready i).1.2,?_⟩
  rw [← (ready i).2]
  exact moved i

theorem w4_printed {r u : Frame} (trace : wFrames = some (r,t,u)) :
    (∀ geo : Geometric D t false, Witness geo) ∧
    (∀ geo : Geometric D u true, Witness geo) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp printed_replay
  have rank := rank_sound (Bool.and_eq_true_iff.mp a).2
  rw [trace] at b
  obtain ⟨ht,hu⟩ := Bool.and_eq_true_iff.mp b
  exact ⟨fun geo => realizes geo ht rank, fun geo => realizes geo hu rank⟩

end
end JFlat.Disk.Dart
