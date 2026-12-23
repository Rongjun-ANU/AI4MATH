import SATG.Defs

open scoped BigOperators
open Complex

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false

variable (d : Data)

lemma continuous_trilinearSum :
    Continuous (fun t : Weight d.L × Weight d.L × Weight d.L =>
      trilinearSum d t.1 t.2.1 t.2.2) := by
  unfold trilinearSum
  fun_prop

lemma continuous_admissibleNorm :
    Continuous (fun t : Weight d.L × Weight d.L × Weight d.L =>
      ‖trilinearSum d t.1 t.2.1 t.2.2‖) :=
  (continuous_trilinearSum d).norm

lemma isCompact_admissibleNorms : IsCompact (admissibleNorms d) := by
  rw [admissibleNorms, ← Set.image_univ]
  exact isCompact_univ.image (continuous_admissibleNorm d)

lemma admissibleNorms_nonempty : (admissibleNorms d).Nonempty :=
  Set.range_nonempty _

lemma Q_mem_admissibleNorms : Q d ∈ admissibleNorms d :=
  (isCompact_admissibleNorms d).sSup_mem (admissibleNorms_nonempty d)

lemma Q_attained : ∃ u v w : Weight d.L, Q d = ‖trilinearSum d u v w‖ := by
  rcases Q_mem_admissibleNorms d with ⟨t, ht⟩
  exact ⟨t.1, t.2.1, t.2.2, ht.symm⟩

lemma norm_trilinearSum_le_Q (u v w : Weight d.L) :
    ‖trilinearSum d u v w‖ ≤ Q d := by
  apply le_csSup (isCompact_admissibleNorms d).bddAbove
  exact ⟨(u, v, w), rfl⟩

lemma Q_nonneg : 0 ≤ Q d := by
  rcases Q_attained d with ⟨u, v, w, h⟩
  rw [h]
  exact norm_nonneg _

lemma Q_eq_of_attained {u v w : Weight d.L} (h : Q d = ‖trilinearSum d u v w‖)
    {u' v' w' : Weight d.L} : ‖trilinearSum d u' v' w'‖ ≤ ‖trilinearSum d u v w‖ := by
  rw [← h]
  exact norm_trilinearSum_le_Q d u' v' w'

end
end Data
end SATG
