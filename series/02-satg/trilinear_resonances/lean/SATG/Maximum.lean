import SATG.Normalisation
import SATG.L1Character

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false

variable (d : Data)

/-- Strict positivity of the actual compact maximum from the elementary lower bound. -/
theorem Q_pos : 0 < d.Q := d.Q0_pos_norm.trans_le (Character.Q_lower_bound d)

lemma trilinear_ratio_nonneg (u v w : Weight d.L) :
    0 ≤ ‖d.trilinearSum u v w‖ / d.Q := div_nonneg (norm_nonneg _) d.Q_pos.le

lemma trilinear_ratio_le_one (u v w : Weight d.L) :
    ‖d.trilinearSum u v w‖ / d.Q ≤ 1 :=
  (div_le_one d.Q_pos).mpr (d.norm_trilinearSum_le_Q u v w)

lemma trilinear_ratio_eq_one_of_attained {u v w : Weight d.L}
    (h : d.Q = ‖d.trilinearSum u v w‖) : ‖d.trilinearSum u v w‖ / d.Q = 1 := by
  rw [← h]
  exact div_self d.Q_pos.ne'

end
end Data
end SATG
