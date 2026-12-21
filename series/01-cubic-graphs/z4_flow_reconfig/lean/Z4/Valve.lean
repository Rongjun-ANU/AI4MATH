-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Circuit
import Z4.Rows
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Tube
theorem top {x y : Row} (h : Cap x) (k : Cap y) (m : Lid x) (n : Near x y) :
    Start x y ∧ (M0 y → Lid y) := by
  unfold Cap OK Lid Near Start S0 S1 M0 M5 M6 M9 M24 Vt at *
  try dsimp only at *
  cut_sat

theorem bottom {x y a b : Row} (i : Inv x y) (_w : M0 x)
    (v : Vert x a) (v' : Vert y b) (h : Cap a) (k : Cap b)
    (m : Lid a) (n : Near a b) (_p : Near x y) : M0 y ∧ Lid b := by
  unfold Inv S2 S3 S4 S5 S0 S6 Vert Cap OK Lid Near M0 M9 M17 Vt at *
  try dsimp only at *
  cut_sat

theorem straight {x y a b c d : Row} (i : Start x y ∨ Inv x y) (_w : M0 x)
    (v : Vert x a) (v' : Vert y b) (h : Band a c) (k : Band b d)
    (m : Plain a) (o : Plain c) (n : Near a b) (_p : Near x y) (q : Near c d) :
    Inv c d ∧ (M0 d → M0 y ∧ Plain b ∧ Plain d) := by
  unfold Start Inv S0 S1 S2 S3 S4 S5 S6 Vert Band OK Plain Near M0 M5 M6 M9 M17 M24 Vt at *
  try dsimp only at *
  cut_sat

theorem special {x y a b c d : Row} (i : Start x y) (_w : M0 x)
    (v : Vert x a) (v' : Vert y b) (h : Band a (Roll c)) (k : Band b (Roll d))
    (m : Left a) (o : Right c) (n : Near a b) (_p : Near x y) (q : Near c d) :
    Inv c d ∧ (M0 d → M0 y ∧ Left b ∧ Right d) := by
  unfold Start Inv S0 S1 S2 S3 S4 S5 S6 Vert Band OK Left Right Near M0 M5 M6 M9 M17 M24 Vt Roll at *
  try dsimp only at *
  cut_sat
end Tube
