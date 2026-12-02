import Tait.NanotubeSouth
namespace Tait.Nanotube.Connectivity
open Tait.Nanotube
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem south5Red_3 : southCheck 5 majorityRed (state 5 3) (state 5 5) = true := by native_decide
theorem south5Red_4 : southCheck 5 majorityRed (state 5 4) (state 5 6) = true := by native_decide
end Tait.Nanotube.Connectivity
