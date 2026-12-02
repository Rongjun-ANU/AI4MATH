import Tait.NanotubeConnectivity
namespace Tait.Nanotube.Connectivity
open Tait.Nanotube
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem sector5_true : sectorCheck 5 true fiveAdmissible = true := by native_decide
theorem sector5_false : sectorCheck 5 false fiveAdmissible = true := by native_decide
theorem base5_3 : baseCheck 5 3 fiveAdmissible = true := by native_decide
theorem base5_4 : baseCheck 5 4 fiveAdmissible = true := by native_decide
theorem block5_3 : blockCheck 5 (state 5 3) (state 5 4) fiveAdmissible = true := by native_decide
theorem block5_4 : blockCheck 5 (state 5 4) (state 5 5) fiveAdmissible = true := by native_decide
end Tait.Nanotube.Connectivity
