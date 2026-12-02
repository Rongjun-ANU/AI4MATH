import Tait.NanotubeSouth
namespace Tait.Nanotube.Connectivity
open Tait.Nanotube
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem southBase5_4 : closedBase 5 4 fiveAdmissible = true := by native_decide
end Tait.Nanotube.Connectivity
