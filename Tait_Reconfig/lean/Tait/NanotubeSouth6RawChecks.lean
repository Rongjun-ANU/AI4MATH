import Tait.NanotubeSouth
namespace Tait.Nanotube.Connectivity
open Tait.Nanotube
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem south6Raw_2 : southCheck 6 Sector.balanced.accepts (state 6 2) (state 6 4) = true := by native_decide
theorem south6Raw_3 : southCheck 6 Sector.balanced.accepts (state 6 3) (state 6 5) = true := by native_decide
theorem southBase6_1 : closedBase 6 1 Sector.balanced.accepts = true := by native_decide
theorem southBase6_2 : closedBase 6 2 Sector.balanced.accepts = true := by native_decide
theorem southBase6_3 : closedBase 6 3 Sector.balanced.accepts = true := by native_decide
end Tait.Nanotube.Connectivity
