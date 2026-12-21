import Tait.NanotubeConnectivity
namespace Tait.Nanotube.Connectivity
open Tait.Nanotube
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem sector6_true : sectorCheck 6 true Sector.balanced.accepts = true := by native_decide
theorem sector6_false : sectorCheck 6 false Sector.balanced.accepts = true := by native_decide
theorem base6_3 : baseCheck 6 3 Sector.balanced.accepts = true := by native_decide
theorem block6_2 : blockCheck 6 (state 6 2) (state 6 3) Sector.balanced.accepts = true := by native_decide
theorem block6_3 : blockCheck 6 (state 6 3) (state 6 4) Sector.balanced.accepts = true := by native_decide
end Tait.Nanotube.Connectivity
