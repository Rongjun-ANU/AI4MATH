-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.EdgeTests
import FiveCDC.S4Runs
namespace FiveCDC.S4
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 35500 forest triples := by decide +kernel
theorem uniqueSlots : separated 35500 masks := by decide +kernel
theorem edgeCheck : collisions 35500 forest triples 19 = 94326 := by decide +kernel
end FiveCDC.S4
