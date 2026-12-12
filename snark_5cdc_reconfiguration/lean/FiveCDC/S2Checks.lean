-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.EdgeTests
import FiveCDC.S2Runs
namespace FiveCDC.S2
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 36308 forest triples := by decide +kernel
theorem uniqueSlots : separated 36308 masks := by decide +kernel
theorem edgeCheck : collisions 36308 forest triples 19 = 103492 := by decide +kernel
end FiveCDC.S2
