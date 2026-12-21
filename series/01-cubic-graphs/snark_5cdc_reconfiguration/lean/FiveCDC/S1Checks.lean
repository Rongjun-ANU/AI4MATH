-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.EdgeTests
import FiveCDC.S1Runs
namespace FiveCDC.S1
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 35478 forest triples := by decide +kernel
theorem uniqueSlots : separated 35478 masks := by decide +kernel
theorem edgeCheck : collisions 35478 forest triples 19 = 89765 := by decide +kernel
end FiveCDC.S1
