-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.EdgeTests
import FiveCDC.FlowerRuns
namespace FiveCDC.J
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 44184 forest triples := by decide +kernel
theorem uniqueSlots : separated 44184 masks := by decide +kernel
theorem edgeCheck : collisions 44184 forest triples 19 = 112920 := by decide +kernel
end FiveCDC.J
