-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.EdgeTests
import FiveCDC.BlanusaRuns
namespace FiveCDC.B1
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 9476 forest triples := by decide +kernel
theorem uniqueSlots : separated 9476 masks := by decide +kernel
theorem edgeCheck : collisions 9476 forest triples 17 = 18654 := by decide +kernel
end FiveCDC.B1

namespace FiveCDC.B2
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 9314 forest triples := by decide +kernel
theorem uniqueSlots : separated 9314 masks := by decide +kernel
theorem edgeCheck : collisions 9314 forest triples 17 = 21689 := by decide +kernel
end FiveCDC.B2
