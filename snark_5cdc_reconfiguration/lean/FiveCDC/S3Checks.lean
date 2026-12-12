-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.EdgeTests
import FiveCDC.S3Runs
namespace FiveCDC.S3
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 33432 forest triples := by decide +kernel
theorem uniqueSlots : separated 33432 masks := by decide +kernel
theorem edgeCheck : collisions 33432 forest triples 19 = 83124 := by decide +kernel
end FiveCDC.S3
