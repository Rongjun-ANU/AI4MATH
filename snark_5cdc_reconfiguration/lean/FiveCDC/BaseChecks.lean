-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.EdgeTests
import FiveCDC.BaseRuns
namespace FiveCDC.K4
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 2 forest triples := by decide +kernel
theorem directEdges : pairs 2 masks = 0 := by decide +kernel
end FiveCDC.K4

namespace FiveCDC.Prism
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 5 forest triples := by decide +kernel
theorem directEdges : pairs 5 masks = 1 := by decide +kernel
end FiveCDC.Prism

namespace FiveCDC.Bipartite
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 8 forest triples := by decide +kernel
theorem directEdges : pairs 8 masks = 0 := by decide +kernel
end FiveCDC.Bipartite

namespace FiveCDC.Q
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 35 forest triples := by decide +kernel
theorem directEdges : pairs 35 masks = 54 := by decide +kernel
end FiveCDC.Q

namespace FiveCDC.Outer
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 50 forest triples := by decide +kernel
theorem uniqueSlots : separated 50 masks := by decide +kernel
theorem edgeCheck : collisions 50 forest triples 9 = 60 := by decide +kernel
end FiveCDC.Outer

namespace FiveCDC.FirstCut
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 150 forest triples := by decide +kernel
theorem uniqueSlots : separated 150 masks := by decide +kernel
theorem edgeCheck : collisions 150 forest triples 11 = 230 := by decide +kernel
end FiveCDC.FirstCut

namespace FiveCDC.NextCut
open Graph Parallel
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

theorem smallGroups : Narrow 450 forest triples := by decide +kernel
theorem uniqueSlots : separated 450 masks := by decide +kernel
theorem edgeCheck : collisions 450 forest triples 13 = 856 := by decide +kernel
end FiveCDC.NextCut
