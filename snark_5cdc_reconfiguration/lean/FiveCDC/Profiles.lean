-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.ComponentsTable
import FiveCDC.BaseChecks
import FiveCDC.BlanusaChecks
import FiveCDC.FlowerChecks
import FiveCDC.S1Checks
import FiveCDC.S2Checks
import FiveCDC.S3Checks
import FiveCDC.S4Checks
import FiveCDC.S5Checks
namespace FiveCDC.K4
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified bound (determines_all star) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 2 := components.kappa_eq
end FiveCDC.K4

namespace FiveCDC.Prism
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified bound (determines_all star) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 4 := components.kappa_eq
end FiveCDC.Prism

namespace FiveCDC.Bipartite
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified bound (determines_all star) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 8 := components.kappa_eq
end FiveCDC.Bipartite

namespace FiveCDC.Q
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified bound (determines_all star) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 1 := components.kappa_eq
end FiveCDC.Q

namespace FiveCDC.Outer
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified bound (determines_all star) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 2 := components.kappa_eq
end FiveCDC.Outer

namespace FiveCDC.FirstCut
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified bound (determines_all star) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 4 := components.kappa_eq
end FiveCDC.FirstCut

namespace FiveCDC.NextCut
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified bound (determines_all star) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 8 := components.kappa_eq
end FiveCDC.NextCut

namespace FiveCDC.B1
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified stateBound (determines_basis exactBasis) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 6 := components.kappa_eq
end FiveCDC.B1

namespace FiveCDC.B2
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified stateBound (determines_basis exactBasis) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 4 := components.kappa_eq
end FiveCDC.B2

namespace FiveCDC.J
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified bound (determines_basis exactBasis) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 6 := components.kappa_eq
end FiveCDC.J

namespace FiveCDC.S1
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified bound (determines_basis exactBasis) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 10 := components.kappa_eq
end FiveCDC.S1

namespace FiveCDC.S2
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified bound (determines_basis exactBasis) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 10 := components.kappa_eq
end FiveCDC.S2

namespace FiveCDC.S3
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified bound (determines_basis exactBasis) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 52 := components.kappa_eq
end FiveCDC.S3

namespace FiveCDC.S4
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified bound (determines_basis exactBasis) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 4 := components.kappa_eq
end FiveCDC.S4

namespace FiveCDC.S5
open Graph Parallel
theorem components : Profile (code star) profile :=
  Parallel.partition certified bound (determines_basis exactBasis) sortedOK smallGroups tallyOK
theorem clusters : kappa (code star) = 3 := components.kappa_eq
end FiveCDC.S5
