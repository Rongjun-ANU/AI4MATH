-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Profiles
import FiveCDC.EdgesTotal
import FiveCDC.Singles
import FiveCDC.BaselineCuts
namespace FiveCDC.K4
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 0 := by
  have a := small_edges sortedOK smallGroups certified bound (determines_all star)
  rw [directEdges] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 2 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 2 ∧ arcs (code star) = 2 * 0 ∧
    kappa (code star) = 2 ∧ Fintype.card {x : State (code star) // Alone x} = 2 ∧
    Profile (code star) profile ∧ (∀ b, ¬(containsCycle star b false ∧ containsCycle star b true)) :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,no_cut⟩
end FiveCDC.K4

namespace FiveCDC.Prism
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 1 := by
  have a := small_edges sortedOK smallGroups certified bound (determines_all star)
  rw [directEdges] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 3 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 5 ∧ arcs (code star) = 2 * 1 ∧
    kappa (code star) = 4 ∧ Fintype.card {x : State (code star) // Alone x} = 3 ∧
    Profile (code star) profile ∧ Cyclic star ends 3 :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,cut⟩
end FiveCDC.Prism

namespace FiveCDC.Bipartite
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 0 := by
  have a := small_edges sortedOK smallGroups certified bound (determines_all star)
  rw [directEdges] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 8 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 8 ∧ arcs (code star) = 2 * 0 ∧
    kappa (code star) = 8 ∧ Fintype.card {x : State (code star) // Alone x} = 8 ∧
    Profile (code star) profile ∧ (∀ b, ¬(containsCycle star b false ∧ containsCycle star b true)) :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,no_cut⟩
end FiveCDC.Bipartite

namespace FiveCDC.Q
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 54 := by
  have a := small_edges sortedOK smallGroups certified bound (determines_all star)
  rw [directEdges] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 0 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 35 ∧ arcs (code star) = 2 * 54 ∧
    kappa (code star) = 1 ∧ Fintype.card {x : State (code star) // Alone x} = 0 ∧
    Profile (code star) profile ∧ Cyclic star ends 4 :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,cut⟩
end FiveCDC.Q

namespace FiveCDC.Outer
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 60 := by
  have a := big_edges (d := 9) sortedOK smallGroups certified bound (determines_all star) uniqueSlots (by decide +kernel)
  have q := edgeCheck
  unfold triples at q
  rw [q] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 0 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 50 ∧ arcs (code star) = 2 * 60 ∧
    kappa (code star) = 2 ∧ Fintype.card {x : State (code star) // Alone x} = 0 ∧
    Profile (code star) profile ∧ Cyclic star ends 5 :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,cut⟩
end FiveCDC.Outer

namespace FiveCDC.FirstCut
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 230 := by
  have a := big_edges (d := 11) sortedOK smallGroups certified bound (determines_all star) uniqueSlots (by decide +kernel)
  have q := edgeCheck
  unfold triples at q
  rw [q] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 0 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 150 ∧ arcs (code star) = 2 * 230 ∧
    kappa (code star) = 4 ∧ Fintype.card {x : State (code star) // Alone x} = 0 ∧
    Profile (code star) profile ∧ Cyclic star ends 3 :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,cut⟩
end FiveCDC.FirstCut

namespace FiveCDC.NextCut
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 856 := by
  have a := big_edges (d := 13) sortedOK smallGroups certified bound (determines_all star) uniqueSlots (by decide +kernel)
  have q := edgeCheck
  unfold triples at q
  rw [q] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 0 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 450 ∧ arcs (code star) = 2 * 856 ∧
    kappa (code star) = 8 ∧ Fintype.card {x : State (code star) // Alone x} = 0 ∧
    Profile (code star) profile ∧ Cyclic star ends 3 :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,cut⟩
end FiveCDC.NextCut

namespace FiveCDC.B1
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 18654 := by
  have a := big_edges (d := 17) sortedOK smallGroups certified stateBound (determines_basis exactBasis) uniqueSlots (by decide +kernel)
  have q := edgeCheck
  unfold triples at q
  rw [q] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 0 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 9476 ∧ arcs (code star) = 2 * 18654 ∧
    kappa (code star) = 6 ∧ Fintype.card {x : State (code star) // Alone x} = 0 ∧
    Profile (code star) profile ∧ Cyclic star ends 4 :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,cut⟩
end FiveCDC.B1

namespace FiveCDC.B2
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 21689 := by
  have a := big_edges (d := 17) sortedOK smallGroups certified stateBound (determines_basis exactBasis) uniqueSlots (by decide +kernel)
  have q := edgeCheck
  unfold triples at q
  rw [q] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 0 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 9314 ∧ arcs (code star) = 2 * 21689 ∧
    kappa (code star) = 4 ∧ Fintype.card {x : State (code star) // Alone x} = 0 ∧
    Profile (code star) profile ∧ Cyclic star ends 4 :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,cut⟩
end FiveCDC.B2

namespace FiveCDC.J
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 112920 := by
  have a := big_edges (d := 19) sortedOK smallGroups certified bound (determines_basis exactBasis) uniqueSlots (by decide +kernel)
  have q := edgeCheck
  unfold triples at q
  rw [q] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 4 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 44184 ∧ arcs (code star) = 2 * 112920 ∧
    kappa (code star) = 6 ∧ Fintype.card {x : State (code star) // Alone x} = 4 ∧
    Profile (code star) profile ∧ Cyclic star ends 5 :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,cut⟩
end FiveCDC.J

namespace FiveCDC.S1
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 89765 := by
  have a := big_edges (d := 19) sortedOK smallGroups certified bound (determines_basis exactBasis) uniqueSlots (by decide +kernel)
  have q := edgeCheck
  unfold triples at q
  rw [q] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 0 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 35478 ∧ arcs (code star) = 2 * 89765 ∧
    kappa (code star) = 10 ∧ Fintype.card {x : State (code star) // Alone x} = 0 ∧
    Profile (code star) profile ∧ Cyclic star ends 4 :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,cut⟩
end FiveCDC.S1

namespace FiveCDC.S2
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 103492 := by
  have a := big_edges (d := 19) sortedOK smallGroups certified bound (determines_basis exactBasis) uniqueSlots (by decide +kernel)
  have q := edgeCheck
  unfold triples at q
  rw [q] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 0 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 36308 ∧ arcs (code star) = 2 * 103492 ∧
    kappa (code star) = 10 ∧ Fintype.card {x : State (code star) // Alone x} = 0 ∧
    Profile (code star) profile ∧ Cyclic star ends 4 :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,cut⟩
end FiveCDC.S2

namespace FiveCDC.S3
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 83124 := by
  have a := big_edges (d := 19) sortedOK smallGroups certified bound (determines_basis exactBasis) uniqueSlots (by decide +kernel)
  have q := edgeCheck
  unfold triples at q
  rw [q] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 0 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 33432 ∧ arcs (code star) = 2 * 83124 ∧
    kappa (code star) = 52 ∧ Fintype.card {x : State (code star) // Alone x} = 0 ∧
    Profile (code star) profile ∧ Cyclic star ends 4 :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,cut⟩
end FiveCDC.S3

namespace FiveCDC.S4
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 94326 := by
  have a := big_edges (d := 19) sortedOK smallGroups certified bound (determines_basis exactBasis) uniqueSlots (by decide +kernel)
  have q := edgeCheck
  unfold triples at q
  rw [q] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 0 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 35500 ∧ arcs (code star) = 2 * 94326 ∧
    kappa (code star) = 4 ∧ Fintype.card {x : State (code star) // Alone x} = 0 ∧
    Profile (code star) profile ∧ Cyclic star ends 4 :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,cut⟩
end FiveCDC.S4

namespace FiveCDC.S5
open Graph Parallel
open scoped Classical
theorem directed_edges : arcs (code star) = 2 * 115589 := by
  have a := big_edges (d := 19) sortedOK smallGroups certified bound (determines_basis exactBasis) uniqueSlots (by decide +kernel)
  have q := edgeCheck
  unfold triples at q
  rw [q] at a; exact a
theorem isolated_count : Fintype.card {x : State (code star) // Alone x} = 0 := by
  rw [numAlone,components.frequency_eq]; decide +kernel
theorem verifiedRow : total (code star) = 36778 ∧ arcs (code star) = 2 * 115589 ∧
    kappa (code star) = 3 ∧ Fintype.card {x : State (code star) // Alone x} = 0 ∧
    Profile (code star) profile ∧ Cyclic star ends 4 :=
  ⟨stateTotal,directed_edges,clusters,isolated_count,components,cut⟩
end FiveCDC.S5
