-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.SmallBounds
import FiveCDC.Membership
namespace FiveCDC.Graph
open Parallel
variable {n m : Nat}
def vectors (n : Nat) (r : Fin (2^n)) : Bits (Fin n) := fun i => (col n i).testBit r.val
def NoSplit (L : Stars (Fin n) (Fin m)) :=
  ∀ r : Fin (2^n), ∃ t : Bool, ∀ s : Fin (2^m),
    (∃ e, vectors m s e = true) →
    (∀ v, (vectors m s (L v 0) ^^ vectors m s (L v 1) ^^ vectors m s (L v 2)) = false) →
    ∃ v a, vectors m s (L v a) = true ∧ vectors n r v ≠ t
instance (L : Stars (Fin n) (Fin m)) : Decidable (NoSplit L) := by unfold NoSplit; infer_instance
theorem no_split {L : Stars (Fin n) (Fin m)} (a : NoSplit L) (b) :
    ¬(containsCycle L b false ∧ containsCycle L b true) := by
  obtain ⟨r,t,p⟩ := all_rows _ b
  obtain ⟨y,q⟩ := a ⟨r,t⟩
  intro k
  have h : containsCycle L b y := by cases y; exact k.1; exact k.2
  obtain ⟨x,g,u⟩ := h
  obtain ⟨s,v,w⟩ := all_rows _ x
  have e : vectors m ⟨s,v⟩ = x := funext w
  obtain ⟨j,z,m,l⟩ := q ⟨s,v⟩ (by rw [e]; exact witness g.2.1) (by rw [e]; exact g.1)
  rw [e] at m
  exact l ((p _).trans (u _ m _ ⟨z,rfl⟩))
end FiveCDC.Graph
namespace FiveCDC.K4
open Graph
set_option maxHeartbeats 9000000
theorem no_cut : ∀ b, ¬(containsCycle star b false ∧ containsCycle star b true) :=
  no_split (by decide +kernel)
end FiveCDC.K4

namespace FiveCDC.Prism
open Graph
set_option maxHeartbeats 9000000
theorem cut : Cyclic star ends 3 := by
  refine ⟨cyclic_lower inc (by decide +kernel),edgeSet 7,?_,?_,by decide +kernel⟩
  · exact cut_witness inc _ _ 56 [3,4,5] (by decide +kernel) (by decide +kernel)
  · exact cut_witness inc _ _ 7 [0,1,2] (by decide +kernel) (by decide +kernel)
end FiveCDC.Prism

namespace FiveCDC.Bipartite
open Graph
set_option maxHeartbeats 9000000
theorem no_cut : ∀ b, ¬(containsCycle star b false ∧ containsCycle star b true) :=
  no_split (by decide +kernel)
end FiveCDC.Bipartite

namespace FiveCDC.Q
open Graph
set_option maxHeartbeats 9000000
theorem cut : Cyclic star ends 4 := by
  refine ⟨cyclic_lower inc (by decide +kernel),edgeSet 15,?_,?_,by decide +kernel⟩
  · exact cut_witness inc _ _ 240 [4,5,6,7] (by decide +kernel) (by decide +kernel)
  · exact cut_witness inc _ _ 15 [0,1,2,3] (by decide +kernel) (by decide +kernel)
end FiveCDC.Q

namespace FiveCDC.Outer
open Graph
set_option maxHeartbeats 9000000
theorem cut : Cyclic star ends 5 := by
  refine ⟨cyclic_lower inc (by decide +kernel),edgeSet 167,?_,?_,by decide +kernel⟩
  · exact cut_witness inc _ _ 26144 [5,10,9,13,14] (by decide +kernel) (by decide +kernel)
  · exact cut_witness inc _ _ 143 [0,3,7,2,1] (by decide +kernel) (by decide +kernel)
end FiveCDC.Outer

namespace FiveCDC.FirstCut
open Graph
set_option maxHeartbeats 9000000
theorem cut : Cyclic star ends 3 := by
  refine ⟨cyclic_lower inc (by decide +kernel),edgeSet 3073,?_,?_,by decide +kernel⟩
  · exact cut_witness inc _ _ 1144 [3,6,10,5,4] (by decide +kernel) (by decide +kernel)
  · exact cut_witness inc _ _ 229376 [15,16,17] (by decide +kernel) (by decide +kernel)
end FiveCDC.FirstCut

namespace FiveCDC.NextCut
open Graph
set_option maxHeartbeats 9000000
theorem cut : Cyclic star ends 3 := by
  refine ⟨cyclic_lower inc (by decide +kernel),edgeSet 3073,?_,?_,by decide +kernel⟩
  · exact cut_witness inc _ _ 1835008 [18,19,20] (by decide +kernel) (by decide +kernel)
  · exact cut_witness inc _ _ 229376 [15,16,17] (by decide +kernel) (by decide +kernel)
end FiveCDC.NextCut
