import HomologicalSnark.Catalogue22
import HomologicalSnark.Catalogue26
import HomologicalSnark.NamedConnectivity
import Batteries.Tactic.OpenPrivate

/-! Snark properties of the two further House of Graphs records.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Catalogue
open NamedExamples CubicCuts Presentation
open private girth_of_check from HomologicalSnark.NamedGirth
open private tree_sound balanced no_bridges four_connected from HomologicalSnark.NamedConnectivity

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace Record22

def edges : List (Edge 22) :=
  [(0,4),(3,5),(4,5),(2,7),(6,7),(2,9),(8,9),
  (1,11),(9,11),(10,11),(0,12),(10,12),(1,13),(6,13),
  (12,13),(1,14),(5,14),(6,15),(10,15),(14,15),(0,16),
  (8,16),(3,17),(7,17),(2,18),(4,18),(3,19),(8,19),
  (16,20),(17,20),(18,21),(19,21),(20,21)]

theorem labels :
    edges.map (fun e => (e.1.val,e.2.val)) = (decodeSmall graph6).2 := by decide +kernel

theorem cubic : Cubic edges := by unfold Cubic; decide +kernel

theorem girth : Girth edges 5 :=
  girth_of_check [(1,11),(10,11),(10,12),(1,13),(12,13)]
    (by decide +kernel) (by decide +kernel)

/-- Each bit records membership in one fundamental cycle. -/
private def tags : List (BitVec 12) :=
  [4051,640,720,257,1,2,10,4,8,12,89,108,
  20,33,53,16,80,32,96,64,3978,1546,128,256,
  259,3331,512,1536,2432,384,3072,1024,2048]

private def tag (e : Edge 22) := tags[edges.idxOf e]!

theorem connected : Connected edges :=
  tree_sound 0 [4,5,3,12,10,11,1,9,2,7,6,8,13,14,15,16,17,18,19,20,21]
    (by decide +kernel)

private theorem balance : balanced edges tag = true := by decide +kernel

theorem bridgeless : Bridgeless edges :=
  no_bridges balance (by decide +kernel)

theorem cyclic : CyclicallyFourConnected edges :=
  four_connected connected (by decide +kernel) balance (by decide +kernel)

theorem no_tait : ¬ TaitColorable graph := by
  obtain ⟨L,sf⟩ := rank_four.2.1
  intro h
  exact (sumFree_iff_kernel_avoids L).mp sf 0
    ((tait_colourable_iff_zero_forbidden _ (by unfold DistinctStars; decide +kernel)).mp h)
    L.read_zero

end Record22

namespace Record26

def edges : List (Edge 26) :=
  [(0,4),(2,4),(3,5),(4,5),(2,7),(3,7),(6,7),
  (0,8),(3,8),(2,9),(8,9),(1,11),(9,11),(10,11),
  (0,12),(6,13),(12,13),(1,14),(5,14),(14,15),(15,16),
  (12,17),(6,18),(10,19),(16,20),(18,20),(17,21),(19,21),
  (20,21),(16,22),(17,22),(18,23),(19,23),(22,23),(1,24),
  (13,24),(10,25),(15,25),(24,25)]

theorem labels :
    edges.map (fun e => (e.1.val,e.2.val)) = (decodeSmall graph6).2 := by decide +kernel

theorem cubic : Cubic edges := by unfold Cubic; decide +kernel

theorem girth : Girth edges 5 :=
  girth_of_check [(0,4),(3,5),(4,5),(0,8),(3,8)]
    (by decide +kernel) (by decide +kernel)

/-- Each bit records membership in one fundamental cycle. -/
private def tags : List (BitVec 14) :=
  [10303,14,1,10289,6,2,4,4187,3,8,4184,16,
  4176,4160,14436,772,15108,2064,10288,8224,32,864,768,64,
  128,256,1472,1088,384,160,1696,512,1024,1536,2048,14336,
  4096,8192,12288]

private def tag (e : Edge 26) := tags[edges.idxOf e]!

theorem connected : Connected edges :=
  tree_sound 0 [4,2,5,3,7,6,8,9,11,1,10,12,13,14,15,16,17,18,19,20,21,22,23,24,25]
    (by decide +kernel)

private theorem balance : balanced edges tag = true := by decide +kernel

theorem bridgeless : Bridgeless edges :=
  no_bridges balance (by decide +kernel)

theorem cyclic : CyclicallyFourConnected edges :=
  four_connected connected (by decide +kernel) balance (by decide +kernel)

theorem no_tait : ¬ TaitColorable graph := by
  obtain ⟨L,sf⟩ := rank_four.2.1
  intro h
  exact (sumFree_iff_kernel_avoids L).mp sf 0
    ((tait_colourable_iff_zero_forbidden _ (by unfold DistinctStars; decide +kernel)).mp h)
    L.read_zero

end Record26

end HomologicalSnark.Catalogue
