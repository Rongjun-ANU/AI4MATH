-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.AllRows
import FiveCDC.Satellites
import FiveCDC.Orbit

namespace FiveCDC.J
open Graph Parallel
theorem all_isolated (x : State (code star)) :
    Alone x ↔ ∃ i, x = point i :=
  exhaust_family Alone point four_isolated.1 four_isolated.2 isolated_count x
theorem isolated_orbit (x : State (code star)) : Alone x ↔ Orbit x :=
  (all_isolated x).trans (orbit_iff x).symm
end FiveCDC.J

namespace FiveCDC.B1
open Graph Parallel
open scoped Classical
theorem size_satellite (b : Sheet) : size (part (pt b 0)) = 25 := by
  obtain ⟨e,_⟩ := satellite b
  have q := Fintype.card_congr e.symm
  rw [Fintype.card_subtype,Finset.card_filter,Fintype.card_fin] at q
  simpa only [size,eq_comm] using q

theorem all_satellites (x : Cluster (code star)) :
    size x = 25 ↔ ∃ b, x = part (pt b 0) := by
  apply exhaust_family (fun x : Cluster (code star) => size x = 25)
    (fun b => part (pt b 0)) distinct_components size_satellite
  trans frequency (code star) 25
  · rw [Fintype.card_subtype,Finset.card_filter]; rfl
  rw [components.frequency_eq]
  decide +kernel

theorem classification (x : Cluster (code star)) (h : size x = 25) :
    ∃ f : Node ≃ {y : State (code star) // x = part y},
      ∀ u v, Adj (f u).val (f v).val ↔ P.incidenceB u v = true := by
  obtain ⟨b,rfl⟩ := (all_satellites x).mp h
  exact satellite b
end FiveCDC.B1

namespace FiveCDC.Bipartite
open Graph Parallel

def emptySlots (r : Fin 8) :=
  Graph.addAll (fun i : Col => if ∀ e : E, (masks e i).testBit r.val = false then 1 else 0)

theorem two_empty : (Finset.univ.filter (fun r : Fin 8 => emptySlots r = 2)).card = 2 := by
  rw [Finset.card_filter,← Graph.sum_eq]
  decide +kernel

theorem empty_count (r : Fin 8) :
    emptySlots r = (Finset.univ.filter fun i => (catalogue r).out.val i = zeroB).card := by
  obtain ⟨s,h⟩ := (state_eq (G := code star) (A := ⟨_,certified.valid r⟩)
    (B := (catalogue r).out)).mp (catalogue r).out_eq.symm
  rw [Finset.card_filter,emptySlots,Graph.sum_eq,← Equiv.sum_comp s]
  apply Finset.sum_congr rfl
  intro i _
  rw [h]
  exact if_congr (show (∀ e : E, (masks e (s i)).testBit r.val = false) ↔
    read masks r.val (s i) = zeroB from ⟨fun t => funext t,fun t => congrFun t⟩) rfl rfl

theorem all_frozen (x : State (code star)) : Alone x := by
  classical
  have v := (Fintype.bijective_iff_injective_and_card (fun y : {y : State (code star) // Alone y} =>
      y.val)).mpr ⟨Subtype.val_injective,isolated_count.trans stateTotal.symm⟩
  obtain ⟨y,rfl⟩ := v.2 x
  exact y.property
end FiveCDC.Bipartite

namespace FiveCDC.S5
open Graph
theorem odd_kappa : SnarkAt star ends 4 ∧ kappa (code star) % 2 = 1 :=
  ⟨snark,by rw [clusters]⟩
end FiveCDC.S5
