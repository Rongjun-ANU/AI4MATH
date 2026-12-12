import HomologicalSnark.Certificates
import HomologicalSnark.Incidence

/-! Parity consequences of saturation and the sharpness case of Theorem 4.1.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark
open Presentation

def evenSupport (x : BitVec m) : Prop := parity (List.finRange m) x = false

def Saturated (G : Presentation m) : Prop :=
  ∀ z, G.Forbidden z ↔ G.IsCycle z ∧ z ≠ 0 ∧ evenSupport z

/-- With only one nonzero kernel element, its total edge parity decides sum-freeness. -/
theorem one_kernel_boundary {G : Presentation m} (sat : Saturated G) (L : G.CycleMap r)
    {b : BitVec m} (cycle : G.IsCycle b) (nz : b ≠ 0)
    (kernel : ∀ z, G.IsCycle z → (L.read z = 0 ↔ z = 0 ∨ z = b)) :
    L.SumFreeImage ↔ ¬ evenSupport b := by
  rw [sumFree_iff_kernel_avoids]
  constructor
  · intro avoids even
    exact avoids _ ((sat _).mpr ⟨cycle, nz, even⟩) ((kernel b cycle).mpr (Or.inr rfl))
  · intro odd z forbidden killed
    obtain ⟨hc, nonzero, even⟩ := (sat z).mp forbidden
    rcases (kernel z hc).mp killed with hz | rfl
    · exact nonzero hz
    · exact odd even

/-- Two distinct nonzero kernel cycles force a nonzero even kernel cycle. -/
theorem two_kernel_cycles {G : Presentation m} (sat : Saturated G) (L : G.CycleMap r)
    {x y : BitVec m} (cx : G.IsCycle x) (cy : G.IsCycle y) (nx : x ≠ 0) (ny : y ≠ 0)
    (ne : x ≠ y) (kx : L.read x = 0) (ky : L.read y = 0) : ¬ L.SumFreeImage := by
  intro sf
  have avoids := (sumFree_iff_kernel_avoids L).mp sf
  cases px : parity (List.finRange m) x with
  | false => exact avoids x ((sat x).mpr ⟨cx, nx, px⟩) kx
  | true =>
    cases py : parity (List.finRange m) y with
    | false => exact avoids y ((sat y).mpr ⟨cy, ny, py⟩) ky
    | true =>
      have nz : x ^^^ y ≠ 0 := fun h => ne (BitVec.xor_eq_zero_iff.mp h)
      have even : evenSupport (x ^^^ y) := by simp [evenSupport, parity_xor, px, py]
      apply avoids _ ((sat _).mpr ⟨xor_isCycle cx cy, nz, even⟩)
      rw [L.read_xor cx cy, kx, ky]
      exact BitVec.eq_of_toNat_eq (by simp)

/-- Three spokes per petal, a cyclic b-link, and two other links with a seam swap. -/
def flowerEdges (k : Nat) : List (Nat × Nat) :=
  (List.range k).flatMap fun i =>
    let b := k + i
    let c := 2*k + i
    let d := 3*k + i
    [(i,b),(i,c),(i,d),(b,k + (i+1)%k),
     (c,if i+1 < k then c+1 else 3*k),(d,if i+1 < k then d+1 else 2*k)]

def flowerThree : Presentation 18 := ⟨[
  (0,1,2),(6,7,8),(12,13,14),(0,3,15),(3,6,9),(9,12,15),
  (1,4,17),(4,7,10),(10,13,16),(2,5,16),(5,8,11),(11,14,17)]⟩

theorem flowerThree_incidence : incidenceMatches flowerThree 12 (flowerEdges 3) = true := by decide

def tripleSums (fs : List (BitVec m)) : List (BitVec m) :=
  (fs.flatMap fun a => fs.flatMap fun b => fs.map fun c => a ^^^ b ^^^ c).eraseDups

private theorem mem_tripleSums (fs : List (BitVec m)) (z : BitVec m) :
    z ∈ tripleSums fs ↔ ∃ a ∈ fs, ∃ b ∈ fs, ∃ c ∈ fs, a ^^^ b ^^^ c = z := by
  simp only [tripleSums, List.mem_eraseDups, List.mem_flatMap, List.mem_map]

def flowerThreeForbidden := tripleSums (enumerateFactors flowerThree.stars)

def flowerThreeEvenNonzero := (enumerateCycles flowerThree.stars).filter fun x =>
  x != 0 && !(parity (List.finRange 18) x)

private theorem flowerThree_covered : support flowerThree.stars = BitVec.allOnes 18 := by decide

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem flowerThree_factors_sound :
    ∀ x ∈ enumerateFactors flowerThree.stars, flowerThree.Factor x := by
  have h : (enumerateFactors flowerThree.stars).all (fun x => flowerThree.stars.all
    (fun s => s.pairs.contains (x &&& s.mask))) = true := by decide +kernel
  simpa only [List.all_eq_true, List.contains_iff_mem, Factor] using h

private theorem flowerThree_cycles_sound :
    ∀ x ∈ enumerateCycles flowerThree.stars, flowerThree.IsCycle x := by
  have h : (enumerateCycles flowerThree.stars).all (fun x => flowerThree.stars.all
    (fun s => (0 :: s.pairs).contains (x &&& s.mask))) = true := by decide +kernel
  simpa only [List.all_eq_true, List.contains_iff_mem, IsCycle] using h

theorem flowerThree_forbidden_exact (z : BitVec 18) :
    z ∈ flowerThreeForbidden ↔ flowerThree.Forbidden z := by
  rw [flowerThreeForbidden, mem_tripleSums]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, eq⟩
    exact ⟨a, b, c, flowerThree_factors_sound a ha, flowerThree_factors_sound b hb,
      flowerThree_factors_sound c hc, eq⟩
  · rintro ⟨a, b, c, ha, hb, hc, eq⟩
    exact ⟨a, factor_mem_enumeration flowerThree_covered ha, b, factor_mem_enumeration
      flowerThree_covered hb, c, factor_mem_enumeration flowerThree_covered hc, eq⟩

theorem flowerThree_even_exact (z : BitVec 18) :
    z ∈ flowerThreeEvenNonzero ↔ flowerThree.IsCycle z ∧ z ≠ 0 ∧ evenSupport z := by
  simp only [flowerThreeEvenNonzero, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
    Bool.not_eq_true', evenSupport]
  exact ⟨fun ⟨h, tail⟩ => ⟨flowerThree_cycles_sound z h, tail⟩,
    fun ⟨h, tail⟩ => ⟨cycle_mem_enumeration flowerThree_covered h, tail⟩⟩

/-- Both lists denote exactly the mathematical sets by the preceding two theorems. -/
theorem flowerThree_sharpness :
    flowerThreeForbidden.length = 54 ∧ flowerThreeEvenNonzero.length = 63 ∧
    flowerThreeForbidden.Nodup ∧ flowerThreeEvenNonzero.Nodup := by
  decide +kernel

end HomologicalSnark
