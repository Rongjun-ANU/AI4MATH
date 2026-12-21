import HomologicalSnark.HoGCoordinates

/-! The minimum combined support of eight nonzero kernel elements.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.NamedExamples.HoG
open Presentation

def weight (x : Mask) := ((List.finRange 30).filter (fun e => x.getLsbD e.val)).length

/-- A nonzero word of weight less than ten saves this many positions
relative to a ten-edge support. Heavier words save none. -/
def deficit (x : Mask) := if x = 0 then 0 else 10 - weight x

def cost (xs : List Mask) := (xs.map deficit).sum

private theorem cost_le {xs ys : List Mask} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    cost xs ≤ cost ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp nd
    have bound : cost xs ≤ cost (ys.erase x) :=
      ih tail (fun z hz => (List.mem_erase_of_ne
        (show z ≠ x from fun e => notin (e ▸ hz))).mpr (sub (List.mem_cons_of_mem _ hz)))
    have eq := ((List.perm_cons_erase (sub List.mem_cons_self)).map deficit).sum_nat
    unfold cost at *
    rw [eq]
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem cost_lower (xs : List Mask) (nz : ∀ x ∈ xs, x ≠ 0) :
    10 * xs.length ≤ (xs.map weight).sum + cost xs := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih =>
    have h := ih (fun y hy => nz y (List.mem_cons_of_mem x hy))
    have e : deficit x = 10 - weight x := ite_eq_right (nz x List.mem_cons_self)
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons,e] at *
    omega

def eightWords : List Mask :=
  [0xd03,0x7a,0x19a0c,0xd79,0x1ef00000,0x1970f,0x19a76,0x35a5a000]

theorem weight_attained :
    ∃ (L : Coloring) (xs : List Mask), L.SumFreeImage ∧ xs.Nodup ∧ xs.length = 8 ∧
      (∀ x ∈ xs, hog20.IsCycle x ∧ x ≠ 0 ∧ L.read x = 0) ∧ (xs.map weight).sum = 63 := by
  refine ⟨extension 0,eightWords,extension_sum_free _,by decide +kernel,by decide +kernel,?_,
    by decide +kernel⟩
  have test : (eightWords.all fun x => x != 0 && (kernelList 0).contains x) = true :=
    by decide +kernel
  simp only [List.all_eq_true,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] at test
  intro x hx
  obtain ⟨nz,mem⟩ := test x hx
  have hc := kernel_cycle _ mem
  exact ⟨hc,nz,(extension_kernel _ hc).mpr mem⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem max_deficit (k : Color) : cost (kernelList k) ≤ 17 := by
  have test : ((vectors 4).all fun i => decide (cost (kernelList i) ≤ 17)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp test k (mem_vectors _))

/-- Every eight distinct nonzero words in the kernel of an admissible map
have combined support at least 63. This exceeds the sixty edge sides. -/
theorem weight_bound (L : Coloring) (sf : L.SumFreeImage) (xs : List Mask)
    (nd : xs.Nodup) (len : xs.length = 8)
    (hx : ∀ x ∈ xs, hog20.IsCycle x ∧ x ≠ 0 ∧ L.read x = 0) :
    63 ≤ (xs.map weight).sum := by
  obtain ⟨k,hk⟩ := kernel_index sf
  have sub : xs ⊆ kernelList k := fun x h => (hk x (hx x h).1).mp (hx x h).2.2
  have hi := Nat.le_trans (cost_le nd sub) (max_deficit k)
  have lo := cost_lower xs (fun x h => (hx x h).2.1)
  omega

end HomologicalSnark.NamedExamples.HoG
