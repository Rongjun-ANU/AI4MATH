/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortWeb

/-! The unbounded smoothing coincides with the executable two-pair
splice on the active labels of its array. Each port meets the rest,
so no free circle is discarded in these two smoothings. -/
namespace JFlat.Disk.Transfer

namespace Table

def step (t : Array ℕ) (a b : ℕ) :=
  t.map fun z => if z == t[a]! || z == t[b]! then min t[a]! t[b]! else z

theorem read_step {t : Array ℕ} {e : ℕ} (he : e < t.size) (a b : ℕ) :
    (step t a b)[e]! = fuse t[a]! t[b]! t[e]! := by
  unfold step
  rw [getElem!_pos _ _ (by simpa using he),Array.getElem_map,getElem!_pos t e he]
  simp only [fuse,Bool.or_eq_true,beq_iff_eq]

theorem read_range {e : ℕ} (he : e < 46) : (Array.range 46)[e]! = e := by
  rw [getElem!_pos _ _ (by simpa using he),Array.getElem_range]

def pair (a b c d : ℕ) := step (step (Array.range 46) a b) c d

theorem read_pair {a b c d e : ℕ} (ha : a < 46) (hb : b < 46)
    (hc : c < 46) (hd : d < 46) (he : e < 46) :
    (pair a b c d)[e]! = weld a b c d e := by
  unfold pair
  rw [read_step (by simpa [step] using he),
    read_step (by simpa using hc),read_step (by simpa using hd),read_step (by simpa using he),
    read_range ha,read_range hb,read_range hc,read_range hd,read_range he]
  rfl

theorem splice_form (w : Web) (a b c d : ℕ) :
    splice w [(a,b),(c,d)] =
      let f := fun e : ℕ => (pair a b c d)[e]!
      let z := relabel w f
      (z,([f a,f c].eraseDups).filter fun e => !(z.any fun v => (labels v).contains e)) := by
  rfl

end Table

theorem splice_eq {w : Web} {a b c d : ℕ} (ha : a ∈ edges w) (hb : b ∈ edges w)
    (hc : c ∈ edges w) (hd : d ∈ edges w) (size : ∀ e ∈ edges w, e < 46) :
    splice w [(a,b),(c,d)] = (relabel w (weld a b c d),[]) := by
  let f := fun e : ℕ => (Table.pair a b c d)[e]!
  have t (e : ℕ) (h : e ∈ edges w) : f e = weld a b c d e :=
    Table.read_pair (size _ ha) (size _ hb) (size _ hc) (size _ hd) (size _ h)
  rw [Table.splice_form]
  refine Prod.ext ?_ ?_
  · apply List.map_congr_left
    intro v k
    obtain ⟨i,j,l⟩ := active k
    exact Prod.ext (t _ i) (Prod.ext (t _ j) (t _ l))
  · apply List.filter_eq_nil_iff.mpr
    intro e h
    have m : e ∈ edges (relabel w f) := by
      have k := List.mem_eraseDups.mp h
      change e ∈ [f a,f c] at k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at k
      rcases k with rfl|rfl
      · exact in_relabel f _ ha
      · exact in_relabel f _ hc
    obtain ⟨v,k,l⟩ := active_iff.mp m
    have p : (relabel w f).any (fun v => (labels v).contains e) = true :=
      List.any_eq_true.mpr ⟨v,k,List.contains_iff_mem.mpr l⟩
    change ¬(!(relabel w f).any (fun v => (labels v).contains e)) = true
    rw [p]
    decide

end JFlat.Disk.Transfer
