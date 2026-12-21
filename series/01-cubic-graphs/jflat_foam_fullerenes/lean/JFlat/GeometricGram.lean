/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.FramePaths
import JFlat.MatrixCells

/-! Read every selected Gram bit from the component colorings
on joined polyhedral carriers. At a divided column the records
belong to its numerator. Its evaluation at one survives division,
while the constant-term statement requires a homogeneous lift. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Roots

variable {t : Frame} {j n : Nat} {a : Bits} {d : Quad} {s : Square}
  {K : Type} [Field K] (r : Roots K)

structure Rows (t : Frame) (j n : Nat) : Prop where
  colors : t.input.colors[j]! = enumerate t.input.web[j]!
  supported : ∀ i : Fin n, Supported t.input.web[j]! (j == 0) (t.original j i.val)
  observe : ∀ i : Fin n, t.v j i.val = t.observe j (t.original j i.val)

theorem rows_of_test (h : inFrame t j n = true) : Rows t j n := by
  simp only [inFrame,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,
    List.all_eq_true,appears_iff,decide_eq_true_eq] at h
  exact ⟨h.1.2,fun i => ⟨h.1.1,(h.2 i (List.mem_finRange i)).1.2,
    (h.2 i (List.mem_finRange i)).1.1⟩,fun i => (h.2 i (List.mem_finRange i)).2⟩

namespace Rows
variable (H : Rows t j n)

theorem grading (i : Fin n) (u : Supported.Index (t.original j i.val)) :
    degree ((H.supported i).atlas u).grid u.val.dots =
      (t.v j i.val).degree + (if (t.original j i.val).divide then 6 else 0) ∧
    u.val.dots ∈ dots (u.val.path.countP fun z => z.r.length == 2) := by
  rw [H.observe i]
  exact (H.supported i).grading u

def records (i k : Fin n) := (H.supported k).records (H.supported i)

theorem permutation (i k : Fin n) :
    (H.records i k).Perm (Roots.cut t.input.colors[j]!.size (lists t j k.val) (lists t j i.val)) :=
  (H.supported k).records_perm (H.supported i) t.input j H.colors

end Rows

def measured (xs : List Term) (degree : Int) (bit : Bool) : Prop :=
  let total := (xs.map r.closedTerm).sum
  (∀ x ∈ xs, x.even) ∧
  (if degree = 0 then total else 0) = (if bit then 1 else 0) ∧
  ∀ q : ℕ →₀ F, Homogeneous q degree → total = (if unitValue q = 0 then 0 else 1) →
    q 0 = if bit then 1 else 0

theorem measured_perm {xs : List Term} {x y : Fibers} {degree : Int} {bit : Bool}
    (perm : xs.Perm (Roots.cut n x y)) (test : r.Filtered n x y degree bit) :
    measured r xs degree bit := by
  unfold measured
  rw [(perm.map r.closedTerm).sum_eq]
  exact ⟨fun v hv => test.1 v (perm.mem_iff.mp hv),test.2⟩

def PhysicalGram (t : Frame) (j n : Nat) (a : Bits) : Prop :=
  ∃ H : Rows t j n, ∀ i k : Fin n,
    measured r (H.records i k) ((t.v j k.val).degree + (t.v j i.val).degree)
      ((bitsAt a k.val).testBit i.val)

theorem gram_of_rows (ok : inFrame t j n = true) (gram : r.GramSum t j n a) :
    PhysicalGram r t j n a :=
  ⟨rows_of_test ok,fun i k => measured_perm r ((rows_of_test ok).permutation i k) (gram i k)⟩

structure PhysicalGrams (t : Frame) (d : Quad) (s : Square) : Prop where
  l0 : PhysicalGram r t 0 d.a s.g[0]!
  l1 : PhysicalGram r t 1 d.b s.g[1]!
  k0 : PhysicalGram r t 2 d.c s.g[2]!
  k1 : PhysicalGram r t 3 d.d s.g[3]!

theorem grams_of_blocks (checked : allRows t d = true) (g : r.Blocks t d s) :
    PhysicalGrams r t d s := by
  simp only [allRows,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨x,y⟩,z⟩,u⟩ := checked
  exact ⟨gram_of_rows r x g.g0,gram_of_rows r y g.g1,gram_of_rows r z g.g2,
    gram_of_rows r u g.g3⟩

theorem grams_c30 :
    ∃ t s, cFrame = some t ∧ c30FromRotation = some s ∧ PhysicalGrams r t cDims s := by
  obtain ⟨t,s,q,e,g⟩ := r.blocks_c30
  have h := (Bool.and_eq_true_iff.mp sampled_replay).1
  rw [q] at h
  exact ⟨t,s,q,e,grams_of_blocks r h g⟩

theorem grams_w4 :
    ∃ raw t u z, wFrames = some (raw,t,u) ∧ w4FromRotation = some z ∧
      PhysicalGram r raw 0 180 z.base[0]! ∧
      PhysicalGrams r t wSmall z.small ∧ PhysicalGrams r u wDims z.one := by
  obtain ⟨raw,t,u,z,q,e,g,f⟩ := r.blocks_w4
  have h := (Bool.and_eq_true_iff.mp sampled_replay).2
  rw [q] at h
  change (inFrame raw 0 180 && allRows t wSmall && allRows u wDims) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  exact ⟨raw,t,u,z,q,e,gram_of_rows r a (r.raw_sum q e),grams_of_blocks r b g,
    grams_of_blocks r c f⟩

end
end JFlat.Disk.Spherical.Fixed
