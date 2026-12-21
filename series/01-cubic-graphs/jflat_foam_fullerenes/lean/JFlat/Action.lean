/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Weights
import JFlat.Interfaces

namespace JFlat.Disk.Roots
noncomputable section
open Interface
variable {K : Type} [Field K] (r : Roots K)

def entries (v : Column) : ℕ → K := fun i => r.val v.entries[i]!

def clean (n : ℕ) (v : Column) : Prop :=
  v.entries.size = n ∧ v = column v.degree v.entries ∧ ∀ i : ℕ, v.entries[i]! < 4

theorem root_lt (q : ℤ) : root q < 4 := by unfold root; omega

def summand (x : ℕ → K) (i : ℕ) (e : Link) : K :=
  if e.dst = i then r.w ^ middleEuler e.ends 1 * (r.w+1) ^ middleEuler e.ends 2 * x e.src else 0

def action (a : Input) (j : ℕ) (x : ℕ → K) (i : ℕ) : K :=
  ((interfaces a j).map (r.summand x i)).sum

theorem factor (e : Link) :
    r.val e.encode.factor = r.w ^ middleEuler e.ends 1 * (r.w+1) ^ middleEuler e.ends 2 := by
  have two : r.w ^ (2 : ℤ) = r.w+1 := by rw [zpow_ofNat,pow_two,r.square]
  unfold Link.encode Link.exponent
  rw [r.power,zpow_add₀ r.nonzero,zpow_mul,two]

theorem step_at (v : Column) (b : Bits) (e : Link) (i : ℕ) (h : i < b.size) :
    (step v b e.encode)[i]! =
      if e.dst = i then prod4 e.encode.factor v.entries[e.src]! else b[i]! := by
  unfold step
  rw [getElem!_pos _ _ (by simpa using h),Array.getElem_setIfInBounds h,getElem!_pos b i h]
  rfl

/-- On a list with distinct destinations each write contributes one
summand. The accumulator must be zero on destinations still to come. -/
theorem folded {v : Column} (hv : ∀ i : ℕ, v.entries[i]! < 4)
    (l : List Link) (nd : (l.map Link.dst).Nodup) (b : Bits) (i : ℕ)
    (hi : i < b.size) (smallB : b[i]! < 4) (blank : i ∈ l.map Link.dst → b[i]! = 0) :
    let z := (l.map Link.encode).foldl (step v) b
    z[i]! < 4 ∧ r.val z[i]! = r.val b[i]! + (l.map (r.summand (r.entries v) i)).sum := by
  induction l generalizing b with
  | nil => simp [smallB]
  | cons e l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    let b' := step v b e.encode
    have ht : i < b'.size := by simpa [b',step] using hi
    have u := step_at v b e i hi
    by_cases eq : e.dst = i
    · have zero : b[i]! = 0 := blank (by simp [eq])
      have bound : e.encode.factor < 4 := root_lt _
      have p := r.mul bound (hv e.src)
      rw [ite_eq_left eq] at u
      have no : i ∉ l.map Link.dst := eq ▸ ne
      obtain ⟨s,y⟩ := ih nd b' ht (u.symm ▸ p.1) (fun h => (no h).elim)
      refine ⟨s,?_⟩
      rw [show b' = step v b e.encode from rfl] at y
      rw [u,p.2,r.factor] at y
      simpa only [List.map_cons,List.foldl_cons,List.sum_cons,zero,
        show r.val 0 = 0 from rfl,zero_add,summand,ite_eq_left eq,entries] using y
    · rw [ite_eq_right eq] at u
      have same : b'[i]! = b[i]! := u
      obtain ⟨s,y⟩ := ih nd b' ht (same.symm ▸ smallB)
        (fun h => same.trans (blank (List.mem_cons_of_mem _ h)))
      refine ⟨s,?_⟩
      rw [same] at y
      simpa only [List.map_cons,List.foldl_cons,List.sum_cons,summand,ite_eq_right eq,zero_add,b'] using y

theorem saddle_action {t : Frame} {j : ℕ} (h : check t j = true) {v : Column}
    (hv : clean t.input.colors[j]!.size v) :
    clean t.input.colors[(j+1)%4]!.size (t.saddle j v) ∧
      (t.saddle j v).degree = v.degree + shift[j]! ∧
      ∀ i < t.input.colors[(j+1)%4]!.size,
        r.entries (t.saddle j v) i = r.action t.input j (r.entries v) i := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold Frame.saddle
  rw [move_eq,h.1.1.1]
  let n := t.input.colors[(j+1)%4]!.size
  let l := interfaces t.input j
  let z := (l.map Link.encode).foldl (step v) (zeros n)
  have size : z.size = n := by simp [z,step_size,zeros]
  have spec (i : ℕ) (hi : i < n) :
      z[i]! < 4 ∧ r.val z[i]! = r.action t.input j (r.entries v) i := by
    have hn : i < (zeros n).size := by simpa [zeros] using hi
    have zero : (zeros n)[i]! = 0 := by rw [getElem!_pos (zeros n) i hn]; simp [zeros]
    have f := r.folded hv.2.2 l h.1.1.2 (zeros n) i hn (by rw [zero]; decide) (fun _ => zero)
    simpa only [zero,show r.val 0 = 0 from rfl,zero_add,z,l,action] using f
  refine ⟨⟨size,rfl,?_⟩,rfl,fun i hi => (spec i hi).2⟩
  intro i
  change z[i]! < 4
  by_cases hi : i < n
  · exact (spec i hi).1
  · rw [getElem!_neg _ _ (by rw [size]; exact hi)]
    decide

end
end JFlat.Disk.Roots
