/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.BlockFaces
import JFlat.Separation
import Mathlib.Topology.Order.IntermediateValue

namespace JFlat.Disk.Spherical.Radial
noncomputable section
open Set Rays
variable {b e : Block} {a : Table} {ts : Web} {x y : Coeff}

def radius (a : Table) (x : Coeff) : ℝ := ∑ i ∈ Finset.range a.size, x i

def Ready (a : Table) (b : Block) : Prop :=
  0 < b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ b.lo+1 ∧ b.keys ≠ [] ∧ ∀ i ∈ b.keys, i < a.size

theorem ready (ok : valid a ts = true) (h : b.sane ts = true) : Ready a b := by
  obtain ⟨_,p,q,t,ht,e⟩ := sizes h
  refine ⟨p,by omega,by omega,by intro v; rw [v] at q; simp at q,?_⟩
  intro i hi
  have k := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 t ht
  have r := List.all_eq_true.mp (Bool.and_eq_true_iff.mp k).2 i (e i hi)
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp r).1).1

theorem side_ready (k : Ready a b) (h : e.side = true) (r : e.incl b = true) : Ready a e := by
  obtain ⟨p,_,_,_,f⟩ := k
  obtain ⟨l,_,u⟩ := included.mp r
  simp only [Block.side,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨by omega,by omega,by omega,by intro v; rw [v] at h; simp at h,fun i hi => f i (u i hi)⟩

def Closed (a : Table) (b : Block) : Set Coeff :=
  Icc 0 (fun _ => (b.hi:ℝ)) ∩
    (radius a ⁻¹' Icc (b.lo:ℝ) (b.hi:ℝ) ∩ ⋂ i : ℕ, ⋂ (_ : i ∉ b.keys), {x | x i = 0})

def Inner (a : Table) (b : Block) (x : Coeff) : Prop :=
  x ∈ Closed a b ∧ (∀ i ∈ b.keys, 0 < x i) ∧
    (b.lo = b.hi ∨ ((b.lo:ℝ) < radius a x ∧ radius a x < b.hi))

theorem closed_iff : x ∈ Closed a b ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ b.hi) ∧
    (b.lo:ℝ) ≤ radius a x ∧ radius a x ≤ b.hi ∧ ∀ i ∉ b.keys, x i = 0 := by
  simp only [Closed,mem_inter_iff,mem_Icc,mem_preimage,mem_iInter,mem_ofPred_eq,and_assoc]
  rfl

theorem compact (a : Table) (b : Block) : IsCompact (Closed a b) := by
  have c : Continuous (radius a) := by unfold radius; fun_prop
  exact isCompact_Icc.inter_right ((isClosed_Icc.preimage c).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const))

theorem closed_in_cone (h : b.sane ts = true) : Closed a b ⊆ Cone ts := by
  obtain ⟨_,_,_,t,ht,sub⟩ := sizes h
  intro x hx
  obtain ⟨p,_,_,_,q⟩ := closed_iff.mp hx
  exact ⟨p,t,ht,fun i hi => q i (fun v => hi (sub i v))⟩

theorem mono (e' : e.incl b = true) : Closed a e ⊆ Closed a b := by
  obtain ⟨l,u,f⟩ := included.mp e'
  intro x hx
  obtain ⟨p,q,r,t,k⟩ := closed_iff.mp hx
  have h : (e.hi:ℝ) ≤ b.hi := by exact_mod_cast u
  exact closed_iff.mpr ⟨p,fun i => (q i).trans h,le_trans (by exact_mod_cast l) r,
    t.trans h,fun i hi => k i (fun v => hi (f i v))⟩

theorem contact (he : Ready a e) (u : Inner a e x) (q : x ∈ Closed a b) :
    e.incl b = true := by
  obtain ⟨_,_,l,h,f⟩ := closed_iff.mp q
  obtain ⟨_,_,le,ue,_⟩ := closed_iff.mp u.1
  obtain ⟨_,_,step,_⟩ := he
  refine included.mpr ⟨?_,?_,?_⟩
  · by_contra v
    have lt : (e.lo:ℝ) + 1 ≤ b.lo := by exact_mod_cast Nat.lt_of_not_ge v
    rcases u.2.2 with eq|p
    · have : (e.lo:ℝ) = e.hi := by exact_mod_cast eq
      linarith
    · have : (e.hi:ℝ) ≤ (e.lo:ℝ)+1 := by exact_mod_cast step
      linarith
  · by_contra v
    have lt : (b.hi:ℝ) + 1 ≤ e.hi := by exact_mod_cast Nat.lt_of_not_ge v
    rcases u.2.2 with eq|p
    · have : (e.lo:ℝ) = e.hi := by exact_mod_cast eq
      linarith
    · have : (e.hi:ℝ) ≤ (e.lo:ℝ)+1 := by exact_mod_cast step
      linarith
  · exact fun i hi => by_contra fun v => (u.2.1 i hi).ne' (f i v)

def center (b : Block) : Coeff := fun i =>
  if i ∈ b.keys then (((b.lo:ℝ)+b.hi)/2) / (b.keys.toFinset.card:ℝ) else 0

theorem central (h : Ready a b) : Inner a b (center b) := by
  obtain ⟨p,l,_,ne,s⟩ := h
  let m := ((b.lo:ℝ)+b.hi)/2
  let n := b.keys.toFinset.card
  have pn : 0 < n := Finset.card_pos.mpr (by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨i,List.mem_toFinset.mpr hi⟩)
  have pn' : (1:ℝ) ≤ n := by exact_mod_cast pn
  have le : (b.lo:ℝ) ≤ b.hi := by exact_mod_cast l
  have hp : (0:ℝ) < b.lo := by exact_mod_cast p
  have mp : 0 < m := by unfold m; linarith
  have ub : m ≤ b.hi := by unfold m; linarith
  have dp : 0 < m / n := div_pos mp (by positivity)
  have pos (i : ℕ) (hi : i ∈ b.keys) : center b i = m / n := by simp [center,hi,m,n]
  have z (i : ℕ) (hi : i ∉ b.keys) : center b i = 0 := by simp [center,hi]
  have eq : radius a (center b) = m := by
    have sub : b.keys.toFinset ⊆ Finset.range a.size :=
      fun i hi => Finset.mem_range.mpr (s i (List.mem_toFinset.mp hi))
    unfold radius
    rw [← Finset.sum_subset sub (fun i _ hi => z i (by simpa using hi)),
      Finset.sum_congr rfl (fun i hi => pos i (List.mem_toFinset.mp hi)),Finset.sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)
  refine ⟨closed_iff.mpr ⟨?_,?_,eq.symm ▸ (show (b.lo:ℝ) ≤ m by unfold m; linarith),eq.le.trans ub,z⟩,
    fun i hi => (pos i hi).symm ▸ dp,?_⟩
  · intro i
    by_cases hi : i ∈ b.keys
    · exact dp.le.trans_eq (pos i hi).symm
    · exact (z i hi).ge
  · intro i
    by_cases hi : i ∈ b.keys
    · rw [pos i hi]
      exact (div_le_self mp.le pn').trans ub
    · rw [z i hi]; positivity
  · rw [eq]
    rcases l.eq_or_lt with u|u
    · exact Or.inl u
    · have : (b.lo:ℝ) < b.hi := by exact_mod_cast u
      right; unfold m; constructor <;> linarith

end
end JFlat.Disk.Spherical.Radial
