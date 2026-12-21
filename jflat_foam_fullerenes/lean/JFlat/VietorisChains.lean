/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.NerveEvaluation

/-! Augmented chains on words of points. All coefficients are integers.
Using words lets us put a cone on an arbitrary finite chain without
making any choice of orientation for the ambient space. -/

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
noncomputable section
open Set Topology Rays
open scoped Classical

abbrev Word := List XYZ
abbrev Chains := Word →₀ ℤ
abbrev Op := Chains →ₗ[ℤ] Chains

def pt (w : Word) : Chains := Finsupp.single w 1
def extend (f : Word → Chains) : Op := Finsupp.linearCombination ℤ f

@[simp] theorem run (f : Word → Chains) (w : Word) : extend f (pt w) = f w := by
  simp [extend,pt]

variable {x y : XYZ} {w v u : Word} {c b : Chains} {A B C : Op}

theorem atom (h : pt w v ≠ 0) : v = w := by
  by_contra n
  exact h (by simp [pt,Ne.symm n])

theorem expand (c : Chains) : ∑ w ∈ c.support, c w • pt w = c := by
  simpa [pt,Finsupp.smul_single,Finsupp.sum] using Finsupp.sum_single c

theorem spread (A : Op) (h : A c v ≠ 0) : ∃ w, c w ≠ 0 ∧ A (pt w) v ≠ 0 := by
  by_contra! k
  apply h
  conv_lhs => rw [← expand c]
  rw [map_sum,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun w m => by
    rw [map_smul,Finsupp.smul_apply,k w (Finsupp.mem_support_iff.mp m),smul_zero]

theorem agree (c : Chains) (h : ∀ w, c w ≠ 0 → A (pt w) = B (pt w)) : A c = B c := by
  conv_lhs => rw [← expand c]
  conv_rhs => rw [← expand c]
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun w m => by
    rw [map_smul,map_smul,h w (Finsupp.mem_support_iff.mp m)]

theorem diff (h : (c - b) w ≠ 0) : c w ≠ 0 ∨ b w ≠ 0 := by
  by_contra! k
  exact h (by simp [k.1,k.2])

def cone (x : XYZ) : Op := extend fun w => pt (x::w)

@[simp] theorem attach (x : XYZ) (w : Word) : cone x (pt w) = pt (x::w) := run _ _

theorem tip (h : cone x c v ≠ 0) : ∃ w, c w ≠ 0 ∧ v = x::w := by
  obtain ⟨w,g,k⟩ := spread _ h
  exact ⟨w,g,atom (by simpa only [attach] using k)⟩

def faces : Word → Chains
  | [] => 0
  | x::w => pt w - cone x (faces w)

def d : Op := extend faces

@[simp] theorem blank : d (pt []) = 0 := run _ _

theorem remove (x : XYZ) (w : Word) :
    d (pt (x::w)) = pt w - cone x (d (pt w)) := by
  simp only [d,run,faces]

theorem contraction (x : XYZ) (c : Chains) : d (cone x c) = c - cone x (d c) := by
  change (d.comp (cone x)) c = (LinearMap.id - (cone x).comp d : Op) c
  apply agree
  intro w _
  simp only [LinearMap.comp_apply,attach,LinearMap.sub_apply,LinearMap.id_apply,remove]

theorem square (c : Chains) : d (d c) = 0 := by
  change (d.comp d) c = (0 : Op) c
  apply agree
  intro w h
  clear h
  change d (d (pt w)) = 0
  induction w with
  | nil => simp
  | cons x w ih => rw [remove,map_sub,contraction,ih,map_zero,sub_zero,sub_self]

theorem face (h : d (pt w) v ≠ 0) : v.Sublist w ∧ v.length + 1 = w.length := by
  induction w generalizing v with
  | nil => simp at h
  | cons x w ih =>
    rw [remove] at h
    rcases diff h with e|e
    · rw [atom e]
      exact ⟨List.sublist_cons_self ..,rfl⟩
    obtain ⟨u,t,rfl⟩ := tip e
    obtain ⟨k,j⟩ := ih t
    exact ⟨k.cons_cons x,by simp [j]⟩

def Graded (A : Op) := ∀ w v, A (pt w) v ≠ 0 → v.length = w.length

def Commutes (A : Op) := ∀ c, d (A c) = A (d c)

theorem Graded.comp (a : Graded A) (b : Graded B) : Graded (A.comp B) := by
  intro w v k
  obtain ⟨u,h,e⟩ := spread A k
  exact (a _ _ e).trans (b _ _ h)

theorem Commutes.comp (a : Commutes A) (b : Commutes B) : Commutes (A.comp B) := by
  intro c
  rw [LinearMap.comp_apply,a,b,LinearMap.comp_apply]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
