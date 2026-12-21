/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RetainedUnion

/-! A closed triangle survives precisely when its interior survives.
The Euler count of a sewn strip can consequently be read using
membership of real vertices, edge midpoints and barycentres. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Set Topology Rays
open scoped Classical

def midpoint (e : Node × Node) := mix e.1.point e.2.point (1/2)

def realEuler (S : List Cell) (T : Set XYZ) : ℤ :=
  ((pool S).countP (fun p => decide (p.point ∈ T)) : ℤ) -
   (bars S).countP (fun e => decide (midpoint e ∈ T)) +
   S.countP (fun A => decide (center A ∈ T))

namespace Triangulated
variable {a : Input} {j : ℕ} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
  {P : Strip a j V W} (B : Triangulated P) (F : Components P.regular → ℕ) (k : ℕ)
include B

theorem retained :
    Fixed.band F (· ≠ k) = {x | ∃ A ∈ scene a j, F (P.face A.owner) ≠ k ∧ x ∈ Closed A} := by
  let _ := P.finite
  rw [← closure_chosen]
  apply Subset.antisymm
  · apply closure_minimal
    · rintro x ⟨h,n⟩
      obtain ⟨A,m,l⟩ := (show x ∈ support (scene a j) from B.carrier ▸ P.subset h)
      exact ⟨A,m,by rwa [B.labels _ m x l h] at n,l⟩
    · let T := {A | A ∈ scene a j ∧ F (P.face A.owner) ≠ k}
      have fin : T.Finite := (scene a j).finite_toSet.subset fun _ m => m.1
      have e : {x | ∃ A ∈ scene a j, F (P.face A.owner) ≠ k ∧ x ∈ Closed A} =
          ⋃ A ∈ T, Closed A := by ext; simp [T,and_assoc]
      rw [e]
      exact fin.isClosed_biUnion fun A _ => (triangle_compact A).isClosed
  · rintro x ⟨A,m,n,l⟩
    let g := mix x (center A)
    have cont : Continuous g := by unfold g mix; fun_prop
    have s : g '' Ioc 0 1 ⊆ chosen F k := by
      rintro _ ⟨t,⟨lo,hi⟩,rfl⟩
      have co : g t ∈ Closed A := closed_mix _ _ _ l (center_mem A) lo.le hi
      have r : g t ∈ P.regular := by rw [B.smooth]; exact along a j B.embedded m l lo hi
      exact ⟨r,by rwa [B.labels _ m _ co r]⟩
    have z : (0:ℝ) ∈ closure (Ioc (0:ℝ) 1) := by rw [closure_Ioc zero_ne_one]; simp
    exact closure_mono s (image_closure_subset_closure_image cont ⟨0,z,by simp [g,mix]⟩)

theorem active_iff {x : XYZ} {L : List Cell} (h : Incident (scene a j) x L) :
    active (F ∘ P.face) k L = true ↔ x ∈ Fixed.band F (· ≠ k) := by
  rw [B.retained F k]
  unfold Incident at h
  simp [active,h,and_assoc,and_left_comm,and_comm]

theorem real_count :
    euler (scene a j) (F ∘ P.face) k = realEuler (scene a j) (Fixed.band F (· ≠ k)) := by
  unfold euler verticesOf sidesOf realEuler
  rw [List.countP_map,List.countP_map]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· - ·) <;> apply congrArg Nat.cast <;> apply List.countP_congr
    · intro p hp
      rw [decide_eq_true_eq]
      exact B.active_iff F k (B.vertices hp).1
    · intro p hp
      rw [decide_eq_true_eq]
      have q : OpenBar p (midpoint p) := ⟨1/2,by norm_num,by norm_num,rfl⟩
      exact B.active_iff F k (B.edges hp q).1
  apply congrArg Nat.cast
  apply List.countP_congr
  intro p hp
  rw [decide_eq_true_eq]
  have q : Interior p (center p) := ⟨1/3,1/3,1/3,by norm_num,by norm_num,by norm_num,
      by norm_num,rfl⟩
  simpa [active] using B.active_iff F k (B.faces hp q).1

end Triangulated
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
