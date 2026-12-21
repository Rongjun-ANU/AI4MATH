/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Gauge
import JFlat.Rims

/-! Integer endpoint checks entail equalities of sets of points in
three-space, including every non-vertex point of an edge. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Rays

def point (x : Vec) : XYZ := (x.1,x.2.1,x.2.2)
def mix (u v : XYZ) (t : ℝ) : XYZ := (1-t) • u + t • v
def line (e : Edge) := mix (point e.1) (point e.2) '' Icc (0:ℝ) 1
def trace (l : List Edge) : Set XYZ := {y | ∃ e ∈ l, y ∈ line e}
def drawing (w : Web) : Set XYZ := {y | ∃ e ∈ edges w, y ∈ line (endpoints w e)}

theorem reverse_line (x y : Vec) : line (x,y) = line (y,x) := by
  ext p
  constructor <;> rintro ⟨t,⟨l,u⟩,rfl⟩ <;>
    exact ⟨1-t,⟨by linarith,by linarith⟩,by simp [mix,add_comm]⟩

theorem line_of_same {e : Edge} {x y : Vec} (h : same e x y = true) :
    line e = line (x,y) := by
  simp only [same,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|rfl
  · rfl
  · exact reverse_line _ _

theorem cut (x y z : Vec) (e : mul 4 z = plus (mul 3 x) y) :
    line (x,z) ∪ line (z,y) = line (x,y) := by
  have q : point z = mix (point x) (point y) (1/4) := by
    simp only [mul,plus,Prod.mk.injEq] at e
    obtain ⟨a,b,c⟩ := e
    have a' : (4:ℝ)*z.1 = 3*x.1 + y.1 := by exact_mod_cast a
    have b' : (4:ℝ)*z.2.1 = 3*x.2.1 + y.2.1 := by exact_mod_cast b
    have c' : (4:ℝ)*z.2.2 = 3*x.2.2 + y.2.2 := by exact_mod_cast c
    ext <;> simp [point,mix] <;> linarith
  have l (t : ℝ) : mix (point x) (point z) t = mix (point x) (point y) (t/4) := by
    rw [q]; ext <;> simp [mix] <;> ring
  have r (t : ℝ) : mix (point z) (point y) t = mix (point x) (point y) ((1+3*t)/4) := by
    rw [q]; ext <;> simp [mix] <;> ring
  ext p
  constructor
  · rintro (⟨t,⟨a,b⟩,rfl⟩|⟨t,⟨a,b⟩,rfl⟩)
    · exact ⟨t/4,⟨by linarith,by linarith⟩,(l t).symm⟩
    · exact ⟨(1+3*t)/4,⟨by linarith,by linarith⟩,(r t).symm⟩
  · rintro ⟨t,⟨a,b⟩,rfl⟩
    by_cases u : t ≤ 1/4
    · exact Or.inl ⟨4*t,⟨by linarith,by linarith⟩,by
        simpa only [show 4*t/4 = t by ring] using l (4*t)⟩
    · exact Or.inr ⟨(4*t-1)/3,⟨by linarith,by linarith⟩,by
        simpa only [show (1+3*((4*t-1)/3))/4 = t by ring] using r ((4*t-1)/3)⟩

theorem pieces {x y : Vec} {e f : Edge} (h : splitAtQuarter x y e f = true) :
    line e ∪ line f = line (x,y) := by
  simp only [splitAtQuarter,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨k,⟨a,b⟩|⟨a,b⟩⟩ := h
  · rw [line_of_same a,line_of_same b,cut _ _ _ k]
  · rw [union_comm,line_of_same a,line_of_same b,cut _ _ _ k]

theorem joined {v : Edge} {l : List Edge} (h : joinsEdge v l = true) :
    trace l = line v := by
  match l with
  | [] => contradiction
  | [e] =>
    have r : trace [e] = line e := by ext; simp [trace]
    rw [r]; exact line_of_same h
  | [e,f] =>
    have r : trace [e,f] = line e ∪ line f := by ext; simp [trace,or_and_right,exists_or]
    rw [r]
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact pieces h
    · exact (pieces h).trans (reverse_line _ _)
  | _::_::_::_ => contradiction

end
end JFlat.Disk.Spherical.Fixed
