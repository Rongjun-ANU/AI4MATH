/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPLBox

/-! Build two closed panels and four polygonal stubs by restricting
a single coordinate rectangle. Endpoints index the cuts even if
the labels of two opposite arms agree. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.BallMap (size)
open PL.Cone (ray)
open Exhaust Cells
open scoped Classical

namespace Atlas
variable {S T D V M E : Set Space} {x y : Space}


open PL (Plane)
open Ports (Line Stub Wing Band)
open Terminal (Ends)
variable {w : Web} {R : Sketch} {A B C G : Set Space} {f : Plane → Space}
  {u a b t : ℝ} {α δ β γ ε : ℕ}

theorem in_box (j : u ∈ Icc (0:ℝ) 1) (k : t ∈ Icc (-1:ℝ) 1) :
    (u,t) ∈ box (-1) 1 := ⟨j,k⟩

theorem column_in (j : u ∈ Icc (0:ℝ) 1) : vertical f u a b ⊆ f '' box a b := by
  rintro _ ⟨v,m,rfl⟩
  exact ⟨(u,v),⟨j,m⟩,rfl⟩

theorem row_in (j : t ∈ Icc a b) : horizontal f t ⊆ f '' box a b := by
  rintro _ ⟨v,m,rfl⟩
  exact ⟨(v,t),⟨m,j⟩,rfl⟩

theorem square_image (f : Plane → Space) (h : a < b) :
    (fun q : Plane => f (q.1,a + (b-a)*q.2)) '' box 0 1 = f '' box a b := by
  ext v
  constructor
  · rintro ⟨⟨u,t⟩,⟨j,k⟩,rfl⟩
    change t ∈ Icc (0:ℝ) 1 at k
    exact ⟨(u,a+(b-a)*t),⟨j,show a+(b-a)*t ∈ Icc a b from
      ⟨by nlinarith [k.1],by nlinarith [k.2]⟩⟩,rfl⟩
  rintro ⟨⟨u,t⟩,⟨j,k⟩,rfl⟩
  change t ∈ Icc a b at k
  have p := sub_pos.mpr h
  refine ⟨(u,(t-a)/(b-a)),⟨j,show (t-a)/(b-a) ∈ Icc (0:ℝ) 1 from
    ⟨div_nonneg (sub_nonneg.mpr k.1) p.le,(div_le_one p).mpr (sub_le_sub_right k.2 _)⟩⟩,?_⟩
  simp only [mul_div_cancel₀ _ p.ne',add_sub_cancel]

namespace Adapted
variable (p : Adapted f (showAt all R) V (edge R ε) A B C G x y)
include p

theorem vertex (j : u ∈ Icc (0:ℝ) 1) (k : t ∈ Icc (-1:ℝ) 1)
    (v : f (u,t) ∈ V) : t = 0 := by
  rcases p.marks _ (in_box j k) v with h|h
  · exact congrArg Prod.snd (p.inj (in_box j k)
      (in_box (left_mem_Icc.mpr zero_le_one) (by norm_num : (0:ℝ) ∈ Icc (-1:ℝ) 1))
      (h.trans p.first.symm))
  exact congrArg Prod.snd (p.inj (in_box j k)
    (in_box (right_mem_Icc.mpr zero_le_one) (by norm_num : (0:ℝ) ∈ Icc (-1:ℝ) 1))
    (h.trans p.last.symm))

theorem stub {i : ℕ} {z : Space}
    (j : u ∈ Icc (0:ℝ) 1) (k : z ∈ V) (e : f (u,0) = z)
    (l : -1 ≤ a) (h : a < b) (r : b ≤ 1) (g : a = 0 ∧ b = t ∨ b = 0 ∧ a = t)
    (s : vertical f u a b ⊆ edge R i) :
    Stub R V i z (f (u,t)) (vertical f u a b) (f '' box a b) := by
  refine ⟨?_,s,k,?_,?_,column_in j⟩
  · rw [← e]
    have line := p.across u j a b l h r
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact line
    exact line.flip
  · intro m
    have y := p.vertex j (show t ∈ Icc (-1:ℝ) 1 from by rw [mem_Icc]; rcases g with g|g <;> constructor <;> linarith) m
    rcases g with g|g <;> linarith
  rintro _ ⟨⟨v,c,rfl⟩,m⟩
  have y := p.vertex j (Icc_subset_Icc l r c) m
  exact (congrArg (fun t => f (u,t)) y).trans e

theorem wing {i j : ℕ} (m : x ∈ V) (n : y ∈ V)
    (d : Disks) (l : -1 ≤ a) (h : a < b) (r : b ≤ 1)
    (g : a = 0 ∧ b = t ∨ b = 0 ∧ a = t)
    (s : vertical f 0 a b ⊆ edge R i) (u : vertical f 1 a b ⊆ edge R j) :
    Wing R V ε i j x y (f (0,t)) (f (1,t))
      (vertical f 0 a b) (vertical f 1 a b) (horizontal f t) (f '' box a b) := by
  have i₀ := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have i₁ := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have j₀ : t ∈ Icc a b := by rw [mem_Icc]; rcases g with g|g <;> constructor <;> linarith
  have j₁ := Icc_subset_Icc l r j₀
  have t₀ : t ≠ 0 := by rcases g with g|g <;> intro <;> linarith
  have c := p.toRectangle.tile l h r
  refine ⟨(d.shell _ _ c).panel c.sphere,?_,p.stub i₀ m p.first l h r g s,
    p.stub i₁ n p.last l h r g u,p.along _ j₁,row_in j₀,?_,?_⟩
  · refine ⟨_,p.cont.comp (show Continuous (fun q : Plane => (q.1,a+(b-a)*q.2)) by fun_prop),
      square_image f h,disjoint_left.mpr ?_⟩
    rintro _ ⟨⟨v,w⟩,⟨k,bw⟩,rfl⟩ q
    change v ∈ Ioo (0:ℝ) 1 at k
    change w ∈ Ioo (0:ℝ) 1 at bw
    have c : a+(b-a)*w ∈ Ioo a b := ⟨by nlinarith [bw.1],by nlinarith [bw.2]⟩
    have a₀ := p.graph _ (in_box (Ioo_subset_Icc_self k)
      (Icc_subset_Icc l r (Ioo_subset_Icc_self c))) q
    have w₀ : a + (b-a)*w = 0 := (a₀.resolve_left k.1.ne').resolve_left k.2.ne
    rcases g with g|g <;> linarith [c.1,c.2]
  · rintro _ ⟨⟨v,k,rfl⟩,q⟩
    have b₀ : v = 0 ∨ v = 1 ∨ t = 0 := p.graph _ (in_box k j₁) q
    rcases b₀ with rfl|rfl|k
    · exact .inl rfl
    · exact .inr rfl
    exact (t₀ k).elim
  ext z
  constructor
  · rintro ⟨⟨⟨v,w⟩,⟨k,bw⟩,rfl⟩,q⟩
    have b₀ : v = 0 ∨ v = 1 ∨ w = 0 := p.graph _ (in_box k (Icc_subset_Icc l r bw)) q
    rcases b₀ with rfl|rfl|rfl
    · exact .inr (.inl ⟨_,bw,rfl⟩)
    · exact .inr (.inr ⟨_,bw,rfl⟩)
    exact .inl (p.center.subset ⟨_,k,rfl⟩)
  have e (k : ℕ) : edge R k ⊆ showAt all R := fun _ w => seen_iff.mpr ⟨k,trivial,w⟩
  rintro (k|k|k)
  · have b : (0:ℝ) ∈ Icc a b := by rw [mem_Icc]; rcases g with g|g <;> constructor <;> linarith
    exact ⟨row_in b (p.center.symm.subset k),e _ k⟩
  · exact ⟨column_in i₀ k,e _ (s k)⟩
  exact ⟨column_in i₁ k,e _ (u k)⟩

end Adapted

end Atlas
end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
