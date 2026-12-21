/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellEvaluation
import JFlat.ShellTheta

/-! The three uncolored spatial patches of the octahedral theta
graph. Their common seam consists of the old rim and two radial
intervals. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed.Tri
namespace Theta

def tips : Set Space := {Xp} ∪ {Xm}
def spine := arc Yp ∪ sweep tips 1 2

def firstWall := sweep (arc Yp) 1 2
def secondWall := panel ∪ sweep (arc Zp) 1 2
def thirdWall := cone equator ∪ sweep (arc Ym) 1 2

theorem tips_in (v : Space) : tips ⊆ arc v := by
  have h (x : Space) : x ∈ Between x v := ⟨0,⟨le_rfl,zero_le_one⟩,by simp [ray]⟩
  rintro _ (i|i)
  · rw [show _ = Xp from i]; exact .inl (h _)
  · rw [show _ = Xm from i]; exact .inr (h _)

theorem at_peak (v : Space) : v ∈ arc v :=
  .inl ⟨1,⟨zero_le_one,le_rfl⟩,by simp [ray]⟩

theorem spine_graph : Wires spine := by
  have m (v : Space) : sweep {v} 1 2 = Between v ((2:ℝ) • v) := by
    ext p
    constructor
    · rintro ⟨_,hv,r,⟨i,j⟩,rfl⟩
      rw [show _ = v from hv]
      refine ⟨r-1,⟨by linarith,by linarith⟩,?_⟩
      rw [ray,smul_smul,← add_smul]
      congr 1
      ring
    · rintro ⟨r,⟨i,j⟩,rfl⟩
      refine ⟨v,rfl,r+1,⟨by linarith,by linarith⟩,?_⟩
      rw [ray,smul_smul,← add_smul]
      congr 1
      ring
  rw [spine,tips,unite,m,m]
  exact .join (wire _) (.join (.single ⟨_,_,rfl⟩) (.single ⟨_,_,rfl⟩))

theorem contains (v : Space) : sweep tips 1 2 ⊆ sweep (arc v) 1 2 := by
  rintro _ ⟨x,h,t,k,rfl⟩
  exact ⟨x,tips_in v h,t,k,rfl⟩

theorem included : spine ⊆ firstWall ∩ secondWall ∩ thirdWall := by
  rintro x (h|h)
  · exact ⟨⟨⟨x,h,1,by norm_num,one_smul _ _⟩,.inl (side_y h)⟩,
        .inl ⟨x,.inl h,1,by norm_num,one_smul _ _⟩⟩
  · exact ⟨⟨contains _ h,.inr (contains _ h)⟩,.inr (contains _ h)⟩

theorem spine_bound (m : x ∈ spine) : x.2.2 = 0 ∧ 0 ≤ x.2.1 ∧ 1 ≤ size x ∧
    (size x = 1 ∨ x.2.1 = 0) := by
  rcases m with m|⟨x,l,r,i,rfl⟩
  · have h := panel_flat.unit _ (side_y m)
    refine ⟨horizontal (.inl m),?_,h.ge,.inl h⟩
    rcases m with ⟨t,k,rfl⟩|⟨t,k,rfl⟩ <;> simpa [Xp,Xm,Yp,ray] using k.1
  · rw [radial (below _ (tips_in _ l)) (zero_le_one.trans i.1)]
    simp [tips] at l
    rcases l with rfl|rfl <;> simp [Xp,Xm,i.1]

theorem arc_param (m : x ∈ arc y) : ∃ t ∈ Icc (0:ℝ) 1, x.2 = t • y.2 ∧ (t = 0 → x ∈ tips) := by
  rcases m with ⟨t,h,rfl⟩|⟨t,h,rfl⟩
  · exact ⟨t,h,by simp [ray,Xp],by rintro rfl; simp [tips,ray]⟩
  · exact ⟨t,h,by simp [ray,Xm],by rintro rfl; simp [tips,ray]⟩

end Theta
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed.Tri
namespace Theta

theorem first_properties (m : x ∈ firstWall) :
    x.2.2 = 0 ∧ 0 ≤ x.2.1 ∧ 1 ≤ size x ∧
    (x ∉ spine ↔ 0 < x.2.1 ∧ 1 < size x) := by
  obtain ⟨y,h,t,i,rfl⟩ := m
  obtain ⟨r,k,g,b⟩ := arc_param h
  have e := radial (unit _ (.inl h)) (zero_le_one.trans i.1)
  have n : 0 < t := zero_lt_one.trans_le i.1
  rw [e]
  simp only [Prod.smul_snd,g,Yp,Prod.smul_fst,smul_eq_mul,mul_zero,mul_one]
  refine ⟨trivial,mul_nonneg n.le k.1,i.1,?_,?_⟩
  · intro s
    have p : r ≠ 0 := fun q => s (.inr ⟨y,b q,t,i,rfl⟩)
    exact ⟨mul_pos n (lt_of_le_of_ne k.1 (Ne.symm p)),lt_of_le_of_ne i.1 (by
      rintro rfl; exact s (.inl (by simpa using h)))⟩
  · rintro ⟨a,l⟩ d
    have q := (spine_bound d).2.2.2
    simp only [e,Prod.smul_snd,g,Yp,Prod.smul_fst,smul_eq_mul,mul_one] at q
    exact q.elim (ne_of_gt l) (ne_of_gt a)

theorem second_properties (m : x ∈ secondWall) :
    0 ≤ x.2.2 ∧ (x ∉ spine ↔ 0 < x.2.2) := by
  suffices 0 ≤ x.2.2 ∧ (x.2.2 = 0 → x ∈ spine) from
    ⟨this.1,fun h => lt_of_le_of_ne this.1 (Ne.symm (mt this.2 h)),
      fun h i => (ne_of_gt h) (spine_bound i).1⟩
  rcases m with m|⟨y,h,t,i,rfl⟩
  · have step (a : Space) (d : a.2.2 = 0) (u : x ∈ page a Yp Zp) :
        0 ≤ x.2.2 ∧ (x.2.2 = 0 → x ∈ Between a Yp) := by
      obtain ⟨r,s,t,j,k,l,g,rfl⟩ := u
      simp only [bary,Prod.snd_add,Prod.smul_snd,d,Yp,Zp,smul_eq_mul,mul_zero,mul_one,zero_add]
      refine ⟨l,?_⟩
      rintro rfl
      exact ⟨s,⟨k,by linarith⟩,by simp [ray,show 1-s=r by linarith]⟩
    rcases m with m|m
    · exact ⟨(step Xp rfl m).1,fun e => .inl (.inl ((step Xp rfl m).2 e))⟩
    · exact ⟨(step Xm rfl m).1,fun e => .inl (.inr ((step Xm rfl m).2 e))⟩
  · obtain ⟨r,k,g,b⟩ := arc_param h
    have n : 0 < t := zero_lt_one.trans_le i.1
    simp only [Prod.smul_snd,g,Zp,smul_eq_mul,mul_one]
    exact ⟨mul_nonneg n.le k.1,fun z => .inr ⟨y,b ((mul_eq_zero.mp z).resolve_left n.ne'),t,i,rfl⟩⟩

theorem lower_properties (m : x ∈ sweep (arc Ym) 1 2) :
    x.2.2 = 0 ∧ x.2.1 ≤ 0 ∧ (x ∉ spine ↔ x.2.1 < 0) := by
  obtain ⟨y,h,t,i,rfl⟩ := m
  obtain ⟨r,k,g,b⟩ := arc_param h
  have n : 0 < t := zero_lt_one.trans_le i.1
  have z : (t • y).2.1 = -(t*r) := by simp [g,Ym]
  refine ⟨by simp [g,Ym],by rw [z]; exact neg_nonpos.mpr (mul_nonneg n.le k.1),?_,
    fun h m => (not_lt_of_ge (spine_bound m).2.1) h⟩
  intro d
  have p : r ≠ 0 := fun q => d (.inr ⟨y,b q,t,i,rfl⟩)
  rw [z]
  exact neg_neg_of_pos (mul_pos n (lt_of_le_of_ne k.1 (Ne.symm p)))

theorem core_properties (m : x ∈ cone equator) :
    x.2.2 = 0 ∧ size x ≤ 1 ∧ (x ∉ spine ↔ size x < 1 ∨ x.2.1 < 0) := by
  obtain ⟨y,h,t,i,rfl⟩ := m
  have e := radial (unit _ h) i.1
  refine ⟨by simp [horizontal h],e.le.trans i.2,?_,?_⟩
  · intro q
    rcases i.2.eq_or_lt with rfl|l
    · rw [one_smul] at q ⊢
      right
      rcases h with h|h
      · exact (q (.inl h)).elim
      obtain ⟨r,k,g,b⟩ := arc_param h
      have p : r ≠ 0 := fun z => q (.inl (tips_in _ (b z)))
      simpa [g,Ym] using lt_of_le_of_ne k.1 (Ne.symm p)
    · exact .inl (e.trans_lt l)
  · rintro (l|l) u
    · exact not_lt_of_ge (spine_bound u).2.2.1 l
    · exact not_lt_of_ge (spine_bound u).2.1 l

end Theta
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed.Tri
namespace Theta

structure Tile (S : Set Space) : Prop where
  chain : Chain (S \ spine)
  dense : S ⊆ closure (S \ spine)

theorem Tile.weld (i : Tile S) (j : Tile T) (m : x ∈ S) (n : x ∈ T) (k : x ∉ spine) :
    Tile (S ∪ T) := by
  constructor
  · rw [union_sdiff_distrib]
    exact .join i.chain j.chain ⟨x,⟨m,k⟩,j.dense n⟩
  · rw [union_sdiff_distrib,closure_union]
    exact union_subset_union i.dense j.dense

theorem tile (b : Straight S) (u : y ∈ S) (l : y ∉ spine)
    (h : ∀ x ∈ S, ∀ y ∈ S, y ∉ spine → ∀ t ∈ Ioc (0:ℝ) 1, ray x y t ∉ spine) : Tile S := by
  constructor
  · apply Chain.basic
    rintro x ⟨m,j⟩ z ⟨n,k⟩ t v
    refine ⟨b _ m _ n t v,?_⟩
    rcases v.1.eq_or_lt with rfl|a
    · simpa [ray] using j
    · exact h _ m _ n k t ⟨a,v.2⟩
  · intro x m
    have c : Continuous (ray x y) := by unfold ray; fun_prop
    have p : ray x y '' Ioc (0:ℝ) 1 ⊆ S \ spine := by
      rintro _ ⟨t,i,rfl⟩
      exact ⟨b _ m _ u _ ⟨i.1.le,i.2⟩,h _ m _ u l _ i⟩
    apply closure_mono p
    apply image_closure_subset_closure_image c
    rw [closure_Ioc zero_ne_one]
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [ray]⟩

theorem radial_mix (b : Straight S) (m : OnSphere S) {a t : ℝ} (q : 0 ≤ a)
    (u : x ∈ sweep S a 2) (v : y ∈ sweep S a 2) (ht : t ∈ Ioc (0:ℝ) 1) (k : 0 < size y) :
    size (ray x y t) = (1-t)*size x+t*size y := by
  obtain ⟨x,i,r,l,rfl⟩ := u
  obtain ⟨y,j,s,o,rfl⟩ := v
  have p := q.trans l.1
  have n := q.trans o.1
  rw [radial (m _ j) n] at k
  rw [radial (m _ i) p,radial (m _ j) n]
  let R := (1-t)*r+t*s
  have w := mul_nonneg (sub_nonneg.mpr ht.2) p
  have pos : 0 < R := add_pos_of_nonneg_of_pos w (mul_pos ht.1 k)
  have mid : t*s/R ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos (mul_pos ht.1 k) pos).le,(div_le_iff₀ pos).mpr (by unfold R; linarith)⟩
  have e : R*(t*s/R) = t*s := mul_div_cancel₀ _ pos.ne'
  have f : R*(1-t*s/R) = (1-t)*r := by rw [mul_sub,mul_one,e]; unfold R; ring
  have eq : ray (r • x) (s • y) t = R • ray x y (t*s/R) := by
    simp only [ray,smul_add,smul_smul,e,f]
  rw [eq,radial (m _ (b _ i _ j _ mid)) pos.le]

theorem positive {r s k t : ℝ} (i : k ≤ r) (j : k < s) (h : t ∈ Ioc (0:ℝ) 1) :
    k < (1-t)*r+t*s := by
  linarith [mul_le_mul_of_nonneg_left i (sub_nonneg.mpr h.2),mul_lt_mul_of_pos_left j h.1]

theorem negative {r s k t : ℝ} (i : r ≤ k) (j : s < k) (h : t ∈ Ioc (0:ℝ) 1) :
    (1-t)*r+t*s < k := by
  linarith [mul_le_mul_of_nonneg_left i (sub_nonneg.mpr h.2),mul_lt_mul_of_pos_left j h.1]

end Theta
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed.Tri
namespace Theta

theorem endpt (x y : Space) : y ∈ Between x y :=
  ⟨1,⟨zero_le_one,le_rfl⟩,by simp [ray]⟩

theorem radial_in {S : Set Space} (h : x ∈ S) :
    (2:ℝ) • x ∈ sweep S 1 2 := ⟨x,h,2,by norm_num,rfl⟩

theorem radial_at {S : Set Space} (h : x ∈ S) :
    x ∈ sweep S 1 2 := ⟨x,h,1,by norm_num,one_smul _ _⟩

theorem not_y : (2:ℝ) • Yp ∉ spine :=
  (first_properties (radial_in (at_peak Yp))).2.2.2.mpr (by norm_num [Yp,size])

theorem not_z : Zp ∉ spine := fun h => one_ne_zero (spine_bound h).1

theorem not_m : Ym ∉ spine := fun h => (by norm_num : ¬(0:ℝ) ≤ -1) (spine_bound h).2.1

theorem first_tile : Tile firstWall := by
  have f (x : Space) (m : Between x Yp ⊆ arc Yp) : Tile (sweep (Between x Yp) 1 2) := by
    have sub : sweep (Between x Yp) 1 2 ⊆ firstWall := by
      rintro _ ⟨y,h,t,k,rfl⟩
      exact ⟨y,m h,t,k,rfl⟩
    have b := (segment x Yp).2
    refine tile (straight b zero_lt_one) (radial_in (endpt x Yp)) not_y ?_
    intro v i w j l t h
    have r := first_properties (sub i)
    have k := (first_properties (sub j)).2.2.2.mp l
    have q := radial_mix b ((panel_flat.unit.mono side_y).mono m) zero_le_one i j h
      (zero_lt_one.trans k.2)
    intro d
    rcases (spine_bound d).2.2.2 with a|a
    · exact (positive r.2.2.1 k.2 h).ne' (q.symm.trans a)
    · exact (positive r.2.1 k.1 h).ne' (by simpa [ray] using a)
  rw [firstWall,arc,unite]
  exact (f Xp subset_union_left).weld (f Xm subset_union_right)
    (radial_in (endpt Xp _)) (radial_in (endpt Xm _)) not_y

theorem second_tile : Tile secondWall := by
  have f {S : Set Space} (b : Straight S) (m : S ⊆ secondWall) (p : Zp ∈ S) : Tile S := by
    refine tile b p not_z ?_
    intro x i y j n t h l
    have a := (second_properties (m i)).1
    have d := (second_properties (m j)).2.mp n
    exact (positive a d h).ne' (by simpa [ray] using (spine_bound l).1)
  have cap (x : Space) : Zp ∈ page x Yp Zp :=
    ⟨0,0,1,le_rfl,le_rfl,zero_le_one,by norm_num,by simp [bary]⟩
  have b (x : Space) : Straight (page x Yp Zp) := by
    rw [as_face]; exact (page_block _ _ _ _).2
  have r : Tile panel :=
    (f (b Xp) (subset_union_left.trans subset_union_left) (cap _)).weld
      (f (b Xm) (subset_union_right.trans subset_union_left) (cap _)) (cap _) (cap _) not_z
  have q : sweep (Between Xp Zp) 1 2 ∪ sweep (Between Xm Zp) 1 2 ⊆ secondWall := by
    rw [← unite]; exact subset_union_right
  have w : Tile (sweep (arc Zp) 1 2) := by
    rw [arc,unite]
    exact (f (straight (segment _ _).2 zero_lt_one) (subset_union_left.trans q)
      (radial_at (endpt _ _))).weld (f (straight (segment _ _).2 zero_lt_one)
        (subset_union_right.trans q) (radial_at (endpt _ _))) (radial_at (endpt _ _))
          (radial_at (endpt _ _)) not_z
  exact r.weld w (side_z (at_peak _)) (radial_at (at_peak _)) not_z

end Theta
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed.Tri
namespace Theta

theorem estimate (x y : Space) {t : ℝ} (h : t ∈ Ioc (0:ℝ) 1) :
    size (ray x y t) ≤ (1-t)*size x+t*size y := by
  have m (a b : ℝ) : |(1-t)*a+t*b| ≤ (1-t)*|a|+t*|b| := by
    simpa [abs_mul,abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_pos h.1] using
      abs_add_le ((1-t)*a) (t*b)
  simp only [size,ray,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith [m x.1 y.1,m x.2.1 y.2.1,m x.2.2 y.2.2]

theorem at_axis (x y : Space) : (0 : Space) ∈ cone (Between x y) :=
  ⟨y,endpt x y,0,by norm_num,zero_smul _ _⟩

theorem clear : (0 : Space) ∉ spine := by
  intro h
  have k := (spine_bound h).2.2.1
  norm_num [size] at k

theorem cap_tile : Tile (cone equator) := by
  have f (x y : Space) (m : Between x y ⊆ equator)
      (d : y = Yp ∨ y = Ym) (i : x = Xp ∨ x = Xm) : Tile (cone (Between x y)) := by
    have b : Straight (cone (Between x y)) := by
      rw [triangle,as_face]; exact (page_block _ _ _ _).2
    have sub : cone (Between x y) ⊆ cone equator := by
      rintro _ ⟨v,h,t,k,rfl⟩
      exact ⟨v,m h,t,k,rfl⟩
    have sign (v : Space) (k : v ∈ cone (Between x y)) :
        (y = Yp → 0 ≤ v.2.1) ∧ (y = Ym → v.2.1 ≤ 0) := by
      obtain ⟨_,⟨r,l,rfl⟩,s,j,rfl⟩ := k
      have z : x.2.1 = 0 := i.elim (fun q => q ▸ rfl) (fun q => q ▸ rfl)
      have u := mul_nonneg j.1 l.1
      constructor <;> rintro rfl <;> simp [ray,z,Yp,Ym,u]
    refine tile b (at_axis _ _) clear ?_
    intro v k w p n t h l
    have u := core_properties (sub k)
    have a := core_properties (sub p)
    rcases a.2.2.mp n with e|e
    · exact (not_lt_of_ge (spine_bound l).2.2.1)
        ((estimate v w h).trans_lt (negative u.2.1 e h))
    · have j : y = Ym := d.resolve_left (fun q => (not_lt_of_ge ((sign w p).1 q)) e)
      have q := negative ((sign v k).2 j) e h
      apply not_lt_of_ge (spine_bound l).2.1
      simpa [ray] using q
  have a (y : Space) (m : arc y ⊆ equator) (n : y = Yp ∨ y = Ym) : Tile (cone (arc y)) := by
    rw [cone,arc,unite]
    exact (f Xp y (subset_union_left.trans m) n (.inl rfl)).weld
      (f Xm y (subset_union_right.trans m) n (.inr rfl)) (at_axis _ _) (at_axis _ _) clear
  rw [cone,equator,unite]
  exact (a _ subset_union_left (.inl rfl)).weld (a _ subset_union_right (.inr rfl))
    ⟨_,at_peak _,0,by norm_num,zero_smul _ _⟩ ⟨_,at_peak _,0,by norm_num,zero_smul _ _⟩ clear

theorem third_tile : Tile thirdWall := by
  have f (x : Space) (m : Between x Ym ⊆ arc Ym) : Tile (sweep (Between x Ym) 1 2) := by
    have sub : sweep (Between x Ym) 1 2 ⊆ sweep (arc Ym) 1 2 := by
      rintro _ ⟨y,h,t,k,rfl⟩
      exact ⟨y,m h,t,k,rfl⟩
    refine tile (straight (segment _ _).2 zero_lt_one) (radial_at (endpt _ _)) not_m ?_
    intro v i w j l t h r
    have a := (lower_properties (sub i)).2.1
    have b := (lower_properties (sub j)).2.2.mp l
    exact (negative a b h).not_ge (by simpa [ray] using (spine_bound r).2.1)
  have p : Tile (sweep (arc Ym) 1 2) := by
    rw [arc,unite]
    exact (f _ subset_union_left).weld (f _ subset_union_right)
      (radial_at (endpt _ _)) (radial_at (endpt _ _)) not_m
  exact cap_tile.weld p ⟨Ym,.inr (at_peak _),1,by norm_num,one_smul _ _⟩
    (radial_at (at_peak _)) not_m

end Theta
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed.Tri
namespace Theta

theorem pairs_away (q : x ∉ spine) :
    (x ∈ firstWall → x ∉ secondWall) ∧ (x ∈ firstWall → x ∉ thirdWall) ∧
      (x ∈ secondWall → x ∉ thirdWall) := by
  have r (m : x ∈ thirdWall) : x.2.2 = 0 ∧ (size x ≤ 1 ∨ x.2.1 ≤ 0) := by
    rcases m with m|m
    · exact ⟨(core_properties m).1,.inl (core_properties m).2.1⟩
    · exact ⟨(lower_properties m).1,.inr (lower_properties m).2.1⟩
  constructor
  · exact fun h k => ((second_properties k).2.mp q).ne (first_properties h).1.symm
  constructor
  · intro h k
    have t := (first_properties h).2.2.2.mp q
    exact (r k).2.elim (not_le_of_gt t.2) (not_le_of_gt t.1)
  · exact fun h k => ((second_properties h).2.mp q).ne (r k).1.symm

def stack (e f a : ℕ) : Tape :=
  ⟨[board e f a],(board e f a).inner⟩

theorem initial (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) :
    (board e f a).outer = drawing e f a ∧
    (board e f a).inner = [(a,arc Yp),(a,arc Ym)] ∧
    (board e f a).panel = [(f,panel)] := by
  have i : edge (drawing e f a) e = arc Yp := by
    ext; simp [edge,drawing,showAt,select,Ne.symm ef,ae]
  have j : edge (drawing e f a) f = arc Zp := by
    ext; simp [edge,drawing,showAt,select,ef,af]
  simp only [board,removeRim,cap,two,i,j]
  simp [outside,drawing,ae,af]

theorem parts (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) :
    region (stack e f a) (· = e) = firstWall ∧
    region (stack e f a) (· = f) = secondWall ∧
    region (stack e f a) (· = a) = thirdWall := by
  obtain ⟨i,j,k⟩ := initial ef ae af
  have sel : ∀ (u v : ℕ) (S : Set Space), select (· = v) u S = if u = v then S else ∅ := by
    intro u v S
    split
    · exact lit (by assumption) _
    · exact dark (by assumption) _
  have lev (S : Set Space) : level S 1 = S := by simp [level]
  simp only [region,stack,Tape.core,Tape.levels,arrange,List.map_cons,List.map_nil,Beam.body,
    attach,Board.read,i,j,k,drawing,showAt,sel]
  norm_num [firstWall,secondWall,thirdWall,Beam.height,ef,ef.symm,ae,ae.symm,af,af.symm,
    lev,equator,cone,void]

theorem realization (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) (nz : a ≠ 0) :
    Realization (net e f a) false [cap e f a] (drawing e f a) (stack e f a) := by
  have a' := complete ef ae af nz
  have s : Step (net e f a) (cap e f a) [] [a] := by
    cases a' with
    | fill _ _ s => exact s
    | add _ _ _ h => cases h
  have r : Cut (drawing e f a) (cap e f a) (board e f a) := .face (by simp [cap]) (face ef ae af)
  have d := curves e f a
  have u := uses e f a
  have j := r.facts s d
  have m := j.curves.part all
  have top (I : Ink) : (stack e f a).top I = showAt I (drawing e f a) :=
    congrArg (showAt I) (initial ef ae af).1
  refine ⟨a',d,⟨j.curves,fun i h => (j.available u s i h).1,?_⟩,fun I _ => top I,
    rfl,.add (j.drawn.valid j.move.full) rfl (.empty m.1 m.2),top _,?_⟩
  · simpa [stack] using r.mark u s d
  intro c v k hk
  have y := v _ (List.mem_singleton_self _)
  have t := j.move.computes y hk
  have h := j.curves.part (retain c k)
  refine ⟨.add (j.drawn.valid t.1) rfl (.empty h.1 h.2),top _,?_⟩
  simp only [stack,Tape.core,Tape.levels,arrange,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,t.2,last_count j u s y k,totalChange,capLabels,cap,beq_iff_eq,nz,↓reduceIte,
    kept_cons,kept_nil]
  ring

end Theta
end
end JFlat.Disk.Unbounded.Shell
