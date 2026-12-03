import Toroidal.Order
import Toroidal.Singleton
import Toroidal.Flux

namespace Toroidal
open Dir

abbrev Labels (a b : ℤ) := EdgeLabels (TorusCell a b)

def atB {a b : ℤ} (c : Labels a b) (y : TorusCell a b) (d : Dir) : Dir :=
  c (y-project a b (offset d)) d

structure Proper {a b : ℤ} (c : Labels a b) : Prop where
  A : ∀ x, Function.Bijective (c x)
  B : ∀ x, Function.Bijective (atB c x)

def branching (f : Dir → Dir) : ℤ := if ∀ d, f d ≠ d then 1 else 0

def nBranch {a b : ℤ} [Fintype (TorusCell a b)] (c : Labels a b) : ℤ :=
  (∑ x, branching (c x)) + ∑ x, branching (atB c x)

namespace Chains

/-- Counts of the two directions allowed on each ray family. In the order
flat, left, up the three pairs are H=(flat,left), D=(left,up), V=(flat,up). -/
def hf (f : Dir → Dir) : ℤ := if f flat=left then 1 else 0
def hl (f : Dir → Dir) : ℤ := if f left=flat then 1 else 0
def dl (f : Dir → Dir) : ℤ := if f left=up then 1 else 0
def du (f : Dir → Dir) : ℤ := if f up=left then 1 else 0
def vf (f : Dir → Dir) : ℤ := if f flat=up then 1 else 0
def vu (f : Dir → Dir) : ℤ := if f up=flat then 1 else 0

/-- H-D and V-D as signed edge chains (positive orientation A to B). -/
def F : Dir → Dir → ℤ
  | .flat, c => if c=left then 1 else 0
  | .left, c => (if c=flat then -1 else 0) - (if c=up then 1 else 0)
  | .up, c => if c=left then 1 else 0
def G : Dir → Dir → ℤ
  | .flat, c => if c=up then -1 else 0
  | .left, c => if c=up then -1 else 0
  | .up, c => (if c=flat then 1 else 0) + (if c=left then 1 else 0)

def LocalCycle (j : Dir → Dir → ℤ) : Prop :=
  ∀ f : Dir → Dir, Function.Bijective f → j flat (f flat)+j left (f left)+j up (f up)=0

theorem cycleF : LocalCycle F := by unfold LocalCycle; decide
theorem cycleG : LocalCycle G := by unfold LocalCycle; decide

theorem local_area : ∀ f : Dir → Dir, Function.Bijective f →
    F up (f up)*G left (f left)-F left (f left)*G up (f up)=branching f := by decide

theorem local_counts : ∀ f : Dir → Dir, Function.Bijective f →
    (|hf f-hl f| ≤ branching f ∧ branching f ≤ hf f+hl f) ∧
    (|dl f-du f| ≤ branching f ∧ branching f ≤ dl f+du f) ∧
    (|vf f-vu f| ≤ branching f ∧ branching f ≤ vf f+vu f) := by decide

theorem coeffs : ∀ f : Dir → Dir,
    F left (f left) = -hl f-dl f ∧ F up (f up) = du f ∧
    G left (f left) = -dl f ∧ G up (f up) = vu f+du f := by decide

variable {a b : ℤ}
abbrev Hstep (a b : ℤ) := project a b ((1,0):Cell)
abbrev Vstep (a b : ℤ) := project a b ((0,1):Cell)

private theorem left_proj : project a b (offset left) = -Hstep a b := by
  rw [← map_neg]; rfl

theorem generators (z : TorusCell a b) : ∃ i j : ℤ, z=i • Hstep a b+j • Vstep a b := by
  obtain ⟨⟨x,y⟩,rfl⟩ := QuotientAddGroup.mk'_surjective (lattice a b) z
  refine ⟨x,y,?_⟩
  rw [← map_zsmul,← map_zsmul,← map_add]; congr 1; ext <;> simp

variable (c : Labels a b) (hc : Proper c)

/-- Conservation at the two ends of the matching gives a closed 1-form
on the dual square mesh, including both torus seams. -/
def dual (j : Dir → Dir → ℤ) (hj : LocalCycle j) : Flux.Form (Hstep a b) (Vstep a b) where
  P x := j up (c (x-Vstep a b) up)
  Q x := j left (c x left)
  closed x := by
    have eA := hj _ (hc.A x)
    have eB := hj _ (hc.B x)
    simp only [atB, left_proj,sub_neg_eq_add] at eB
    change j flat (c (x-project a b (0:Cell)) flat)+_+_ = 0 at eB
    rw [map_zero,sub_zero] at eB
    simp only [add_sub_cancel_right]
    change _ = j left (c (x+Hstep a b) left)-j left (c x left)
    change j flat (c x flat)+j left (c (x+Hstep a b) left)+j up (c (x-Vstep a b) up)=0 at eB
    linarith

variable [Fintype (TorusCell a b)]

theorem port_sum (d : Dir) (paint : Dir → ℤ) :
    (∑ x, paint (atB c x d))=∑ x, paint (c x d) := by
  simpa only [atB,sub_eq_add_neg] using Flux.shift_sum (fun x => paint (c x d)) (-project a b (offset d))

theorem totals (j : Dir → Dir → ℤ) (hj : LocalCycle j) :
    (∑ x, (dual c hc j hj).P x)=∑ x, j up (c x up) := port_sum c up (j up)

private theorem transport (j : Dir → Dir → ℤ) (d : Dir) :
    (∑ x, j d (atB c x d) • x) =
      (∑ x, j d (c x d) • x)+(∑ x, j d (c x d)) • project a b (offset d) := by
  have t := Flux.shift_sum (fun x => j d (atB c x d) • x) (project a b (offset d))
  simp only [atB,add_sub_cancel_right,zsmul_add,Finset.sum_add_distrib] at t
  unfold atB
  rw [t.symm]
  congr 1
  exact (map_sum (zmultiplesHom (TorusCell a b) (project a b (offset d))) _ _).symm

include hc in
theorem period_column (j : Dir → Dir → ℤ) (hj : LocalCycle j) :
    ∃ p q : ℤ, (-(∑ x, j left (c x left)), ∑ x, j up (c x up)) = periodMap a b (p,q) := by
  have zero (f : TorusCell a b → Dir → Dir) (pr : ∀ x, Function.Bijective (f x)) :
      (∑ x, j flat (f x flat) • x)+(∑ x, j left (f x left) • x)+(∑ x, j up (f x up) • x)=0 := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro x _
    rw [← add_zsmul,← add_zsmul,hj _ (pr x),zero_zsmul]
  have za := zero c hc.A
  have zb := zero (atB c) hc.B
  rw [transport c j flat,transport c j left,transport c j up] at zb
  rw [show project a b (offset flat)=0 from map_zero _,zsmul_zero,add_zero,left_proj,zsmul_neg] at zb
  rw [show project a b (offset up)=Vstep a b from rfl] at zb
  let l := ∑ x, j left (c x left)
  let u := ∑ x, j up (c x up)
  have net : (-l) • Hstep a b+u • Vstep a b=0 := by
    rw [neg_zsmul]
    change _ + _ + _ = 0 at za
    dsimp only [l,u]
    linear_combination (norm := abel) zb-za
  have hp : project a b ((-l,u):Cell)=0 := by
    rw [← net,← map_zsmul,← map_zsmul,← map_add]; congr 1; ext <;> simp
  obtain ⟨⟨p,q⟩,h⟩ := (QuotientAddGroup.eq_zero_iff _).mp hp
  exact ⟨p,q,h.symm⟩

include hc in
theorem branch_area :
    (Fintype.card (TorusCell a b):ℤ)*nBranch c =
       2*((∑ x, F up (c x up))*(∑ x, G left (c x left))-
          (∑ x, F left (c x left))*(∑ x, G up (c x up))) := by
  let f := dual c hc F cycleF
  let g := dual c hc G cycleG
  have localSum : Flux.cup f g-Flux.cup g f=nBranch c := by
    unfold Flux.cup nBranch
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have A := local_area _ (hc.A x)
    have B := local_area _ (hc.B x)
    rw [← A,← B]
    simp only [f,g,dual,atB,left_proj,sub_neg_eq_add,add_sub_cancel_right]
    change _ = _ + (F up (c (x-Vstep a b) up)*G left (c (x+Hstep a b) left) -
      F left (c (x+Hstep a b) left)*G up (c (x-Vstep a b) up))
    ring
  have fg := Flux.cup_average generators f g
  have gf := Flux.cup_average generators g f
  change _ = (∑ x,(dual c hc F cycleF).P x)*_ - _*(∑ x,(dual c hc G cycleG).P x) at fg
  change _ = (∑ x,(dual c hc G cycleG).P x)*_ - _*(∑ x,(dual c hc F cycleF).P x) at gf
  rw [totals,totals] at fg gf
  change _ = (∑ x,F up (c x up))*(∑ x,G left (c x left)) -
    (∑ x,F left (c x left))*(∑ x,G up (c x up)) at fg
  change _ = (∑ x,G up (c x up))*(∑ x,F left (c x left)) -
    (∑ x,G left (c x left))*(∑ x,F up (c x up)) at gf
  linear_combination fg-gf-(Fintype.card (TorusCell a b):ℤ)*localSum

include hc in
theorem count_bounds (one two : (Dir → Dir) → ℤ)
    (port1 : (∑ x, one (atB c x))=∑ x, one (c x))
    (port2 : (∑ x, two (atB c x))=∑ x, two (c x))
    (localBound : ∀ f, Function.Bijective f → |one f-two f| ≤ branching f ∧ branching f ≤ one f+two f) :
    |2*((∑ x, one (c x))-(∑ x, two (c x)))| ≤ nBranch c ∧
      nBranch c ≤ 2*((∑ x, one (c x))+(∑ x, two (c x))) := by
  have sumAt (f : TorusCell a b → Dir → Dir) (pr : ∀ x, Function.Bijective (f x)) :
      (-(∑ x, branching (f x)) ≤ (∑ x, one (f x))-(∑ x, two (f x))) ∧
      ((∑ x, one (f x))-(∑ x, two (f x)) ≤ ∑ x, branching (f x)) ∧
      ((∑ x, branching (f x)) ≤ (∑ x, one (f x))+(∑ x, two (f x))) := by
    have lo := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (abs_le.mp (localBound _ (pr x)).1).1)
    have hi := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (abs_le.mp (localBound _ (pr x)).1).2)
    have ct := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (localBound _ (pr x)).2)
    simpa [Finset.sum_sub_distrib,Finset.sum_add_distrib] using And.intro lo (And.intro hi ct)
  have A := sumAt c hc.A
  have B := sumAt (atB c) hc.B
  rw [port1,port2] at B
  unfold nBranch; rw [abs_le]; omega

end Chains
end Toroidal
