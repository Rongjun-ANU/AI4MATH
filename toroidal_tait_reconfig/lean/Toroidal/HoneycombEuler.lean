import Toroidal.RegionEuler
import Toroidal.RayCover

namespace Toroidal.HoneycombEuler
open Dir RegionEuler
variable {a b : ℤ}
abbrev X (a b : ℤ) := TorusCell a b
abbrev Edge (a b : ℤ) := X a b × Dir

def step (a b : ℤ) (d : Dir) := project a b (offset d)
def h (a b : ℤ) := project a b ((1,0) : Cell)
def v (a b : ℤ) := project a b ((0,1) : Cell)

private theorem step_left : step a b left = -h a b := by
  change project a b (-((1,0):Cell)) = _; rw [map_neg]; rfl

/-- The three incident face centers are x, x+v and x+h+v at A(x).
Their differences telescope at both ends of every physical edge. -/
def mesh (a b : ℤ) : Mesh (Vertex (X a b)) (Edge a b) (X a b) where
  tail e := (false,e.1)
  head e := (true,e.1+step a b e.2)
  left e := match e.2 with | flat => e.1 | left => e.1+v a b | up => e.1+h a b+v a b
  right e := match e.2 with | flat => e.1+h a b+v a b | left => e.1 | up => e.1+v a b

def keep (c : Labels a b) (e : Edge a b) := decide (c e.1 e.2≠e.2)
abbrev Region (c : Labels a b) := (mesh a b).Region (keep c)
def region (c : Labels a b) (x : X a b) : Region c := Quot.mk _ x

theorem cross_omitted (c : Labels a b) (e : Edge a b) (unused : c e.1 e.2=e.2) :
    region c ((mesh a b).left e)=region c ((mesh a b).right e) :=
  Quot.sound (show (mesh a b).Across (keep c) _ _ from ⟨⟨e,by simp [keep,unused]⟩,rfl,rfl⟩)

private theorem isolated (c : Labels a b) (u : Vertex (X a b)) :
    (mesh a b).Isolated (keep c) u ↔ ∀ d, frameAt c u d=d := by
  obtain ⟨s,x⟩ := u
  cases s
  · constructor
    · intro i d; simpa [keep,frameAt] using i (x,d) (.inl rfl)
    · rintro all ⟨y,d⟩ (he|he)
      · have eq : y=x := congrArg Prod.snd he
        simpa [keep,frameAt,eq] using all d
      · cases he
  · constructor
    · intro i d
      have z := i (x-step a b d,d) (.inr (by simp [mesh]))
      change decide (c (x-step a b d) d ≠ d)=false at z
      exact (not_not.mp (decide_eq_false_iff_not.mp z))
    · rintro all ⟨y,d⟩ (he|he)
      · cases he
      · have eq : y+step a b d=x := congrArg Prod.snd he
        simpa [frameAt,atB,keep,←eq,step] using all d

private theorem expand {T : Type*} [AddCommMonoid T] (u : Dir → T) :
    (∑ d,u d)=u flat+u left+u up := by
  change ∑ d ∈ ({flat,left,up}:Finset Dir), u d = _
  simp [add_assoc]

variable [Fintype (X a b)]
theorem closed_sum [DecidableEq (X a b)] (f : X a b → ℚ) (u : Vertex (X a b)) :
    ∑ e : Edge a b, (f ((mesh a b).left e)-f ((mesh a b).right e))*
      ((if (mesh a b).tail e=u then 1 else 0)-(if (mesh a b).head e=u then 1 else 0))=0 := by
  classical
  obtain ⟨s,x⟩ := u
  let grad := fun e : Edge a b => f ((mesh a b).left e)-f ((mesh a b).right e)
  have first (d : Dir) : ∑ y : X a b, grad (y,d)*(if y=x then 1 else 0)=grad (x,d) := by
    simp [mul_ite]
  have last (d : Dir) : ∑ y : X a b, grad (y,d)*(if y+step a b d=x then 1 else 0)=grad (x-step a b d,d) := by
    simp [mul_ite,←eq_sub_iff_add_eq]
  change ∑ e : Edge a b, grad e * _=0
  rw [Fintype.sum_prod_type_right]
  cases s
  · have collect (d : Dir) : (∑ y : X a b, grad (y,d) *
        ((if (mesh a b).tail (y,d)=(false,x) then 1 else 0) -
         (if (mesh a b).head (y,d)=(false,x) then 1 else 0)))=grad (x,d) := by
        simpa [mesh] using first d
    simp_rw [collect]; rw [expand]; dsimp [grad,mesh]; ring
  · have collect (d : Dir) : (∑ y : X a b, grad (y,d) *
        ((if (mesh a b).tail (y,d)=(true,x) then 1 else 0) -
         (if (mesh a b).head (y,d)=(true,x) then 1 else 0)))= -grad (x-step a b d,d) := by
        simpa [mesh,mul_neg,Finset.sum_neg_distrib] using congrArg Neg.neg (last d)
    simp_rw [collect]; rw [expand]; dsimp [grad,mesh]
    rw [step_left,show step a b flat=0 from map_zero _,show step a b up=v a b from rfl]
    rw [sub_zero,sub_neg_eq_add,sub_add_cancel,show x-v a b+h a b+v a b=x+h a b by abel]
    ring

private def fixed (f : Dir → Dir) : ℤ := if ∀ d, f d=d then 1 else 0
private def same (f : Dir → Dir) (d : Dir) : ℤ := if f d=d then 1 else 0
private theorem local_count : ∀ f : Dir → Dir, Function.Bijective f →
    same f flat+same f left+same f up+branching f=1+2*fixed f := by decide

private theorem subtype_sum {T : Type*} [Fintype T] (P : T → Prop) [DecidablePred P] :
    (Nat.card {i // P i} : ℤ) = ∑ i, if P i then 1 else 0 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
  push_cast; rfl

/-- Double counting unused half-edges proves the Euler characteristic value
in the manuscript for the actual honeycomb and the actual coloring. -/
theorem euler_count (c : Labels a b) (hc : Proper c) :
    2*(Nat.card (Mesh.Omitted (keep c)) : ℤ)+nBranch c =
      2*Nat.card (X a b)+2*Nat.card ((mesh a b).EmptyVertex (keep c)) := by
  classical
  let n := fun f : Dir → Dir => same f flat+same f left+same f up
  have countA : (Nat.card (Mesh.Omitted (keep c)):ℤ)=∑ x,n (c x) := by
    rw [subtype_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    rw [expand]; simp [keep,same,n]
  have countB : (∑ x,n (atB c x))=∑ x,n (c x) := by
    have port (d : Dir) : (∑ x,same (atB c x) d)=∑ x,same (c x) d :=
      Chains.port_sum c d (fun j => if j=d then 1 else 0)
    simp only [n,Finset.sum_add_distrib,port]
  have iso : (Nat.card ((mesh a b).EmptyVertex (keep c)):ℤ) =
      (∑ x,fixed (c x))+∑ x,fixed (atB c x) := by
    rw [subtype_sum,Fintype.sum_prod_type,Fintype.sum_bool]
    simp [isolated,frameAt,fixed,add_comm]
  have side (frames : X a b → Dir → Dir) (good : ∀ x,Function.Bijective (frames x)) :
      (∑ x,n (frames x))+(∑ x,branching (frames x))=
      Nat.card (X a b)+2*(∑ x,fixed (frames x)) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [show ∀ x,n (frames x)+branching (frames x)=1+2*fixed (frames x) from
      fun x => local_count _ (good x)]
    simp [Finset.sum_add_distrib,Finset.mul_sum,Nat.card_eq_fintype_card]
  have A := side c hc.A
  have B := side (atB c) hc.B
  unfold nBranch
  rw [countB] at B
  rw [countA,iso]
  linarith

/-- After crossing all omitted primal edges in the dual mesh, at least m
connected hexagon regions remain for an escape with 2m branches. -/
theorem regions_lower (cop : IsCoprime a b) (c : Labels a b) (hc : Proper c)
    (changed : ∃ x d, c x d≠d) :
    nBranch c ≤ 2*(Nat.card (Region c):ℤ) := by
  classical
  obtain ⟨x,d,hd⟩ := changed
  have lower := (mesh a b).region_calculation (keep c)
    (fun P hp => bicolored_connected cop flat left (by decide) P (fun x i _ => hp (x,i)))
    ⟨(x,d),by simp [keep,hd]⟩ closed_sum
  have low : (Nat.card (X a b):ℤ)+Nat.card ((mesh a b).EmptyVertex (keep c)) ≤
      Nat.card (Region c)+Nat.card (Mesh.Omitted (keep c)) := by exact_mod_cast lower.1
  linarith [euler_count c hc]

end Toroidal.HoneycombEuler
