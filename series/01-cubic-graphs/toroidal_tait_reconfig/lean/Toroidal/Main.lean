import Toroidal.Graph
import Toroidal.Disk

namespace Toroidal

theorem branch_nonneg (f : Dir → Dir) : 0 ≤ branching f := by unfold branching; split <;> decide

theorem escape_positive {a b : ℤ} [Fintype (TorusCell a b)] (cop : IsCoprime a b)
    (c : Labels a b) (hc : Proper c) (esc : ¬ Relation.ReflTransGen Kempe (global 1) c) :
    0 < nBranch c := by
  by_contra! zero
  apply esc
  apply (singleton_class cop c).2
  have total (f : TorusCell a b → Dir → Dir) : 0 ≤ ∑ x, branching (f x) :=
    Finset.sum_nonneg (fun x _ => branch_nonneg _)
  have term (f : TorusCell a b → Dir → Dir) (x) :
      branching (f x) ≤ ∑ i, branching (f i) :=
    Finset.single_le_sum (fun i _ => branch_nonneg (f i)) (Finset.mem_univ x)
  unfold nBranch at zero
  have noA (x) : branching (c x)=0 := by linarith [total (atB c),term c x,branch_nonneg (c x)]
  have noB (x) : branching (atB c x)=0 := by linarith [total c,term (atB c) x,branch_nonneg (atB c x)]
  by_cases identity : ∀ x d, c x d=d
  · exact ⟨1,funext fun x => funext (identity x)⟩
  push_neg at identity
  obtain ⟨x,d,hd⟩ := identity
  let e := c x d
  have ne : d ≠ e := Ne.symm hd
  have invol : ∀ (f : Dir → Dir) (i j : Dir), Function.Bijective f → branching f=0 →
      (f i=j ↔ f j=i) := by decide
  have swapOnly : ∀ (f : Dir → Dir) (i j k : Dir), Function.Bijective f → branching f=0 →
      i≠j → f i=j → f k=Equiv.swap i j k := by decide
  let P : Vertex (TorusCell a b) → Prop := fun p => (if p.1 then atB c p.2 else c p.2) d=e
  have cross (y i) (hi : i=d ∨ i=e) : P (false,y) ↔ P (true,y+project a b (offset i)) := by
    change c y d=e ↔ atB c (y+project a b (offset i)) d=e
    rcases hi with rfl|rfl
    · simp [atB]
    · rw [invol _ d e (hc.A _) (noA _),invol _ d e (hc.B _) (noB _)]
      simp [atB]
  refine ⟨Equiv.swap d e,?_⟩
  funext y k
  have all := (bicolored_connected cop d e ne P cross (false,x) (false,y)).mp (by rfl)
  exact swapOnly _ _ _ _ (hc.A _) (noA _) ne all

/-- Integer port totals, before any division by two. -/
structure RayData (a b N : ℤ) where
  p : ℤ
  q : ℤ
  r : ℤ
  t : ℤ
  hf : ℤ
  hl : ℤ
  dl : ℤ
  du : ℤ
  vf : ℤ
  vu : ℤ
  nonneg : 0 ≤ hf ∧ 0 ≤ hl ∧ 0 ≤ dl ∧ 0 ≤ du ∧ 0 ≤ vf ∧ 0 ≤ vu
  balance : hf-hl=dl-du ∧ hf-hl=vu-vf
  twice_det : N=2*(p*t-q*r)
  H : |2*(hf-hl)| ≤ N ∧ N ≤ 2*(hf+hl)
  D : |2*(dl-du)| ≤ N ∧ N ≤ 2*(dl+du)
  V : |2*(vf-vu)| ≤ N ∧ N ≤ 2*(vf+vu)
  w11 : p*a+r*b=hl+dl
  w21 : -p*b+r*(a+b)=du
  w12 : q*a+t*b=dl
  w22 : -q*b+t*(a+b)=vu+du
  limits : hl ≤ normSq a b ∧ dl ≤ normSq a b ∧ vu ≤ normSq a b

open Chains in
theorem integral_period {a b : ℤ} [Fintype (TorusCell a b)] (ha : b<a) (hb : 0<b)
    (cop : IsCoprime a b) (c : Labels a b) (hc : Proper c) : Nonempty (RayData a b (nBranch c)) := by
  obtain ⟨p,r,hF⟩ := period_column c hc F cycleF
  obtain ⟨q,t,hG⟩ := period_column c hc G cycleG
  let m := p*t-q*r
  let S := fun f : (Dir → Dir) → ℤ => ∑ x, f (c x)
  have eqF1 := congrArg Prod.fst hF
  have eqF2 := congrArg Prod.snd hF
  have eqG1 := congrArg Prod.fst hG
  have eqG2 := congrArg Prod.snd hG
  change -(∑ x, F .left (c x .left)) = p*a+r*b at eqF1
  change (∑ x, F .up (c x .up)) = -p*b+r*(a+b) at eqF2
  change -(∑ x, G .left (c x .left)) = q*a+t*b at eqG1
  change (∑ x, G .up (c x .up)) = -q*b+t*(a+b) at eqG2
  have area := branch_area c hc
  rw [← Nat.card_eq_fintype_card,cell_order ha hb cop,eqF2,eqG2,
    neg_eq_iff_eq_neg.mp eqF1,neg_eq_iff_eq_neg.mp eqG1] at area
  have card : nBranch c=2*m := by
    have k0 : 0 < normSq a b := by have := hb.trans ha; unfold normSq; positivity
    apply mul_left_cancel₀ k0.ne' (b := nBranch c) (c := 2*m)
    dsimp [m]; unfold normSq at *; linarith only [area]
  have port (i j : Dir) : (∑ x, if (atB c x) i=j then (1:ℤ) else 0) =
      ∑ x, if c x i=j then (1:ℤ) else 0 := port_sum c i (fun k => if k=j then 1 else 0)
  have H := count_bounds c hc hf hl (port _ _) (port _ _) (fun f h => (local_counts f h).1)
  have D := count_bounds c hc dl du (port _ _) (port _ _) (fun f h => (local_counts f h).2.1)
  have V := count_bounds c hc vf vu (port _ _) (port _ _) (fun f h => (local_counts f h).2.2)
  change |2*(S hf-S hl)| ≤ nBranch c ∧ nBranch c ≤ 2*(S hf+S hl) at H
  change |2*(S dl-S du)| ≤ nBranch c ∧ nBranch c ≤ 2*(S dl+S du) at D
  change |2*(S vf-S vu)| ≤ nBranch c ∧ nBranch c ≤ 2*(S vf+S vu) at V
  have eq1 : p*a+r*b=S hl+S dl := by
    rw [← eqF1]; dsimp [S]; simp_rw [(coeffs _).1,Finset.sum_sub_distrib,Finset.sum_neg_distrib]; ring
  have eq2 : -p*b+r*(a+b)=S du := by rw [← eqF2]; rfl
  have eq3 : q*a+t*b=S dl := by
    rw [← eqG1]; dsimp [S]; simp_rw [(coeffs _).2.2.1,Finset.sum_neg_distrib]; ring
  have eq4 : -q*b+t*(a+b)=S vu+S du := by
    rw [← eqG2]; dsimp [S]; simp_rw [(coeffs _).2.2.2,Finset.sum_add_distrib]
  have balances : ∀ f : Dir → Dir, Function.Bijective f →
      hf f-hl f=dl f-du f ∧ hf f-hl f=vu f-vf f := by decide
  have e1 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => (balances (c x) (hc.A x)).1)
  have e2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => (balances (c x) (hc.A x)).2)
  simp only [Finset.sum_sub_distrib] at e1 e2
  have limit (f : (Dir → Dir) → ℤ) (one : ∀ u, f u≤1) : S f ≤ normSq a b := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => one (c x))
    simpa [S,← Nat.card_eq_fintype_card,cell_order ha hb cop] using h
  refine ⟨⟨p,q,r,t,S hf,S hl,S dl,S du,S vf,S vu,?_,⟨e1,e2⟩,card,H,D,V,eq1,eq2,eq3,eq4,
    ⟨limit hl (by decide),limit dl (by decide),limit vu (by decide)⟩⟩⟩
  dsimp [S]; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Finset.sum_nonneg <;> intro x _ <;>
    simp [hf,hl,dl,du,vf,vu] <;> split <;> decide

/-- Constructs the period data from an arbitrary escaping coloring.
The determinant follows by summation by parts on the dual mesh. -/
theorem escape_period {a b : ℤ} [Fintype (TorusCell a b)]
    (ha : b<a) (hb : 0<b) (cop : IsCoprime a b)
    (c : Labels a b) (hc : Proper c) (esc : ¬ Relation.ReflTransGen Kempe (global 1) c) :
    ∃ m : ℤ, 0 < m ∧ nBranch c = 2*m ∧ Nonempty (PeriodData a b m) := by
  obtain ⟨I⟩ := integral_period ha hb cop c hc
  let m := I.p*I.t-I.q*I.r
  have card : nBranch c=2*m := I.twice_det
  have pos : 0<m := by have := escape_positive cop c hc esc; omega
  have H := I.H; have D := I.D; have V := I.V
  rw [abs_le] at H D V
  have half (u v : ℤ) (h : (-nBranch c ≤ 2*(u-v) ∧ 2*(u-v) ≤ nBranch c) ∧ nBranch c ≤ 2*(u+v)) :
      (-(m:ℝ) ≤ (u:ℝ)-v ∧ (u:ℝ)-v ≤ m) ∧ (m:ℝ) ≤ (u:ℝ)+v := by
    exact_mod_cast (show (-m ≤ u-v ∧ u-v ≤ m) ∧ m ≤ u+v by omega)
  have hh := half _ _ H; have hd := half _ _ D; have hv := half _ _ V
  refine ⟨m,pos,card,⟨?_⟩⟩
  refine {
    p:=I.p, q:=I.q, r:=I.r, t:=I.t
    x:=((I.hf:ℝ)+I.hl)/2, y:=((I.dl:ℝ)+I.du)/2, z:=((I.vf:ℝ)+I.vu)/2
    e:=((I.hl:ℝ)-I.hf+I.dl-I.du)/2, f:=((I.dl:ℝ)-I.du)/2
    g:=((I.du:ℝ)-I.dl)/2, h:=((I.du:ℝ)-I.dl+I.vu-I.vf)/2
    detA:=abs_of_pos pos
    lx:=by linarith [hh.2]
    ly:=by linarith [hd.2]
    lz:=by linarith [hv.2]
    be:=?_, bf:=?_, bg:=?_, bh:=?_, w11:=?_, w12:=?_, w21:=?_, w22:=?_ }
  all_goals try (rw [abs_le]; constructor <;> linarith [hh.1.1,hh.1.2,hd.1.1,hd.1.2,hv.1.1,hv.1.2])
  all_goals push_cast at *
  · have h : (I.p:ℝ)*a+I.r*b=(I.hl:ℝ)+I.dl := by exact_mod_cast I.w11
    linarith only [h]
  · have h : (I.q:ℝ)*a+I.t*b=(I.dl:ℝ) := by exact_mod_cast I.w12
    linarith only [h]
  · have h : -(I.p:ℝ)*b+I.r*(a+b)=(I.du:ℝ) := by exact_mod_cast I.w21
    linarith only [h]
  · have h : -(I.q:ℝ)*b+I.t*(a+b)=(I.vu:ℝ)+I.du := by exact_mod_cast I.w22
    linarith only [h]

/-- The manuscript's lower bound in denominator-free integer form. -/
theorem universal_lower {a b : ℤ} [Fintype (TorusCell a b)] (ha : b<a) (hb : 0<b)
    (cop : IsCoprime a b) (c : Labels a b) (hc : Proper c)
    (esc : ¬ Relation.ReflTransGen Kempe (global 1) c) :
    b*b ≤ 792*nBranch c ∨ a ≤ 792*b*nBranch c := by
  obtain ⟨m,hm,n,⟨D⟩⟩ := escape_period ha hb cop c hc esc
  rcases D.universal_of_period ha hb hm with h|h
  · left; rw [n]; linarith
  · right; rw [n]; linarith

end Toroidal
