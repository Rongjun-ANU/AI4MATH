import Toroidal.Main
import Toroidal.Growth

namespace Toroidal
open Filter
open scoped Topology

def frameAt {a b : ℤ} (c : Labels a b) (x : Vertex (TorusCell a b)) : Dir → Dir :=
  if x.1 then atB c x.2 else c x.2

/-- Number of vertices where all three edge colors differ. -/
noncomputable def cost {a b : ℤ} (c g : Labels a b) : ℕ :=
  Nat.card {x : Vertex (TorusCell a b) // ∀ d, frameAt c x d ≠ frameAt g x d}

theorem cost_eq_count {a b : ℤ} [Fintype (TorusCell a b)] (c : Labels a b) :
    (cost c (global 1) : ℤ) = nBranch c := by
  classical
  let P := fun v : Vertex (TorusCell a b) => ∀ d, frameAt c v d ≠ frameAt (global 1) v d
  change (Nat.card {v // P v} : ℤ)=_
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  push_cast
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [P,nBranch,branching,frameAt,atB,global,add_comm]
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]; push_cast; rfl

def Escapes {a b : ℤ} (c : Labels a b) :=
  Proper c ∧ ¬Relation.ReflTransGen Kempe (global 1) c

noncomputable def canonicalBeta (a b : ℤ) : ℕ := sInf {n | ∃ c : Labels a b, Escapes c ∧ cost c (global 1)=n}

theorem beta_le {a b : ℤ} {c : Labels a b} (esc : Escapes c) :
    canonicalBeta a b ≤ cost c (global 1) := Nat.sInf_le ⟨c,esc,rfl⟩

theorem exists_minimizer {a b : ℤ} {c : Labels a b} (esc : Escapes c) :
    ∃ g : Labels a b, Escapes g ∧ cost g (global 1)=canonicalBeta a b :=
  Nat.sInf_mem (show {n | ∃ g : Labels a b, Escapes g ∧ cost g (global 1)=n}.Nonempty
    from ⟨_,c,esc,rfl⟩)

theorem disk_budget {a b : ℕ} (ab : b<a) (hb : 0<b) (cop : IsCoprime (a:ℤ) (b:ℤ)) :
    ∃ c : Labels a b, Escapes c ∧ cost c (global 1)=6*b^2 := by
  obtain ⟨A,B,escape,count⟩ := Disk.disk_escape ab hb cop
  let c := Disk.labels a b false
  refine ⟨c,⟨⟨A,B⟩,escape⟩,?_⟩
  have eq (x : Vertex (TorusCell a b)) :
      (∀ d, frameAt c x d ≠ frameAt (global 1) x d) ↔ Disk.Branch a b x := by
    obtain ⟨s,y⟩ := x
    cases s
    · rfl
    · apply forall_congr'; intro d
      change Disk.labels a b false (y-project a b (offset d)) d ≠ d ↔ Disk.labels a b true y d ≠ d
      rw [Disk.agree ab hb,sub_add_cancel]
  exact (Nat.card_congr (Equiv.subtypeEquivRight eq)).trans count

theorem beta_bounds {a b : ℕ} (ab : b<a) (hb : 0<b) (cop : IsCoprime (a:ℤ) (b:ℤ)) :
    canonicalBeta a b ≤ 6*b^2 ∧
    (b*b ≤ 792*canonicalBeta a b ∨ a ≤ 792*b*canonicalBeta a b) := by
  obtain ⟨w,hw,wcost⟩ := disk_budget ab hb cop
  refine ⟨wcost ▸ beta_le hw,?_⟩
  obtain ⟨g,hg,hgcost⟩ := exists_minimizer hw
  letI := finiteCells (by exact_mod_cast ab) (by exact_mod_cast hb) cop
  have e := universal_lower (by exact_mod_cast ab) (by exact_mod_cast hb) cop g hg.1 hg.2
  rw [← cost_eq_count,hgcost] at e
  exact_mod_cast e

/-- Connectedness at budget n means every proper coloring is reachable from
the canonical one. Cost is symmetric, so this is equivalent to connectivity. -/
def BudgetStep (a b : ℤ) (n : ℕ) (x y : Labels a b) := Proper y ∧ cost y x ≤ n
def Connects (a b : ℤ) (n : ℕ) := ∀ c : Labels a b, Proper c →
  Relation.ReflTransGen (BudgetStep a b n) (global 1) c
noncomputable def graphBeta (a b : ℤ) : ℕ := sInf {n | Even n ∧ Connects a b n}

private def relabel {a b : ℤ} (π : Equiv.Perm Dir) (c : Labels a b) : Labels a b :=
  fun x d => π (c x d)

theorem beta_le_connecting {a b : ℤ} (cop : IsCoprime a b) (n : ℕ) (conn : Connects a b n)
    {c : Labels a b} (esc : Escapes c) : canonicalBeta a b ≤ n := by
  by_contra! small
  have closed (y : Labels a b) (path : Relation.ReflTransGen (BudgetStep a b n) (global 1) y) :
      ∃ π, y=global π := by
    induction path with
    | refl => exact ⟨1,rfl⟩
    | @tail y z _ step ih =>
      obtain ⟨π,rfl⟩ := ih
      let g := relabel π.symm z
      have proper : Proper g := ⟨fun x => π.symm.bijective.comp (step.1.A x),
        fun x => π.symm.bijective.comp (step.1.B x)⟩
      have eq : cost g (global 1)=cost z (global π) := by
        apply Nat.card_congr
        apply Equiv.subtypeEquivRight
        rintro ⟨s,x⟩
        cases s <;> apply forall_congr' <;> intro d <;>
          simp [frameAt,g,relabel,global,atB,Equiv.symm_apply_eq]
      by_cases k : Relation.ReflTransGen Kempe (global 1) g
      · obtain ⟨σ,h⟩ := (singleton_class cop _).1 k
        refine ⟨π*σ,?_⟩
        funext x d
        have e := congrFun (congrFun h x) d
        exact (π.symm_apply_eq.mp e)
      · have bnd := beta_le (show Escapes g from ⟨proper,k⟩)
        rw [eq] at bnd
        exact False.elim ((not_le.mpr small) (bnd.trans step.2))
  exact esc.2 ((singleton_class cop _).2 (closed _ (conn c esc.1)))

theorem beta_le_graph {a b : ℕ} (ab : b<a) (hb : 0<b) (cop : IsCoprime (a:ℤ) (b:ℤ)) :
    canonicalBeta a b ≤ graphBeta a b := by
  classical
  letI := finiteCells (by exact_mod_cast ab) (by exact_mod_cast hb) cop
  let n := Fintype.card (Vertex (TorusCell a b))
  have bound (g c : Labels a b) : cost g c ≤ n := by
    unfold cost; rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _
  have some : {j | Even j ∧ Connects (a:ℤ) (b:ℤ) j}.Nonempty :=
    ⟨2*n,even_two_mul _,fun c hc => Relation.ReflTransGen.single ⟨hc,by have := bound c (global 1); omega⟩⟩
  have h := Nat.sInf_mem some
  obtain ⟨c,esc,_⟩ := disk_budget ab hb cop
  exact beta_le_connecting cop _ h.2 esc

theorem diagonal (b : ℕ) (hb : 0<b) :
    let a := b^3+1;
    let n := 2*(a^2+a*b+b^2);
    b^2 ≤ 792*canonicalBeta (a:ℕ) b ∧ canonicalBeta (a:ℕ) b ≤ 6*b^2 ∧
    2*b^6 ≤ n ∧ n ≤ 14*b^6 ∧ canonicalBeta (a:ℕ) b ≤ graphBeta (a:ℕ) b := by
  let a := b^3+1
  have ab : b<a := by dsimp [a]; nlinarith [Nat.pow_le_pow_right hb (show 1≤3 by decide)]
  have cop : IsCoprime (a:ℤ) (b:ℤ) := by
    refine ⟨1,-(b:ℤ)^2,?_⟩; dsimp [a]; push_cast; ring
  obtain ⟨up,low⟩ := beta_bounds ab hb cop
  refine ⟨?_,up,?_,?_,beta_le_graph ab hb cop⟩
  · change b^2 ≤ 792*canonicalBeta (a:ℤ) b
    rcases low with h|h
    · rw [pow_two]; exact h
    · by_contra! bad
      have t := Nat.mul_lt_mul_of_pos_left bad hb
      change b^3+1 ≤ 792*b*canonicalBeta (a:ℤ) b at h
      nlinarith
  · nlinarith
  ·
    have e (i : ℕ) (h : i≤6) : b^i ≤ b^6 := Nat.pow_le_pow_right hb h
    nlinarith [e 4 (by decide),e 3 (by decide),e 2 (by decide),e 1 (by decide),e 0 (by decide)]

theorem irrational_beta {A B : ℕ → ℕ} {ρ : ℝ} (irr : Irrational ρ)
    (ab : ∀ n, B n<A n) (hb : ∀ n, 0<B n) (cop : ∀ n, IsCoprime (A n:ℤ) (B n:ℤ))
    (big : Tendsto B atTop atTop) (ratio : Tendsto (fun n => (A n:ℝ)/B n) atTop (𝓝 ρ)) :
    Tendsto (fun n => canonicalBeta (A n) (B n)) atTop atTop := by
  classical
  have ex (n) : ∃ m : ℤ, 0<m ∧ (canonicalBeta (A n) (B n):ℤ)=2*m ∧ Nonempty (PeriodData (A n) (B n) m) := by
    obtain ⟨w,hw,_⟩ := disk_budget (ab n) (hb n) (cop n)
    obtain ⟨c,hc,cc⟩ := exists_minimizer hw
    letI := finiteCells (by exact_mod_cast ab n) (by exact_mod_cast hb n) (cop n)
    have e := escape_period (by exact_mod_cast ab n) (by exact_mod_cast hb n) (cop n) c hc.1 hc.2
    simpa only [← cost_eq_count,cc] using e
  choose M pos eq matrices using ex
  have grows := PeriodData.irrational_growth irr (fun n => by exact_mod_cast ab n)
    (fun n => by exact_mod_cast hb n) pos (fun n => (matrices n).some) (tendsto_natCast_atTop_atTop.comp big) ratio
  apply tendsto_atTop.2
  intro K
  filter_upwards [tendsto_atTop.1 grows (K:ℤ)] with n h
  have := eq n
  omega

end Toroidal
