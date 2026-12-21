import Toroidal.Lattice
import Toroidal.Period
import Mathlib.Data.ZMod.QuotientGroup

namespace Toroidal

/-- The cell character sends (x,y) to b*x+a*y modulo the index. -/
private def character (a b : ℤ) (k : ℕ) : Cell →+ ZMod k where
  toFun z := ((b*z.1+a*z.2 : ℤ) : ZMod k)
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem cell_order {a b : ℤ} (ab : b<a) (b0 : 0<b) (cop : IsCoprime a b) :
    (Nat.card (TorusCell a b) : ℤ) = normSq a b := by
  let k := (normSq a b).toNat
  have a0 := b0.trans ab
  have kp : 0 < normSq a b := by unfold normSq; positivity
  have cast : (k:ℤ)=normSq a b := Int.toNat_of_nonneg kp.le
  let φ := character a b k
  obtain ⟨u,v,bez⟩ := cop
  have sur : Function.Surjective φ := by
    intro z
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective z
    refine ⟨(v*n,u*n),?_⟩
    change ((b*(v*n)+a*(u*n):ℤ):ZMod k) = n
    congr 1; linear_combination n*bez
  have ker : φ.ker=lattice a b := by
    ext ⟨x,y⟩
    change (((b*x+a*y:ℤ):ZMod k)=0) ↔ ∃ pq : Cell, periodMap a b pq=(x,y)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,cast]
    constructor
    · rintro ⟨q,eq⟩
      let X := x-q*b
      let Y := q*(a+b)-y
      have rel : b*X=a*Y := by dsimp [X,Y]; unfold normSq at eq; linarith
      let p := u*X+v*Y
      have pa : p*a=X := by dsimp [p]; linear_combination X*bez-v*rel
      have pb : p*b=Y := by dsimp [p]; linear_combination Y*bez+u*rel
      refine ⟨(p,q),?_⟩
      ext <;> simp only [periodMap,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.mk.injEq] <;>
        dsimp [X,Y] at pa pb <;> linarith
    · rintro ⟨⟨p,q⟩,eq⟩
      have e1 := congrArg Prod.fst eq
      have e2 := congrArg Prod.snd eq
      change p*a+q*b=x at e1
      change -p*b+q*(a+b)=y at e2
      exact ⟨q,by rw [← e1,← e2]; unfold normSq; ring⟩
  have card : Nat.card (TorusCell a b)=k := by
    change Nat.card (Cell ⧸ lattice a b)=k
    rw [← ker,Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ sur).toEquiv,Nat.card_zmod]
  rw [card,cast]

noncomputable def finiteCells {a b : ℤ} (ab : b<a) (b0 : 0<b) (cop : IsCoprime a b) :
    Fintype (TorusCell a b) := by
  have e := cell_order ab b0 cop
  have a0 := b0.trans ab
  have k0 : 0 < normSq a b := by unfold normSq; positivity
  have pos : 0 < Nat.card (TorusCell a b) := by omega
  haveI := Nat.finite_of_card_ne_zero pos.ne'
  exact Fintype.ofFinite _

end Toroidal
