import Toroidal.Main
import Toroidal.Theta

namespace Toroidal

/-- With two branches, the two integral chains already give the two
endpoint differences after a unimodular change of columns. -/
theorem two_necessary {a b : ℤ} [Fintype (TorusCell a b)] (ab : b<a) (hb : 0<b)
    (cop : IsCoprime a b) (c : Labels a b) (hc : Proper c) (two : nBranch c=2) : a-b=1 := by
  obtain ⟨I⟩ := integral_period ab hb cop c hc
  have det : I.p*I.t-I.q*I.r=1 := by linarith [I.twice_det]
  obtain ⟨h0,l0,d0,u0,f0,v0⟩ := I.nonneg
  have H := I.H; have D := I.D; have V := I.V
  rw [abs_le] at H D V
  obtain ⟨balD,balV⟩ := I.balance
  have area : (I.hl+I.dl)*(I.vu+I.du)-I.dl*I.du=normSq a b := by
    rw [← I.w11,← I.w22,← I.w12,← I.w21]
    unfold normSq
    linear_combination (a*a+a*b+b*b)*det
  have k0 : 0 < normSq a b := by have := hb.trans ab; unfold normSq; positivity
  by_cases sym : I.du=I.dl
  · exfalso
    have lensH : 1 ≤ I.hl := by omega
    have lensD : 1 ≤ I.dl := by omega
    have lensV : 1 ≤ I.vu := by omega
    apply Theta.no_even (x:=I.hl) (y:=I.dl) (z:=I.vu) (q:=I.r-I.q) ab hb cop lensH lensD lensV
    · rw [sym] at area; linarith
    · unfold normSq
      linear_combination (norm := (simp only [sym]; ring)) -(b)*I.w11+(a+b)*I.w12-a*I.w21-b*I.w22
  · let δ := I.du-I.dl
    have unit : δ=1 ∨ δ= -1 := by dsimp [δ]; omega
    apply (Theta.odd_endpoint (p:=I.p-I.q) (q:=I.r-I.t) (r:=I.q) (s:=I.t)
      (X:=I.hl) (V:=I.vu) (Z:=I.dl) (δ:=δ) ab hb unit l0 v0 d0
      (by dsimp [δ]; omega) ?_ ?_ ?_ ?_ ?_ I.w12.symm ?_ ?_).1
    · by_contra! bad
      have L : I.hl=0 := by omega
      have U : I.vu=0 := by omega
      rw [L,U] at area; nlinarith
    · dsimp [δ]; by_contra! bad
      have Z : I.vu=0 := by omega
      have U : I.du=0 := by omega
      rw [Z,U] at area; nlinarith
    · by_contra! bad
      have L : I.hl=0 := by omega
      have D : I.dl=0 := by omega
      rw [L,D] at area; nlinarith
    · linear_combination -I.w11+I.w12
    · linear_combination I.w21-I.w22
    · dsimp [δ]; linear_combination -I.w22+I.w12
    · linarith

end Toroidal
