import Toroidal.Period
import Mathlib.RingTheory.Coprime.Lemmas

namespace Toroidal.Theta

/-- Arithmetic obstruction for a two-branch placement with three even rays. -/
theorem no_even {a b x y z q : ℤ} (ha : b < a) (hb : 0 < b) (cop : IsCoprime a b)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (area : x*y+y*z+z*x = normSq a b) (skew : b*(x+y+z) = q*normSq a b) : False := by
  obtain ⟨u,v,bez⟩ := cop
  let k := normSq a b
  have ck : IsCoprime k b := by
    refine ⟨u^2,2*u*a*v+v^2*b-u^2*(a+b),?_⟩
    dsimp [k,normSq]
    linear_combination (u*a+v*b+1)*bez
  have dvd : k ∣ x+y+z := ck.dvd_of_dvd_mul_left (by exact ⟨q,skew.trans (mul_comm ..)⟩)
  have k7 : 7 ≤ k := by
    dsimp [k,normSq]
    nlinarith [mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+2 by omega),
      mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ a by omega), mul_self_nonneg (b-1)]
  have le := Int.le_of_dvd (by omega : 0 < x+y+z) dvd
  change x*y+y*z+z*x=k at area
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz),
    mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hx)]

/-- Both odd-ray endpoint types. The signed unit is +1 for the first type and
-1 for the second. The four equations express actual endpoint differences in W. -/
theorem odd_endpoint {a b p q r s X V Z δ : ℤ} (ha : b < a) (hb : 0 < b)
    (unit : δ=1 ∨ δ= -1) (x0 : 0 ≤ X) (v0 : 0 ≤ V) (z0 : 0 ≤ Z)
    (v1 : 0 ≤ V+δ) (nz1 : 0 < X+V) (nz2 : 0 < Z+(V+δ)) (nz3 : 0 < X+Z)
    (hx : X=p*a+q*b) (hv : V=p*b-q*(a+b))
    (hz : Z=r*a+s*b) (hw : V+δ=s*a-r*(a+b)) (det : p*s-q*r=1) :
    a-b=1 ∧ δ=1 := by
  let k := normSq a b
  have A := hb.trans ha
  have kp : 0 < k := by dsimp [k,normSq]; positivity
  have idp : k*p=(a+b)*X+b*V := by dsimp [k,normSq]; rw [hx,hv]; ring
  have ids : k*s=b*Z+a*(Z+V+δ) := by
    dsimp [k,normSq]; linear_combination -(a+b)*hz-a*hw
  have P : 0 < p := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos kp.le h, mul_pos hb nz1, mul_nonneg A.le x0]
  have T : 0 < s := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos kp.le h, mul_pos hb nz2,
      mul_nonneg (sub_nonneg.mpr ha.le) (add_nonneg z0 v1)]
  have zeros : q=0 ∨ r=0 := by
    by_contra! ne
    rcases lt_trichotomy q 0 with Q|Q|Q <;> rcases lt_trichotomy r 0 with R|R|R
    all_goals try omega
    · have rel : p*Z-r*X=b := by linear_combination p*hz-r*hx+b*det
      have sum : X+Z ≤ b := by
        nlinarith [mul_nonneg (show 0 ≤ p-1 by omega) z0,
          mul_nonneg (show 0 ≤ -r-1 by omega) x0]
      let F := a*Z+(a+b)*X
      have lo : b < F := by
        dsimp [F]; nlinarith [mul_nonneg A.le (show 0 ≤ X+Z-1 by omega),mul_nonneg hb.le x0]
      have hi : F+b < k := by
        dsimp [F,k,normSq]
        nlinarith [mul_nonneg (show 0 ≤ a+b by omega) (sub_nonneg.mpr sum),mul_nonneg hb.le z0,
          mul_nonneg A.le (show 0 ≤ a-1 by omega)]
      have identity : δ*b=(-r-p)*k+F := by
        dsimp [F,k,normSq]
        linear_combination b*hw-b*hv-a*hz-(a+b)*hx
      by_cases t : 0 ≤ -r-p
      · have := mul_nonneg t kp.le
        rcases unit with rfl|rfl <;> linarith
      · have := mul_nonpos_of_nonpos_of_nonneg (show -r-p+1 ≤ 0 by omega) kp.le
        rcases unit with rfl|rfl <;> linarith
    · nlinarith [mul_neg_of_neg_of_pos Q R, mul_nonneg (show 0 ≤ p-1 by omega) (show 0 ≤ s by omega)]
    · nlinarith [mul_neg_of_pos_of_neg Q R, mul_nonneg (show 0 ≤ p-1 by omega) (show 0 ≤ s by omega)]
    · have qsmall : q < p := by
        by_contra! h
        nlinarith [mul_le_mul_of_nonneg_right h hb.le,mul_pos Q A]
      have rsmall : r < s := by
        by_contra! h
        nlinarith [mul_le_mul_of_nonneg_right h A.le,mul_pos R hb]
      nlinarith [mul_nonneg (show 0 ≤ p-q-1 by omega) T.le,
        mul_nonneg (show 0 ≤ s-r-1 by omega) Q.le]
  have prod : p*s=1 := by rcases zeros with h|h <;> simpa [h] using det
  have pe : p=1 := by nlinarith [mul_nonneg P.le (show 0 ≤ s-1 by omega)]
  have se : s=1 := by simpa [pe] using prod
  subst p; subst s
  rcases zeros with h|h
  · subst q
    simp at hv hw hx hz
    have r0 : r=0 := by
      rcases lt_trichotomy r 0 with h|h|h
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show r+1 ≤ 0 by omega) A.le]
      · exact h
      · nlinarith [mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ a+b by omega)]
    subst r; simp_all <;> omega
  · subst r
    simp at hw hv
    by_cases q0 : q=0
    · subst q; simp_all <;> omega
    · have neg : q ≤ -1 := by
        by_contra! h
        nlinarith [mul_nonneg (show 0 ≤ q-1 by omega) (show 0 ≤ a+b by omega)]
      have := mul_nonpos_of_nonpos_of_nonneg (show q+1 ≤ 0 by omega) (show 0 ≤ a+b by omega)
      rcases unit with rfl|rfl <;> nlinarith

end Toroidal.Theta
