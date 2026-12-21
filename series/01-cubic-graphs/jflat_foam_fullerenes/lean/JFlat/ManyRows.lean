/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Balanced

namespace JFlat.Heawood
variable {p q t : ℤ}

/-- Horizontal displacement before row j. Between successive rows
there is exactly one vertical step, including the final wrap by t. -/
def offset (p r j : ℤ) := min r (j*(p-1))

structure Rows (p q t r : ℤ) : Prop where
  odd : r % 2 = 1 ∧ q % 2 = 1
  first : offset p r 0 = 0
  last : offset p r q = r
  wrap : (r+t)%p = 0
  lengths : ∀ j, 0 ≤ j → j < q →
    0 ≤ offset p r (j+1) - offset p r j ∧ offset p r (j+1) - offset p r j < p
  simple : ∀ j i k, 0 ≤ j → j < q → offset p r j ≤ i → i < k →
    k ≤ offset p r (j+1) → i % p ≠ k % p

theorem many_rows (hp : 3 ≤ p) (hq : 3 ≤ q) (op : p%2 = 1) (oq : q%2 = 1)
    (ht : 0 ≤ t) (u : t < p) : ∃ r, 1 ≤ r ∧ r ≤ 2*p-1 ∧ Rows p q t r := by
  have cap : 2*p-1 ≤ q*(p-1) := by
    nlinarith [mul_nonneg (show 0 ≤ q-3 by omega) (show 0 ≤ p-1 by omega)]
  obtain ⟨r,r1,r2,k,z⟩ : ∃ r : ℤ, 1 ≤ r ∧ r ≤ 2*p-1 ∧ r%2 = 1 ∧ (r+t)%p = 0 := by
    by_cases e : t%2 = 0
    · exact ⟨p-t,by omega,by omega,by omega,by simp⟩
    · exact ⟨2*p-t,by omega,by omega,by omega,by simp⟩
  have len (j : ℤ) : 0 ≤ offset p r (j+1) - offset p r j ∧
      offset p r (j+1) - offset p r j < p := by
    unfold offset
    rw [add_mul,one_mul]
    omega
  refine ⟨r,r1,r2,⟨k,oq⟩,by simp [offset,show 0 ≤ r by omega],
    min_eq_left (r2.trans cap),z,fun j _ _ => len j,?_⟩
  intro j i m _ _ h l v e
  have g := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e.symm
  have h' : m-i < p := by have := (len j).2; omega
  rw [Int.emod_eq_of_lt (by omega) h'] at g
  omega

theorem short_walk (l : 2 ≤ t) (u : t < p) :
    Walk p t (p-t) 1 (fun j => if j ≤ p-t then 0 else 1) := by
  refine ⟨ite_eq_left (by omega),ite_eq_right (by omega),?_,?_,?_⟩
  · intro i _ hi
    split_ifs <;> omega
  · dsimp only [pos]
    rw [ite_eq_right (by omega),mul_one,show p-t+1+(t-1) = p by ring]
    exact Int.emod_self
  · intro i j li ij uj
    dsimp only [pos]
    rw [ite_eq_left (by omega),ite_eq_left (by omega),mul_zero,add_zero,add_zero,
      Int.emod_eq_of_lt li (by omega),Int.emod_eq_of_lt (by omega) (by omega : j < p)]
    exact ij.ne

theorem one_row (hp : p%2 = 1) (l : 2 ≤ t) (u : t < p)
    (ex : ¬(p = 7 ∧ (t = 3 ∨ t = 5))) :
    ∃ z a b : ℤ, ∃ y : ℤ → ℤ, (z = t ∨ z = p+1-t) ∧ 0 < a ∧ 0 < b ∧
      a%2 = 1 ∧ b%2 = 1 ∧ Walk p z a b y := by
  let z := min t (p+1-t)
  have e : z = t ∨ z = p+1-t := min_choice _ _
  have lo : 2 ≤ z := by unfold z; omega
  have hi : 2*z ≤ p+1 := by unfold z; omega
  have small : z < p := by omega
  by_cases k : z%2 = 0
  · exact ⟨z,p-z,1,_,e,by omega,by decide,by omega,by decide,short_walk lo small⟩
  have odd : z%2 = 1 := by omega
  have three : 3 ≤ z := by omega
  obtain ⟨a,b,ha,hb,oa,ob,eq,len⟩ := counts hp odd three hi (by omega)
  exact ⟨z,a,b,_,e,ha,hb,oa,ob,balanced ha hb lo ob eq len⟩

end JFlat.Heawood
