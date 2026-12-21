/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.TorusLifts

namespace JFlat.Heawood
variable {p q t : ℤ}

def lattice (p q t r s : ℤ) : Prop := ∃ k m : ℤ, r = k*p-m*t ∧ s = m*q

theorem halve {r s : ℤ} (hp : p%2 = 1) (hq : q%2 = 1)
    (h : lattice p q t (2*r) (2*s)) : lattice p q t r s := by
  obtain ⟨k,m,a,b⟩ := h
  have v : (m*q)%2 = 0 := by omega
  rw [Int.mul_emod,hq,mul_one,Int.emod_emod] at v
  have u : (m*t)%2 = 0 := by rw [Int.mul_emod,v]; simp
  have w : (k*p)%2 = 0 := by omega
  rw [Int.mul_emod,hp,mul_one,Int.emod_emod] at w
  refine ⟨k/2,m/2,?_,?_⟩
  · linarith only [a,congrArg (· * p) (show 2*(k/2) = k by omega),
        congrArg (· * t) (show 2*(m/2) = m by omega)]
  · linarith only [b,congrArg (· * q) (show 2*(m/2) = m by omega)]

structure Cycle (p q t : ℤ) where
  r : ℤ
  s : ℤ
  len : 0 < r+s
  closed : lattice p q t r s
  path : Lift (r+s) s
  simple : ∀ i l : ℤ, 0 < l → l < r+s →
    let a := path.y (i+l) - path.y i
    ¬ lattice p q t (l-a) a

def distinct (a b : Cycle p q t) := ∀ i, a.path.y i ≠ b.path.y i

theorem hit_half {l v r s : ℤ} (x : Lift l v) (d : l = 2*r) (e : v = 2*s) :
    ∃ i, x.y (i+r) - x.y i = s := by
  subst l; subst v; exact half_window x

theorem primitive_cycle (hp : p%2 = 1) (hq : q%2 = 1) (x : Cycle p q t) :
    x.r%2 = 1 ∨ x.s%2 = 1 := by
  by_contra h
  have e : x.r = 2*(x.r/2) := by omega
  have f : x.s = 2*(x.s/2) := by omega
  have pos := x.len
  have c := x.closed
  rw [e,f] at c
  obtain ⟨i,k⟩ := hit_half (r:=x.r/2+x.s/2) x.path (by omega) f
  have d := x.simple i (x.r/2+x.s/2) (by omega) (by omega)
  dsimp only at d
  rw [k,add_sub_cancel_right] at d
  exact d (halve hp hq c)

theorem parity_equal (hp : p%2 = 1) (hq : q%2 = 1) {x z : Cycle p q t}
    (h : distinct x z) : x.r%2 = z.r%2 ∧ x.s%2 = z.s%2 := by
  have a := primitive_cycle hp hq x
  have b := primitive_cycle hp hq z
  have e : z.r*x.s = x.r*z.s := by linarith only [parallel x.path z.path h]
  have k := congrArg (fun j => j%2) e
  rw [Int.mul_emod,Int.mul_emod x.r] at k
  have bits (n : ℤ) : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases bits x.r with u|u <;> rcases bits x.s with v|v <;> simp [u,v] at k <;> omega

def horiz (xs : List (Cycle p q t)) := (xs.map Cycle.r).sum
def vert (xs : List (Cycle p q t)) := (xs.map Cycle.s).sum

theorem totals (z : Cycle p q t) (xs : List (Cycle p q t))
    (h : ∀ x ∈ xs, x.r%2 = z.r%2 ∧ x.s%2 = z.s%2) :
    horiz xs%2 = ((xs.length:ℤ)*z.r)%2 ∧ vert xs%2 = ((xs.length:ℤ)*z.s)%2 := by
  induction xs with
  | nil => simp [horiz,vert]
  | cons a l ih =>
    obtain ⟨u,v⟩ := h a (by simp)
    obtain ⟨m,n⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change (a.r + horiz l)%2 = _ ∧ (a.s + vert l)%2 = _
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [Int.add_emod a.r,Int.add_emod a.s,u,v,m,n,
        Int.add_emod ((l.length:ℤ)*z.r) z.r,Int.add_emod ((l.length:ℤ)*z.s) z.s]
    simp [add_comm]

/-- The exponent from the cycle decomposition is odd precisely for
odd horizontal and vertical totals. -/
theorem sign_parity (hp : p%2 = 1) (hq : q%2 = 1) (xs : List (Cycle p q t))
    (h : xs.Pairwise distinct) :
    (horiz xs + vert xs - xs.length)%2 = 1 ↔ horiz xs%2 = 1 ∧ vert xs%2 = 1 := by
  cases xs with
  | nil => simp [horiz,vert]
  | cons x xs =>
    have common : ∀ y ∈ x::xs, y.r%2 = x.r%2 ∧ y.s%2 = x.s%2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|u
      · exact ⟨rfl,rfl⟩
      · obtain ⟨a,b⟩ := parity_equal hp hq ((List.pairwise_cons.mp h).1 y u)
        exact ⟨a.symm,b.symm⟩
    obtain ⟨a,b⟩ := totals x _ common
    rw [Int.mul_emod] at a b
    have k := primitive_cycle hp hq x
    have bits (n : ℤ) : n%2 = 0 ∨ n%2 = 1 := by omega
    rcases bits ((x::xs).length:ℤ) with v|v <;> simp only [v,zero_mul,one_mul] at a b <;> omega

def exponent (xs : List (Cycle p q t)) := horiz xs + vert xs - (xs.length:ℤ)
def both (xs : List (Cycle p q t)) := horiz xs%2 = 1 ∧ vert xs%2 = 1

set_option maxHeartbeats 1200000 in
/-- What remains of the charge test once the vertex-permutation
factorization supplies the parity of the number of negative vertices. -/
theorem charge_test (hp : p%2 = 1) (hq : q%2 = 1)
    (x y z : List (Cycle p q t)) (hx : x.Pairwise distinct)
    (hy : y.Pairwise distinct) (hz : z.Pairwise distinct) (m n : ℤ)
    (odd : n%2 = 1) (hr : horiz x+horiz y+horiz z = n)
    (hs : vert x+vert y+vert z = n)
    (factor : m%2 = (exponent x+exponent y+exponent z)%2) :
    4 ∣ 2*n-2*m ↔ both x ∨ both y ∨ both z := by
  have a := sign_parity hp hq x hx
  have b := sign_parity hp hq y hy
  have c := sign_parity hp hq z hz
  unfold exponent at factor
  unfold both
  have f (v : ℤ) : v%2 = 0 ∨ v%2 = 1 := by omega
  rcases f (horiz x) with u|u <;> rcases f (vert x) with v|v <;>
    rcases f (horiz y) with w|w <;> rcases f (vert y) with l|l <;> omega

end JFlat.Heawood
