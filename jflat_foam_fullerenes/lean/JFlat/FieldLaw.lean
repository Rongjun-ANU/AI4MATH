/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Specialize

namespace JFlat.Disk
noncomputable section

/-- A characteristic-two field with a chosen primitive cube root. -/
structure Roots (K : Type) [Field K] where
  w : K
  two : (1 : K) + 1 = 0
  square : w * w = w + 1

namespace Roots
variable {K : Type} [Field K] (r : Roots K)

def val : ℕ → K
  | 0 => 0
  | 1 => 1
  | 2 => r.w
  | _ => r.w + 1

include r in
theorem twice (x : K) : x + x = 0 := by
  have h := congrArg (x * ·) r.two
  simpa [mul_add] using h

theorem small {x : ℕ} (h : x < 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega

theorem add {x y : ℕ} (hx : x < 4) (hy : y < 4) :
    (x ^^^ y) < 4 ∧ r.val (x ^^^ y) = r.val x + r.val y := by
  have left : (1 : K) + (r.w + 1) = r.w := by rw [add_comm r.w,← add_assoc,r.two,zero_add]
  have right : r.w + (r.w + 1) = 1 := by rw [← add_assoc,r.twice,zero_add]
  rcases small hx with rfl|rfl|rfl|rfl <;> rcases small hy with rfl|rfl|rfl|rfl <;>
    constructor
  all_goals first | decide | rfl | simp [val,r.twice,left,right,add_comm]

theorem mul {x y : ℕ} (hx : x < 4) (hy : y < 4) :
    prod4 x y < 4 ∧ r.val (prod4 x y) = r.val x * r.val y := by
  have third : r.w * (r.w + 1) = 1 := by
    rw [mul_add,r.square,mul_one,add_comm _ (1:K),add_assoc,r.twice,add_zero]
  have fourth : (r.w + 1) * (r.w + 1) = r.w := by
    rw [add_mul,third,one_mul,add_comm r.w,← add_assoc,r.two,zero_add]
  rcases small hx with rfl|rfl|rfl|rfl <;> rcases small hy with rfl|rfl|rfl|rfl <;>
    constructor
  all_goals first | decide | simp [prod4,val,r.square,third,fourth,mul_comm]


/-- The elementary symmetric parameters at the three evaluation roots. -/
theorem parameters :
    1 + r.w + (r.w + 1) = 0 ∧
    1 * r.w + r.w * (r.w + 1) + (r.w + 1) * 1 = 0 ∧
    1 * r.w * (r.w + 1) = 1 := by
  have third : r.w * (r.w + 1) = 1 := by
    rw [mul_add,r.square,mul_one,add_comm _ (1:K),add_assoc,r.twice,add_zero]
  refine ⟨?_,?_,by rw [one_mul,third]⟩
  · rw [add_comm (1:K),r.twice]
  · rw [one_mul,third,mul_one,r.twice]

/-- The missing root itself is an inverse square root of the pair sum. -/
theorem exponent {x : K} (h : x = 1 ∨ x = r.w ∨ x = r.w + 1) :
    (x * x) * x = 1 := by
  have third : r.w * (r.w + 1) = 1 := by simpa only [one_mul] using r.parameters.2.2
  rcases h with rfl | rfl | rfl
  · simp
  · rw [r.square,mul_comm,third]
  · rw [add_mul,third,one_mul,add_comm r.w,← add_assoc,r.two,zero_add,add_comm (1:K),third]

theorem recover_bit (a : ℕ) (smallA : a < 4) (u : F)
    (binary : r.val a = if u = 0 then 0 else 1) : u = digit a 0 := by
  have nz : r.w ≠ 0 := by
    intro eq
    have h := r.square
    simp [eq] at h
  have no : r.w ≠ 1 := by
    intro eq
    have h := r.square
    simp [eq,r.two] at h
  have ne : r.w + 1 ≠ 0 := by rw [← r.square]; exact mul_ne_zero nz nz

  have both : ∀ v : F, v = 0 ∨ v = 1 := by decide
  rcases both u with rfl | rfl <;> rcases small smallA with rfl|rfl|rfl|rfl <;>
    first | decide | simp [val,no,ne] at binary

/-- A full sum over boundary colorings, including zero entries. -/
def full (a b : Column) : K :=
  (a.entries.toList.zipIdx.map fun z => r.val z.1 * r.val b.entries[z.2]!).sum

def valid (a b : Column) : Prop :=
  a.support = a.entries.toList.zipIdx.filterMap (fun z =>
    if z.1 == 0 then none else some (z.2,z.1)) ∧
  ∀ z ∈ a.entries.toList.zipIdx, z.1 < 4 ∧ z.2 < b.entries.size ∧ b.entries[z.2]! < 4

theorem dot (a b : Column) (ok : valid a b) :
    pairing a b < 4 ∧ r.val (pairing a b) = r.full a b := by
  have go (l : List (ℕ × ℕ)) (h : ∀ z ∈ l,
      z.1 < 4 ∧ z.2 < b.entries.size ∧ b.entries[z.2]! < 4) (v : ℕ) (hv : v < 4) :
      let u := (l.filterMap (fun z => if z.1 == 0 then none else some (z.2,z.1))).foldl
        (fun x t => x ^^^ prod4 t.2 b.entries[t.1]!) v
      u < 4 ∧ r.val u =
        r.val v + (l.map fun z => r.val z.1 * r.val b.entries[z.2]!).sum := by
    induction l generalizing v with
    | nil => simp [hv]
    | cons z zs ih =>
      have hz := h z (List.mem_cons_self ..)
      have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      by_cases e : z.1 = 0
      · simpa [e,val] using tail v hv
      · have hm := r.mul hz.1 hz.2.2
        have ha := r.add hv hm.1
        simpa [e,ha.2,hm.2,add_assoc] using tail _ ha.1
  unfold pairing full
  rw [ok.1]
  simpa [val] using go _ ok.2 0 (by decide)

/-- Geometric input stated with an ordinary field sum. After evaluation
at the three roots, the polynomial and the full sum have the same value.
At zero the polynomial gives the universal-construction pairing. -/
structure Law (A : Boundary) where
  represents : A.Free → Column → Prop
  entries : ∀ {x y a b}, represents x a → represents y b → valid a b
  closed : ∀ {x y a b}, represents x a → represents y b →
    ∃ q : ℕ →₀ F, Homogeneous q (a.degree + b.degree) ∧
      r.full a b = (if unitValue q = 0 then 0 else 1) ∧
      A.testing y (A.classOf x) = q 0

variable {A : Boundary} {r : Roots K}

def Law.character (h : r.Law A) : Character A where
  represents := h.represents
  polynomial := by
    intro x y a b hx hy
    obtain ⟨q,d,eq,z⟩ := h.closed hx hy
    obtain ⟨bound,same⟩ := r.dot a b (h.entries hx hy)
    exact ⟨q,d,r.recover_bit _ bound _ (same.trans eq),z⟩

end Roots
end
end JFlat.Disk
