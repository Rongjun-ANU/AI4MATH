import HomologicalSnark.Matching

/-! Counting a tight cut in a uniform fractional perfect-matching cover.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark
open Presentation

def hits (es : List (Fin m)) (x : BitVec m) := (es.map (fun e => (x.getLsbD e.val).toNat)).sum
def multiplicity (xs : List (BitVec m)) (e : Fin m) := (xs.map (fun x => (x.getLsbD e.val).toNat)).sum

private theorem sum_pointwise (f g : α → Nat) (xs : List α) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_constant {xs : List α} (f : α → Nat) (c : Nat) (h : ∀ x ∈ xs, f x = c) :
    (xs.map f).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),Nat.succ_mul,Nat.add_comm]

private theorem double_count (es : List (Fin m)) (ms : List (BitVec m)) :
    (ms.map (hits es)).sum = (es.map (multiplicity ms)).sum := by
  induction es with
  | nil =>
    change (ms.map (fun _ => 0)).sum = 0
    simpa only [Nat.mul_zero] using sum_constant (xs := ms) (fun _ => 0) 0 (fun _ _ => rfl)
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,← ih]
    exact sum_pointwise (fun x : BitVec m => (x.getLsbD e.val).toNat) (hits es) ms

/-- An integer scaling of the fractional matching cover with common edge coordinate 1/3. -/
structure ThirdCover (G : Presentation m) where
  matchings : List (BitVec m)
  perfect : ∀ x ∈ matchings, G.PerfectMatching x
  weight : Nat
  positive : weight > 0
  size_eq : matchings.length = 3*weight
  common : ∀ e, multiplicity matchings e = weight

/-- Lemma 2.4 after the matching polytope provides the fractional cover. -/
theorem tight_cut_size_three {G : Presentation m} (cover : ThirdCover G) (es : List (Fin m))
    (tight : ∀ x, G.PerfectMatching x → hits es x = 1) : es.length = 3 := by
  have count := double_count es cover.matchings
  rw [sum_constant _ 1 (fun x hx => tight x (cover.perfect x hx)),Nat.mul_one,cover.size_eq,
    sum_constant _ cover.weight (fun e _ => cover.common e)] at count
  exact Nat.eq_of_mul_eq_mul_right cover.positive count.symm

end HomologicalSnark
