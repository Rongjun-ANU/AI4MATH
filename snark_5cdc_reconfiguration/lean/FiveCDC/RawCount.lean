-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Raw

namespace FiveCDC.P
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

-- Each variable says whether one particular pentagon occurs. The 15
-- equations are obtained by taking the four pentagons at each edge.

private theorem force : ∀ a b c d e f g h i j k l : Bool,
    b.toNat + e.toNat + j.toNat + k.toNat = 2 →
    c.toNat + e.toNat + g.toNat + j.toNat = 2 →
    b.toNat + c.toNat + g.toNat + k.toNat = 2 →
    c.toNat + f.toNat + h.toNat + i.toNat = 2 →
    a.toNat + f.toNat + i.toNat + k.toNat = 2 →
    a.toNat + c.toNat + h.toNat + k.toNat = 2 →
    a.toNat + d.toNat + g.toNat + l.toNat = 2 →
    a.toNat + e.toNat + i.toNat + l.toNat = 2 →
    d.toNat + e.toNat + g.toNat + i.toNat = 2 →
    b.toNat + d.toNat + h.toNat + l.toNat = 2 →
    d.toNat + f.toNat + h.toNat + j.toNat = 2 →
    b.toNat + f.toNat + j.toNat + l.toNat = 2 →
    a.toNat + b.toNat + g.toNat + h.toNat = 2 →
    c.toNat + d.toNat + i.toNat + j.toNat = 2 →
    e.toNat + f.toNat + k.toNat + l.toNat = 2 →
    (a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false ∧ f = false ∧ g = true ∧ h = true ∧ i = true ∧ j = true ∧ k = true ∧ l = true) ∨
    (a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true ∧ g = false ∧ h = false ∧ i = false ∧ j = false ∧ k = false ∧ l = false) := by
      intro a b c d e f g h i j k l
      intros
      have step : ∀ x y : Bool, x.toNat = y.toNat → x = y := by decide
      cases a
      · left
        simp only [Bool.toNat_false] at *
        repeat' apply And.intro
        all_goals first | exact True.intro | (apply step; simp only [Bool.toNat_true,Bool.toNat_false]; omega)
      · right
        simp only [Bool.toNat_true] at *
        repeat' apply And.intro
        all_goals first | exact True.intro | (apply step; simp only [Bool.toNat_true,Bool.toNat_false]; omega)

def flag (S : Finset M) (m : M) : Bool := decide (m ∈ S)

theorem large {S : Finset M} (h : Raw S)
    (all : ∀ m ∈ S, pentagon true m ∨ pentagon false m) : ∃ b, S = family b := by
  have same (m : M) : (flag S m).toNat = indicator S m := by
    by_cases z : m ∈ S <;> simp [flag,indicator,z]
  have q (e : E) : quad (fun m => (flag S m).toNat) e = 2 := by
    simp only [quad,same]
    exact quad_eq h all e
  obtain s | s := force
    (flag S (pent false 0))
    (flag S (pent false 1))
    (flag S (pent false 2))
    (flag S (pent false 3))
    (flag S (pent false 4))
    (flag S (pent false 5))
    (flag S (pent true 0))
    (flag S (pent true 1))
    (flag S (pent true 2))
    (flag S (pent true 3))
    (flag S (pent true 4))
    (flag S (pent true 5))
    (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 9) (q 10) (q 11) (q 12) (q 13) (q 14)
  · refine ⟨true,?_⟩
    have incl (i : Fin 6) : flag S (pent true i) = true := by
      rcases s with ⟨a,b,c,d,e,f,g,h',i',j,k,l⟩
      fin_cases i <;> assumption
    have excl (i : Fin 6) : flag S (pent false i) = false := by
      rcases s with ⟨a,b,c,d,e,f,g,h',i',j,k,l⟩
      fin_cases i <;> assumption
    ext m
    simp only [family,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · intro hm
      rcases all m hm with r|r
      · exact r
      · obtain ⟨i,rfl⟩ := r
        have t := excl i; simp [flag,hm] at t
    rintro ⟨i,rfl⟩
    simpa [flag] using incl i
  · refine ⟨false,?_⟩
    have incl (i : Fin 6) : flag S (pent false i) = true := by
      rcases s with ⟨a,b,c,d,e,f,g,h',i',j,k,l⟩
      fin_cases i <;> assumption
    have excl (i : Fin 6) : flag S (pent true i) = false := by
      rcases s with ⟨a,b,c,d,e,f,g,h',i',j,k,l⟩
      fin_cases i <;> assumption
    ext m
    simp only [family,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · intro hm
      rcases all m hm with r|r
      · obtain ⟨i,rfl⟩ := r
        have t := excl i; simp [flag,hm] at t
      · exact r
    rintro ⟨i,rfl⟩
    simpa [flag] using incl i

theorem faces_card (x : Index) : (faces x).card = 5 := by
  have inj : Function.Injective (val x) := fun i j eq =>
    free covered noFour (good x) (show rep x i = rep x j by unfold rep; rw [eq])
  rw [faces,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

theorem pent_inj (b : Bool) : Function.Injective (pent b) :=
  fun i j => (show ∀ b i j, pent b i = pent b j → i = j by decide +kernel) b i j

theorem family_card (b : Bool) : (family b).card = 6 := by
  rw [family,Finset.card_image_of_injective _ (pent_inj b),Finset.card_univ,Fintype.card_fin]

theorem faces_raw (x : Index) : Raw (faces x) := by
  constructor
  · intro m hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    exact cycles x i
  intro e
  have inj : Function.Injective (val x) := fun i j eq =>
    free covered noFour (good x) (show rep x i = rep x j by unfold rep; rw [eq])
  rw [faces,Finset.sum_image inj.injOn]
  exact (good x).2 e

theorem family_raw (b : Bool) : Raw (family b) := by
  constructor
  · intro m hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    exact circuit_of_atom ((systems b).1 i).1
  intro e
  rw [family,Finset.sum_image (pent_inj b).injOn]
  exact (show ∀ b e, ∑ i, (bits (pent b i) e).toNat = 2 by decide +kernel) b e

def rawIndex : Index ⊕ Bool → {S : Finset M // Raw S}
  | .inl x => ⟨_,faces_raw x⟩
  | .inr b => ⟨_,family_raw b⟩

theorem raw_bijective : Function.Bijective rawIndex := by
  constructor
  · have ne (x : Index) (b : Bool) : faces x ≠ family b := by
      intro eq; have q := faces_card x; rw [eq,family_card] at q; contradiction
    rintro (x|b) (y|d) e
    · have q : faces x = faces y := congrArg Subtype.val e
      have h : HasRows (val x) (val y) := by
        intro i
        have m : val x i ∈ faces y := q ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        obtain ⟨j,_,eq⟩ := Finset.mem_image.mp m
        exact ⟨j,eq.symm⟩
      exact congrArg Sum.inl (unique_test _ _ _ _ h)
    · exact (ne x d (congrArg Subtype.val e)).elim
    · exact (ne y b (congrArg Subtype.val e.symm)).elim
    · have q : family b = family d := congrArg Subtype.val e
      by_cases h : b = d
      · rw [h]
      have a : d = !b := by cases b <;> cases d <;> simp_all
      have m : pent b 0 ∈ family d := q ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨i,_,eq⟩ := Finset.mem_image.mp m
      rw [a] at eq
      exact (((systems b).1 0).2.2 ⟨i,eq⟩).elim
  · rintro ⟨S,h⟩
    rcases short_or_pent h with z|z
    · obtain ⟨x,rfl⟩ := small h z
      exact ⟨.inl x,rfl⟩
    obtain ⟨b,rfl⟩ := large h z
    exact ⟨.inr b,rfl⟩

theorem raw_count : ∃ f : Fin 52 ≃ {S : Finset M // Raw S}, Function.Bijective f := by
  have eq : Fintype.card (Index ⊕ Bool) = 52 := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  let f := (Fintype.equivFinOfCardEq eq).symm.trans (Equiv.ofBijective rawIndex raw_bijective)
  exact ⟨f,f.bijective⟩

end FiveCDC.P
