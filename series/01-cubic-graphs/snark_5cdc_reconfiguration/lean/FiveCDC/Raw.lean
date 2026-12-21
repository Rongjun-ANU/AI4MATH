-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Faces
namespace FiveCDC.P
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
-- A circuit family on the fixed graph, with no colours assigned.
def Raw (S : Finset M) := (∀ m ∈ S, Circuit petersen (bits m)) ∧
  ∀ e : E, ∑ m ∈ S, (bits m e).toNat = 2
def family (b : Bool) := Finset.univ.image (pent b)
def faces (x : Index) := Finset.univ.image (val x)

def len (m : M) : ℕ := ∑ e : E, (bits m e).toNat
theorem minimum {m : M} (c : Circuit petersen (bits m)) :
    5 ≤ len m ∧ (len m = 5 → pentagon true m ∨ pentagon false m) := by
  obtain ⟨r,hr⟩ := encode _ c.1
  have k : ∀ a b : Bool, ∀ r : Fin 16,
      row a b r = 0 ∨ (5 ≤ len (row a b r) ∧ len (row a b r) = span (row a b r)) := by
    decide +kernel
  have nz : m ≠ 0 := fun h => c.2.1 ((congrArg bits h).trans bits_zero)
  have eq := bits_inj hr
  obtain ⟨h,s⟩ := (k _ _ r).resolve_left (fun z => nz (eq.trans z))
  rw [eq]
  exact ⟨h,fun hm => all_pentagons _ _ _ (s.symm.trans hm)⟩

theorem short_or_pent {S : Finset M} (h : Raw S) :
    S.card ≤ 5 ∨ ∀ m ∈ S, pentagon true m ∨ pentagon false m := by
  have eq : ∑ m ∈ S, len m = 30 := by
    unfold len
    rw [Finset.sum_comm]
    simp only [h.2]
    decide +kernel
  have le (T : Finset M) (k : T ⊆ S) : 5 * T.card ≤ ∑ m ∈ T, len m := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
      have l := (minimum (h.1 a (k (Finset.mem_insert_self _ _)))).1
      have r := ih (fun i hi => k (Finset.mem_insert_of_mem hi))
      omega
  by_cases s : S.card ≤ 5
  · exact .inl s
  refine .inr fun m hm => ?_
  obtain ⟨a,b⟩ := minimum (h.1 m hm)
  have q := le (S.erase m) (Finset.erase_subset _ _)
  have card := Finset.card_erase_of_mem hm
  have k := Finset.sum_erase_add S len hm
  exact b (by omega)

theorem small {S : Finset M} (h : Raw S) (le : S.card ≤ 5) : ∃ x, S = faces x := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥S) ≤ Fintype.card Col by simpa using le)
  let A : Lab E := fun i => if q : ∃ a, f a = i then bits q.choose.val else zeroB
  have ae (m : ↥S) : A (f m) = bits m.val := by
    have q : ∃ a, f a = f m := ⟨_,rfl⟩
    unfold A; rw [dite_eq_left q, f.injective q.choose_spec]
  have v : Valid petersen A := by
    constructor
    · intro i
      by_cases hi : ∃ a, f a = i
      · obtain ⟨a,rfl⟩ := hi
        rw [ae]; exact (h.1 _ a.property).1
      simp only [A,dite_eq_right hi]; exact petersen.nil
    · intro e
      have q := Fintype.sum_of_injective f f.injective
        (fun m => (bits m.val e).toNat) (fun i => (A i e).toNat)
        (fun i hi => by unfold A; rw [dite_eq_right (show ¬ ∃ a, f a = i from hi)]; rfl) (fun m => by rw [ae])
      unfold Two
      rw [← q]
      exact (Finset.sum_attach S (fun m => (bits m e).toNat)).trans (h.2 e)
  obtain ⟨x,σ,hx⟩ := exhaustive A v
  refine ⟨x,?_⟩
  ext m
  simp only [faces,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro hm
    exact ⟨σ (f ⟨m,hm⟩),bits_inj ((hx _).symm.trans (ae ⟨m,hm⟩))⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨k,rfl⟩ := σ.surjective i
    have t : ∃ a, f a = k := by
      by_contra hn
      exact noFour _ v k (by unfold A; rw [dite_eq_right hn])
    obtain ⟨a,rfl⟩ := t
    have q : val x (σ (f a)) = a.val := bits_inj ((hx _).symm.trans (ae a))
    exact q.symm ▸ a.property

-- The four pentagons through each edge, in the order of the two six-face systems.
def fourAt (e : E) : M × M × M × M :=
  match e.val with
  | 0 => (pent false 1,pent false 4,pent true 3,pent true 4)
  | 1 => (pent false 2,pent false 4,pent true 0,pent true 3)
  | 2 => (pent false 1,pent false 2,pent true 0,pent true 4)
  | 3 => (pent false 2,pent false 5,pent true 1,pent true 2)
  | 4 => (pent false 0,pent false 5,pent true 2,pent true 4)
  | 5 => (pent false 0,pent false 2,pent true 1,pent true 4)
  | 6 => (pent false 0,pent false 3,pent true 0,pent true 5)
  | 7 => (pent false 0,pent false 4,pent true 2,pent true 5)
  | 8 => (pent false 3,pent false 4,pent true 0,pent true 2)
  | 9 => (pent false 1,pent false 3,pent true 1,pent true 5)
  | 10 => (pent false 3,pent false 5,pent true 1,pent true 3)
  | 11 => (pent false 1,pent false 5,pent true 3,pent true 5)
  | 12 => (pent false 0,pent false 1,pent true 0,pent true 1)
  | 13 => (pent false 2,pent false 3,pent true 2,pent true 3)
  | _ => (pent false 4,pent false 5,pent true 4,pent true 5)
def pulse (m n : M) : ℕ := if m = n then 1 else 0
def quad (g : M → ℕ) (e : E) :=
  let r := fourAt e
  g r.1 + g r.2.1 + g r.2.2.1 + g r.2.2.2

theorem decompose : ∀ b i e, (bits (pent b i) e).toNat =
    quad (pulse (pent b i)) e := by decide +kernel

def indicator (S : Finset M) (m : M) : ℕ := if m ∈ S then 1 else 0

theorem quad_eq {S : Finset M} (h : Raw S)
    (all : ∀ m ∈ S, pentagon true m ∨ pentagon false m) (e : E) :
    quad (indicator S) e = 2 := by
  have single (n : M) : ∑ m ∈ S, pulse m n = indicator S n :=
    Finset.sum_ite_eq' S n (fun _ => 1)
  rw [← h.2 e]
  have q : ∀ m ∈ S, (bits m e).toNat = quad (pulse m) e := by
    intro m hm
    rcases all m hm with ⟨i,rfl⟩|⟨i,rfl⟩ <;> exact decompose _ _ _
  rw [Finset.sum_congr rfl q]
  simp only [quad,Finset.sum_add_distrib,single]
end FiveCDC.P
