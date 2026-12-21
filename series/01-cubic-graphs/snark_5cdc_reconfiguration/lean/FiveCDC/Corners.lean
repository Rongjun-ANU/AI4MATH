-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Cubic
import FiveCDC.Flower

namespace FiveCDC.Graph
variable {V E I : Type} [Fintype I] {L : Stars V E} {F : I → Bits E}

def multiplicity (F : I → Bits E) (e : E) := ∑ i, (F i e).toNat
def cornerCount (F : I → Bits E) (e f : E) := ∑ i, (F i e && F i f).toNat
def corners (L : Stars V E) (F : I → Bits E) := ∀ v,
  cornerCount F (L v 0) (L v 1) = 1 ∧ cornerCount F (L v 0) (L v 2) = 1 ∧
    cornerCount F (L v 1) (L v 2) = 1

theorem at_vertex (h : ∀ i, (code L).even (F i)) (v : V) :
    (multiplicity F (L v 0) = 2 ∧ multiplicity F (L v 1) = 2 ∧ multiplicity F (L v 2) = 2) ↔
    (cornerCount F (L v 0) (L v 1) = 1 ∧ cornerCount F (L v 0) (L v 2) = 1 ∧
      cornerCount F (L v 1) (L v 2) = 1) := by
  have q (i : I) := (show ∀ a b c : Bool, (a ^^ b ^^ c) = false →
      a.toNat = (a && b).toNat + (a && c).toNat ∧
      b.toNat = (a && b).toNat + (b && c).toNat ∧
      c.toNat = (a && c).toNat + (b && c).toNat by decide)
      (F i (L v 0)) (F i (L v 1)) (F i (L v 2)) (h i v)
  have x := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (q i).1)
  have y := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (q i).2.1)
  have z := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (q i).2.2)
  simp only [Finset.sum_add_distrib] at x y z
  unfold multiplicity cornerCount
  omega

theorem exact_cover (c : Cubic L) (h : ∀ i, (code L).even (F i)) :
    corners L F ↔ ∀ e, multiplicity F e = 2 := by
  constructor
  · intro a e
    obtain ⟨u,_,_,p⟩ := c.ends e
    obtain ⟨j,hj⟩ := (p u).mpr (.inl rfl)
    have q := (at_vertex h u).mpr (a u)
    rw [← hj]
    fin_cases j
    · exact q.1
    · exact q.2.1
    · exact q.2.2
  · exact fun a v => (at_vertex h v).mp ⟨a _,a _,a _⟩

theorem no_repeats (c : Cubic L) (h : ∀ i, Circuit (code L) (F i))
    (d : ∀ e, multiplicity F e = 2) : Function.Injective F := by
  classical
  intro i j eq
  obtain ⟨e,he⟩ := witness (h i).2.1
  obtain ⟨v,_,_,m⟩ := c.ends e
  obtain ⟨a,rfl⟩ := (m v).mpr (.inl rfl)
  have t := (exact_cover c (fun r => (h r).1)).mpr d v
  have unique (x y : E) (k : cornerCount F x y = 1)
      (u : F i x = true) (w : F i y = true) : i = j := by
    have one : (Finset.univ.filter (fun r => (F r x && F r y) = true)).card = 1 := by
      rw [← k,Finset.card_filter]
      unfold cornerCount
      apply Finset.sum_congr rfl
      intro r _
      cases F r x <;> cases F r y <;> rfl
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp one
    have p (r) (er : F r = F i) : r = b := by
      have z : r ∈ Finset.univ.filter (fun r => (F r x && F r y) = true) := by simp [er,u,w]
      rwa [hb,Finset.mem_singleton] at z
    exact (p i rfl).trans (p j eq.symm).symm
  have ev := (h i).1 v
  have q : F i (L v 0) = true ∧ F i (L v 1) = true ∨
           F i (L v 0) = true ∧ F i (L v 2) = true ∨
           F i (L v 1) = true ∧ F i (L v 2) = true := by
    fin_cases a <;> simp only at he <;> grind
  rcases q with ⟨u,w⟩|⟨u,w⟩|⟨u,w⟩
  · exact unique _ _ t.1 u w
  · exact unique _ _ t.2.1 u w
  · exact unique _ _ t.2.2 u w

theorem total_length [Fintype E] (d : ∀ e, multiplicity F e = 2) :
    (∑ i, ∑ e, (F i e).toNat) = 2 * Fintype.card E := by
  rw [Finset.sum_comm]
  change (∑ e, multiplicity F e) = _
  simp [d,Nat.mul_comm]

end FiveCDC.Graph

namespace FiveCDC.J
open Graph
set_option maxHeartbeats 4000000
theorem cubic : Cubic star := by
  constructor
  · exact fun v _ _ => (show ∀ u i j, star u i = star u j → i = j by decide +kernel) v _ _
  · exact fun e => ⟨(ends e).1,(ends e).2,
      (show ∀ e, (ends e).1 ≠ (ends e).2 by decide +kernel) e,incidence e⟩
  · intro u v e f n a b k l
    have s := (incidence e u).mp a
    have t := (incidence e v).mp b
    have r := (incidence f u).mp k
    have p := (incidence f v).mp l
    apply (show ∀ e f, ends e = ends f ∨ ends e = (ends f).swap → e = f by decide +kernel)
    have q : (ends e).1 ≠ (ends e).2 := (show ∀ e, (ends e).1 ≠ (ends e).2 by decide +kernel) e
    rcases s with s|s <;> rcases t with t|t <;> rcases r with r|r <;> rcases p with p|p <;>
      simp only [Prod.ext_iff,Prod.fst_swap,Prod.snd_swap] <;> grind
end FiveCDC.J
