-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.ParityPaths
namespace FiveCDC.Graph
variable {n m : Nat} {L : Stars (Fin n) (Fin m)} {x y c : Bits (Fin m)}
def evenCircuits (L : Stars (Fin n) (Fin m)) (x : Bits (Fin m)) :=
  ∀ c, Circuit (code L) c → Sub c x → number c % 2 = 0

theorem perim (a : Cubic L) (h : (code L).even c) :
    ∑ v, (touches (L v) c).toNat = number c := by
  have t (v) : degree (L v) c = (touches (L v) c).toNat + (touches (L v) c).toNat :=
    (show ∀ x y z : Bool, (x ^^ y ^^ z) = false →
      x.toNat+y.toNat+z.toNat = (x || y || z).toNat + (x || y || z).toNat by decide) _ _ _ (h v)
  have q := degree_sum a c
  simp only [t,Finset.sum_add_distrib] at q
  omega

theorem local_deg (h : (code L).even c) (ev : (code L).even x) (s : Sub c x)
    (r : Sub y x) (v : Fin n) :
    degree (L v) (fun i => c i && y i) =
      if touches (L v) c then degree (L v) y else 0 := by
  split
  · next t =>
    have q (i) : (c (L v i) && y (L v i)) = y (L v i) := by
      rw [same_ports (star _ _) h ev s t]
      exact (show ∀ a b : Bool, (b = true → a = true) → (a && b) = b by decide) _ _ (r _)
    simp only [degree,q]
  · next t =>
    have q (i) : c (L v i) = false := Bool.eq_false_iff.mpr fun f => t (port_hit.mpr ⟨i,f⟩)
    simp [degree,q]

theorem alternating_even (a : Cubic L) (ev : (code L).even x) (r : Sub y x)
    (h : Matching L y) : evenCircuits L x := by
  intro c t s
  have z := degree_sum a (fun i => c i && y i)
  have d (v) : degree (L v) (fun i => c i && y i) = (touches (L v) c).toNat := by
    rw [local_deg t.1 ev s r,h]; cases touches (L v) c <;> rfl
  simp only [d,perim a t.1] at z
  omega

-- Minimise the number of vertices at which the putative alternating
-- selection has even degree. Two such defects on one circuit cancel.
theorem alternate (a : Cubic L) (h : Spanning L x) (p : evenCircuits L x) :
    ∃ y, Sub y x ∧ Matching L y := by
  classical
  let F (y : Bits (Fin m)) := Finset.univ.filter (fun v => border L y v = false)
  let S := Finset.univ.filter (fun y => Sub y x)
  have ne : S.Nonempty := ⟨zeroB,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ h => by contradiction⟩⟩
  obtain ⟨y,k,minimal⟩ := Finset.exists_min_image S (fun y => (F y).card) ne
  have yx : Sub y x := (Finset.mem_filter.mp k).2
  have defect (u) : border L y u = true := by
    by_contra! t
    have g : border L y u = false := Bool.eq_false_iff.mpr t
    obtain ⟨i,d⟩ := (port_hit (L := L) (x := x) (v := u)).mp (h.2 u)
    obtain ⟨c,q,s,z⟩ := through_edge h.1 d
    have tu : touches (L u) c = true := port_hit.mpr ⟨i,z⟩
    have more (v) (b : touches (L v) c = true) (w : v ≠ u) : border L y v = true := by
      by_contra! e
      have e' := Bool.eq_false_iff.mpr e
      obtain ⟨r,l,o⟩ := on_circuit a q tu b
      have rx := l.trans s
      have sub : Sub (addB y r) x := fun i =>
        (show ∀ a b c : Bool, (a = true → c = true) → (b = true → c = true) →
          (a ^^ b) = true → c = true by decide) _ _ _ (yx i) (rx i)
      have bd (j) : border L (addB y r) j =
          (border L y j ^^ (decide (j = u) ^^ decide (j = v))) := by
        rw [← o]; simp only [border,addB,Bool.xor_assoc,Bool.xor_left_comm]
      have lt : F (addB y r) ⊂ F y := by
        constructor
        · intro j l
          simp only [F,Finset.mem_filter,bd] at l ⊢
          by_cases ju : j = u
          · exact ⟨l.1,ju ▸ g⟩
          by_cases jv : j = v
          · exact ⟨l.1,jv ▸ e'⟩
          simpa [ju,jv] using l
        intro v
        have z := v (show u ∈ F y by simp [F,g])
        simp [F,bd,g,w.symm] at z
      exact (Finset.card_lt_card lt).not_ge
        (minimal _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub⟩))
    have du : degree (L u) y = 0 ∨ degree (L u) y = 2 := by
      exact (show ∀ a b c : Bool, (a ^^ b ^^ c) = false →
        a.toNat+b.toNat+c.toNat = 0 ∨ a.toNat+b.toNat+c.toNat = 2 by decide) _ _ _ g
    have each (v) : degree (L v) (fun i => c i && y i) + (if v = u then 1 else 0) =
        (touches (L v) c).toNat + (if v = u then degree (L u) y else 0) := by
      rw [local_deg q.1 h.1 s yx]
      by_cases w : v = u
      · subst v; simp [tu,Nat.add_comm]
      rw [ite_eq_right w,ite_eq_right w]
      cases e : touches (L v) c with
      | false => rfl
      | true =>
        have l : degree (L v) y = 1 :=
          (show ∀ a b c d e f : Bool, (a ^^ b ^^ c) = false → (d ^^ e ^^ f) = true →
            (d = true → a = true) → (e = true → b = true) → (f = true → c = true) →
            d.toNat+e.toNat+f.toNat = 1 by decide) _ _ _ _ _ _ (h.1 v) (more v e w) (yx _) (yx _) (yx _)
        simp [l]
    have r := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => each v)
    simp only [Finset.sum_add_distrib,degree_sum a,perim a q.1,Fintype.sum_ite_eq'] at r
    have z' := p c q s
    omega
  refine ⟨y,yx,fun v => ?_⟩
  exact (show ∀ a b c d e f : Bool, (a ^^ b ^^ c) = false → (d ^^ e ^^ f) = true →
    (d = true → a = true) → (e = true → b = true) → (f = true → c = true) →
    d.toNat+e.toNat+f.toNat = 1 by decide) _ _ _ _ _ _ (h.1 v) (defect v) (yx _) (yx _) (yx _)
end FiveCDC.Graph
