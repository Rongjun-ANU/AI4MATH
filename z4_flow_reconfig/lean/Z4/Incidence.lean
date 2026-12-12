-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Cylinder
import Z4.Layout
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Tube
open Cyclic
variable {n : Nat}

def ix (n j : Nat) : Fin (n+2) := ⟨j%(n+2),Nat.mod_lt _ (by omega)⟩
def line (f : Pos n → Z) (j : Nat) (s : Bool) (i : Lane) := f (ix n j,s,i)
def read (f : Pos n → Z) : Rows where
  x j := pack (line f j false)
  y j := pack (line f j true)
def write (n : Nat) (t : Rows) (a : Pos n) : Z :=
  toZ (get (if a.2.1 then t.y a.1.val else t.x a.1.val) a.2.2)

theorem ix_eq (j : Nat) (h : j < n+2) : (ix n j).val = j := Nat.mod_eq_of_lt h

theorem joinIff (n j : Nat) (a b : Lane → Z) :
    joinRow n j (pack a) (pack b) ↔ ∀ i p, p ≠ 0 →
      E (a i) p (b (forward (skew n j) i p)) p := by
  have main (g : Lane → Z) : Band (pack a) (pack g) ↔
      ∀ i p, p ≠ 0 → E (a i) p (g (if p = 1 then i else next i)) p := by
    rw [belt]
    constructor
    · intro h i p hp
      fin_cases p
      · exact False.elim (hp rfl)
      · exact (h i).1
      · exact (h i).2
    · intro h i
      exact ⟨h i 1 (by decide),h i 2 (by decide)⟩
  have rot : Roll (pack b) = pack (fun i => b (turn true i)) := rfl
  unfold joinRow forward
  by_cases h : offset n j
  · have e : skew n j = true := decide_eq_true h
    rw [ite_eq_left h,rot,e]; exact main _
  · have e : skew n j = false := decide_eq_false h
    rw [ite_eq_right h,e]; exact main b

theorem readLegal {f : Pos n → Z} (h : Valid (graph n) ZR f) :
    Legal n (read f) := by
  constructor
  · apply (pent _).mpr
    intro i
    have t := h (ix n 0,false,i) 1
    simp only [graph,pair,ix_eq 0 (by omega : 0 < n+2),show (1:P) ≠ 0 by decide,
      ite_false,Bool.false_eq_true,Nat.lt_irrefl,dite_false,rim,ite_true,other] at t
    exact t
  · apply (pent _).mpr
    intro i
    have t := h (ix n (n+1),true,i) 1
    simp only [graph,pair,ix_eq (n+1) (by omega : n+1 < n+2),show (1:P) ≠ 0 by decide,
      ite_false, Nat.not_succ_le_self,dite_false,rim,ite_true,other] at t
    exact t
  · intro j _
    apply (vertical _ _).mpr
    exact fun i => h (ix n j,false,i) 0
  · intro j hj
    apply (joinIff n j _ _).mpr
    intro i p hp
    have t := h (ix n j,true,i) p
    have e : (ix n j).val ≤ n := (ix_eq j (by omega : j < n+2)).le.trans hj
    have a : (⟨(ix n j).val+1,by omega⟩ : Fin (n+2)) = ix n (j+1) :=
      Fin.ext (by simp only [ix_eq j (by omega : j < n+2),ix_eq (j+1) (by omega : j+1 < n+2)])
    simp only [graph,pair,ite_eq_right hp,ite_true,dite_eq_left e,a] at t
    rw [ix_eq j (by omega : j < n+2)] at t
    exact t

theorem ofRead {f : Pos n → Z} (h : Legal n (read f)) :
    Valid (graph n) ZR f := by
  have V (j : Nat) (b : j ≤ n+1) := (vertical _ _).mp (h.v j b)
  have B (j : Nat) (b : j ≤ n) := (joinIff n j _ _).mp (h.step j b)
  have T := (pent _).mp h.top
  have D := (pent _).mp h.bot
  rintro ⟨⟨j,hj⟩,s,i⟩ p
  have pos : ix n j = ⟨j,hj⟩ := Fin.ext (ix_eq j hj)
  change E (f (⟨j,hj⟩,s,i)) p (f (pair n ((⟨j,hj⟩,s,i),p)).1) (pair n ((⟨j,hj⟩,s,i),p)).2
  by_cases hp : p = 0
  · subst p
    have k := V j (by omega) i
    unfold line at k
    rw [pos] at k
    cases s
    · exact k
    · exact symmetry _ _ _ _ k
  have cap (j : Nat) (hj : j < n+2) (s : Bool)
      (t : ∀ i, E (line f j s i) 1 (line f j s (next i)) 2) :
      E (f (⟨j,hj⟩,s,i)) p (f (⟨j,hj⟩,s,rim i p)) (other p) := by
    unfold line at t
    rw [show ix n j = ⟨j,hj⟩ from Fin.ext (ix_eq j hj)] at t
    fin_cases p
    · exact False.elim (hp rfl)
    · exact t i
    · have k := t (prev i)
      rw [show next (prev i) = i from (by decide : ∀ i, next (prev i) = i) i] at k
      exact symmetry _ _ _ _ k
  cases s
  · by_cases e : 0 < j
    · have k := B (j-1) (by omega) (reverse (skew n (j-1)) i p) p hp
      unfold line at k
      rw [Nat.sub_add_cancel e, pos, (laneFacts.2 _ _ _).2,
        show ix n (j-1) = ⟨j-1,by omega⟩ from Fin.ext (ix_eq _ (by omega))] at k
      simp only [pair,ite_eq_right hp,Bool.false_eq_true,ite_false,dite_eq_left e]
      exact symmetry _ _ _ _ k
    · have z : j = 0 := by omega
      subst j
      exact cap 0 hj false T |> fun k => by simpa [pair,hp] using k
  · by_cases e : j ≤ n
    · have k := B j e i p hp
      unfold line at k
      rw [pos,show ix n (j+1) = ⟨j+1,by omega⟩ from Fin.ext (ix_eq _ (by omega))] at k
      simp only [pair,ite_eq_right hp,ite_true,dite_eq_left e]
      exact k
    · have z : j = n+1 := by omega
      subst j
      simpa [pair,hp,Nat.not_succ_le_self] using cap (n+1) hj true D

theorem readWrite {t : Rows} (h : Legal n t) (j : Nat) (b : j ≤ n+1) :
    (read (write n t)).x j = t.x j ∧ (read (write n t)).y j = t.y j := by
  have x : OK (t.x j) := by
    cases j with
    | zero => exact h.top.1
    | succ j =>
      have a := h.step j (by omega)
      unfold joinRow at a
      split at a
      · exact rightOK a.2.1
      · exact a.2.1
  have y : OK (t.y j) := by
    by_cases e : j = n+1
    · subst j; exact h.bot.1
    have a := h.step j (by omega)
    unfold joinRow at a
    split at a <;> exact a.1
  unfold read line write
  simp only [ix_eq j (by omega : j < n+2),Bool.false_eq_true,ite_false,ite_true]
  exact ⟨packed _ x,packed _ y⟩

theorem writeValid {t : Rows} (h : Legal n t) : Valid (graph n) ZR (write n t) := by
  apply ofRead
  have k := readWrite h
  constructor
  · rw [(k 0 (by omega)).1]; exact h.top
  · rw [(k (n+1) (by omega)).2]; exact h.bot
  · intro j b; rw [(k j b).1,(k j b).2]; exact h.v j b
  · intro j b; rw [(k j (by omega)).2,(k (j+1) (by omega)).1]; exact h.step j b

end Tube
