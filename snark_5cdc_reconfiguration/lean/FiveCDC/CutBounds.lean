-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Parallel
import FiveCDC.Cuts
namespace FiveCDC.Graph
open Parallel
variable {n m : Nat} {L : Stars (Fin n) (Fin m)} {ends : Fin m → Fin n × Fin n}
def number {n : Nat} (b : Bits (Fin n)) := addAll (fun i => (b i).toNat)
theorem number_card {n : Nat} (b : Bits (Fin n)) :
    number b = (Finset.univ.filter fun i => b i = true).card := by
  rw [number,sum_eq,Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by cases b i <;> rfl

def crossing (ends : Fin m → Fin n × Fin n) (b : Bits (Fin n)) :=
  fun e => b (ends e).1 ^^ b (ends e).2

theorem cross_iff (c : Inc L ends) (b : Bits (Fin n)) (e : Fin m) :
    Cross L b e ↔ crossing ends b e = true := by
  have q : crossing ends b e = true ↔ b (ends e).1 ≠ b (ends e).2 := by
    unfold crossing; cases b (ends e).1 <;> cases b (ends e).2 <;> decide
  rw [q]
  constructor
  · rintro ⟨u,v,h,k,a⟩
    rcases (c.incidence e u).mp h with rfl|rfl <;> rcases (c.incidence e v).mp k with rfl|rfl <;>
      first | exact a | exact a.symm | exact (a rfl).elim
  · exact fun h => ⟨_,_,(c.incidence e _).mpr (.inl rfl),(c.incidence e _).mpr (.inr rfl),h⟩

def cutTest (ends : Fin m → Fin n × Fin n) (a k : Nat) : Bool :=
  let w := 2^n
  let big := atleast w a (col n) &&& atleast w a (fun i => col n i ^^^ ones w)
  let cross := atleast w k (fun e => col n (ends e).1 ^^^ col n (ends e).2)
  (cross &&& big) == big

theorem lower {a k} (h : cutTest ends a k = true) (b : Bits (Fin n))
    (x : a ≤ number b) (y : a ≤ number (fun i => !(b i))) : k ≤ number (crossing ends b) := by
  obtain ⟨r,hr,g⟩ := all_rows n b
  let p := atleast (2^n) a (col n)
  let q := atleast (2^n) a (fun i => col n i ^^^ ones (2^n))
  let d := atleast (2^n) k (fun e => col n (ends e).1 ^^^ col n (ends e).2)
  have z : d &&& (p &&& q) = p &&& q := eq_of_beq h
  have hp : p.testBit r = true := (atleast_spec hr _ _).mpr (by simpa only [number,g] using x)
  have hq : q.testBit r = true := (atleast_spec hr _ _).mpr (by
    simpa only [number,Nat.testBit_xor,g,bit_ones,decide_eq_true hr,Bool.xor_true] using y)
  have e := congrArg (fun w : Nat => w.testBit r) z
  simp only [Nat.testBit_and,hp,hq,Bool.and_true] at e
  have t := (atleast_spec hr _ (fun j => col n (ends j).1 ^^^ col n (ends j).2)).mp e
  simpa only [number,crossing,Nat.testBit_xor,g] using t

theorem strong_of_test (c : Inc L ends) (h : cutTest ends 1 3 = true) : Strong L := by
  intro b e f cut u v
  by_contra t
  have a : 1 ≤ number b := by
    rw [number_card,Finset.one_le_card]
    cases x : b u <;> cases y : b v
    · grind
    · exact ⟨v,by simp [y]⟩
    · exact ⟨u,by simp [x]⟩
    · grind
  have d : 1 ≤ number (fun i => !(b i)) := by
    rw [number_card,Finset.one_le_card]
    cases x : b u <;> cases y : b v
    · grind
    · exact ⟨u,by simp [x]⟩
    · exact ⟨v,by simp [y]⟩
    · grind
  have k := lower h b a d
  rw [number_card] at k
  have z : (Finset.univ.filter fun i => crossing ends b i = true) ⊆ ({e,f} : Finset _) := by
    intro i hi; simpa using cut i ((cross_iff c b i).mpr (Finset.mem_filter.mp hi).2)
  exact (by decide : ¬3 ≤ 2) (k.trans ((Finset.card_le_card z).trans Finset.card_le_two))

theorem cycle_vertices (c : Cubic L) {b : Bits (Fin n)} {t : Bool}
    (h : containsCycle L b t) : 3 ≤ number (fun i => b i == t) := by
  obtain ⟨x,k,q⟩ := h
  obtain ⟨e,y⟩ := witness k.2.1
  obtain ⟨u,v,uv,p⟩ := c.ends e
  have a := (p u).mpr (.inl rfl)
  have d := (p v).mpr (.inr rfl)
  obtain ⟨i,hi⟩ := a
  have otherEdge : ∃ j, i ≠ j ∧ x (L u j) = true := by
    have z := k.1 u
    rw [← hi] at y
    have k := (show ∀ a b c : Bool, (a ^^ b ^^ c) = false → ∀ i : Port,
      let f := fun i : Port => if i = 0 then a else if i = 1 then b else c
      f i = true → ∃ j, i ≠ j ∧ f j = true by decide)
        (x (L u 0)) (x (L u 1)) (x (L u 2)) z i
    fin_cases i <;> (rcases (k (by simpa using y)) with ⟨j,n,t⟩; exact ⟨j,n,by fin_cases j <;> exact t⟩)

  obtain ⟨j,ij,g⟩ := otherEdge
  have hj : hit L u (L u j) := ⟨j,rfl⟩
  obtain ⟨w,wu,hw⟩ := other c hj
  have wv : w ≠ v := by
    rintro rfl
    exact ij (c.slots _ (hi.trans (c.unique _ _ _ _ uv ⟨i,hi⟩ d hj hw)))
  rw [number_card]
  have sub : ({u,v,w} : Finset _) ⊆ Finset.univ.filter fun i => (b i == t) = true := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · simp [q _ y _ ⟨i,hi⟩]
    · simp [q _ y _ d]
    · simp [q _ g _ hw]
  have m := Finset.card_le_card sub
  simpa [uv,wu.symm,wv.symm] using m

def Cyclic (L : Stars (Fin n) (Fin m)) (ends : Fin m → Fin n × Fin n) (k : Nat) :=
  (∀ b, containsCycle L b false → containsCycle L b true → k ≤ number (crossing ends b)) ∧
    ∃ b, containsCycle L b false ∧ containsCycle L b true ∧ number (crossing ends b) = k

theorem cyclic_lower (c : Inc L ends) {k} (h : cutTest ends 3 k = true) (b)
    (l : containsCycle L b false) (r : containsCycle L b true) : k ≤ number (crossing ends b) :=
  lower h b (by simpa using cycle_vertices c.cubic r) (by simpa using cycle_vertices c.cubic l)
end FiveCDC.Graph
