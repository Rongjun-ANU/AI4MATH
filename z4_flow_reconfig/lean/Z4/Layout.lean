-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Rows
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Tube

-- There are n+1 belts and n+2 vertical cuts.
structure Rows where
  x : Nat → Row
  y : Nat → Row

def offset (n j : Nat) : Prop := j = 0 ∧ n % 4 = 1
instance (n j : Nat) : Decidable (offset n j) := by unfold offset; infer_instance

def joinRow (n j : Nat) (a b : Row) :=
  if offset n j then Band a (Roll b) else Band a b

def shape (n j : Nat) (a b : Row) :=
  if offset n j then Left a ∧ Right b else Plain a ∧ Plain b

structure Legal (n : Nat) (f : Rows) : Prop where
  top : Cap (f.x 0)
  bot : Cap (f.y (n+1))
  v : ∀ j, j ≤ n+1 → Vert (f.x j) (f.y j)
  step : ∀ j, j ≤ n → joinRow n j (f.y j) (f.x (j+1))

def Fixed (n : Nat) (f : Rows) :=
  Lid (f.x 0) ∧ Lid (f.y (n+1)) ∧ ∀ j, j ≤ n → shape n j (f.y j) (f.x (j+1))

def Close (n : Nat) (f g : Rows) :=
  ∀ j, j ≤ n+1 → Near (f.x j) (g.x j) ∧ Near (f.y j) (g.y j)

theorem mark {x : Row} (ok : OK x) (h : Lid x ∨ Plain x ∨ Right x) : M0 x := by
  unfold M0 OK Lid Plain Right Vt at *
  grind

theorem rightOK {x : Row} (ok : OK (Roll x)) : OK x := by
  unfold OK Roll at *
  grind

def v (s : Bool) : Point := ⟨s,false,false⟩
def l (s : Bool) : Point := ⟨s,true,false⟩
def r (s : Bool) : Point := ⟨s,false,true⟩
def capRow (a b : Bool) : Row := ⟨v (!a),l a,r b,l (!b),r a⟩
def lower (x : Row) : Row := ⟨v (!x.e.s), l (!x.b.s), l (!x.c.s), l (!x.d.s), l (!x.e.s)⟩
def advance (x : Row) : Row := ⟨v x.e.s,l x.e.s,l x.b.s,l x.c.s,l x.d.s⟩
def entrance : Row := ⟨v false,l false,r false,r true,r false⟩
def exitRow : Row := ⟨v true,r false,r true,r true,l true⟩

def start (t : Nat) := capRow true (decide (t = 1 ∨ t = 2))
def xs (t : Nat) : Nat → Row
  | 0 => start t
  | j+1 => if j = 0 ∧ t = 1 then exitRow else advance (xs t j)

def fill (n : Nat) : Rows where
  x := xs (n%4)
  y := fun j =>
    let z := xs (n%4) j
    if j = n+1 then capRow (!z.b.s) (!z.c.s)
    else if offset n j then entrance else lower z

theorem initial (t : Nat) : Cap (start t) ∧ Lid (start t) ∧ M0 (start t) := by
  unfold start
  cases decide (t = 1 ∨ t = 2) <;> simp [Cap,Lid,OK,M0,Vt,capRow,v,l,r]

theorem regular (x : Row) (m : M0 x) : Vert x (lower x) ∧
    Band (lower x) (advance x) ∧ Plain (lower x) ∧ Plain (advance x) ∧ M0 (advance x) := by
  simp [Vert,lower,advance,Band,OK,Plain,M0,Vt,v,l] at m ⊢
  grind

theorem exceptional : Vert (start 1) entrance ∧ Band entrance (Roll exitRow) ∧
    Left entrance ∧ Right exitRow ∧ M0 exitRow := by
  simp [Vert,Band,Roll,OK,Left,Right,M0,Vt,entrance,exitRow,start,capRow,v,l,r]

theorem template (n j : Nat) : M0 (xs (n%4) j) := by
  induction j with
  | zero => exact (initial _).2.2
  | succ j ih =>
    rw [xs]; split
    · exact exceptional.2.2.2.2
    · exact (regular _ ih).2.2.2.2

def fits (x : Row) := x.b.s = x.e.s ∧ x.c.s ≠ x.d.s
theorem period (t j : Nat) : fits (xs t (j+5)) ↔ fits (xs t (j+1)) := by
  simp [xs,advance,fits,l]

theorem terminal (n : Nat) : fits (xs (n%4) (n+1)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 4
    · have cases4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases cases4 with rfl|rfl|rfl|rfl <;>
        simp [fits,xs,advance,start,capRow,exitRow,v,l,r]
    obtain ⟨j,rfl⟩ : ∃ j, n = j+4 := ⟨n-4,by omega⟩
    rw [period,show (j+4)%4 = j%4 by omega]
    exact ih j (by omega)

theorem ends (x : Row) (m : M0 x) (h : fits x) :
    Vert x (capRow (!x.b.s) (!x.c.s)) ∧ Cap (capRow (!x.b.s) (!x.c.s)) ∧
    Lid (capRow (!x.b.s) (!x.c.s)) := by
  simp [Vert,Cap,Lid,OK,capRow,M0,Vt,fits,v,l,r] at h m ⊢
  grind

theorem witness (n : Nat) : Legal n (fill n) ∧ Fixed n (fill n) := by
  have cap := ends _ (template n (n+1)) (terminal n)
  have each (j) (h : j ≤ n) : Vert ((fill n).x j) ((fill n).y j) ∧
      joinRow n j ((fill n).y j) ((fill n).x (j+1)) ∧
      shape n j ((fill n).y j) ((fill n).x (j+1)) := by
    simp only [fill,joinRow,shape,xs,ite_eq_right (show j ≠ n+1 by omega)]
    by_cases e : offset n j
    · simp only [ite_eq_left e,ite_eq_left (show j = 0 ∧ n%4 = 1 from e)]
      rw [e.1,e.2]
      exact ⟨exceptional.1,exceptional.2.1,exceptional.2.2.1,exceptional.2.2.2.1⟩
    · simp only [ite_eq_right e,ite_eq_right (show ¬(j = 0 ∧ n%4 = 1) from e)]
      have a := regular _ (template n j)
      exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩
  refine ⟨⟨(initial _).1,by simpa only [fill,ite_true] using cap.2.1,?_,
    fun j h => (each j h).2.1⟩,(initial _).2.1,by simpa only [fill,ite_true] using cap.2.2,
    fun j h => (each j h).2.2⟩
  intro j h
  by_cases eq : j = n+1
  · subst j; simpa only [fill,ite_true] using cap.1
  exact (each j (by omega)).1
end Tube
