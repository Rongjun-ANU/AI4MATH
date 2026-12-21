/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.MiddleTiles

/-! The degree check in the transfer code also detects every
out-of-range port. No extra hypothesis on the input colors is needed. -/
namespace JFlat.Disk.Middle
open Interface
variable {j a b z : Nat} {l : List Nat} {p : Paint}

def shape (j a b c d : Nat) : Bool :=
  match j with
  | 0 => a == c && b == d && a != b
  | 1 => a == b && c == d && a != c
  | 2 => a == b && b == c && c == d
  | 3 => a == d && b == c && a != b
  | _ => false

def layout (j a b : Nat) : List Nat :=
  if j = 1 then [a,a,b,b] else if j = 3 then [a,b,b,a] else [a,b,a,b]

def cost (a b k : Nat) : Int := if a = k ∨ b = k then 0 else -1

theorem omission (j a b k : Nat) :
    middleEuler (layout j a b) k = cost a b k := by
  unfold layout
  split_ifs <;> by_cases ha : a = k <;> by_cases hb : b = k <;>
    simp [middleEuler,cost,ha,hb]

theorem bounded (h : cost a b 0 + cost a b 1 + cost a b 2 = (if a = b then -2 else -1)) :
    a < 3 ∧ b < 3 := by
  unfold cost at h
  split_ifs at h <;> omega

theorem first_guard {x : Bool} {rest : Option Nat}
    (h : (do guard x; rest) = some z) : x = true ∧ rest = some z := by
  cases x <;> simp [guard,bind,Option.bind,failure,pure] at h ⊢
  exact h

theorem from_code {c d : Nat} (h : middle j [a,b,c,d] = some z) :
    shape j a b c d = true ∧
    middleEuler [a,b,c,d] 0 + middleEuler [a,b,c,d] 1 + middleEuler [a,b,c,d] 2 =
      -shift[j]! := by
  let w := [a,b,c,d]
  change (do
    guard (shape j a b c d)
    guard ([0,1,2].all fun k => (w.countP fun x => x != k) % 2 == 0)
    guard (middleEuler w 0 + middleEuler w 1 + middleEuler w 2 == -shift[j]!)
    return root (middleEuler w 1 + 2 * middleEuler w 2)) = some z at h
  exact ⟨(first_guard h).1,eq_of_beq (first_guard (first_guard (first_guard h).2).2).1⟩

theorem shaped (hj : j < 4) (len : l.length = 4) (h : middle j l = some z) :
    ∃ a b, l = layout j a b ∧ (a = b ↔ j = 2) ∧ a < 3 ∧ b < 3 := by
  have exp : ∃ a b c d, l = [a,b,c,d] := by
    match l with
    | [a,b,c,d] => exact ⟨_,_,_,_,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len
  obtain ⟨a,b,c,d,rfl⟩ := exp
  obtain ⟨s,u⟩ := from_code h
  have key : ∃ x y, [a,b,c,d] = layout j x y ∧ (x = y ↔ j = 2) := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
    · refine ⟨a,b,?_⟩
      simp [shape] at s
      obtain ⟨⟨rfl,rfl⟩,n⟩ := s
      simp [layout,n]
    · refine ⟨a,c,?_⟩
      simp [shape] at s
      obtain ⟨⟨rfl,rfl⟩,n⟩ := s
      simp [layout,n]
    · refine ⟨a,a,?_⟩
      simp [shape] at s
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := s
      simp [layout]
    · refine ⟨a,b,?_⟩
      simp [shape] at s
      obtain ⟨⟨rfl,rfl⟩,n⟩ := s
      simp [layout,n]
  obtain ⟨x,y,e,k⟩ := key
  refine ⟨x,y,e,k,bounded ?_⟩
  rw [e,omission,omission,omission] at u
  simp only [u,k]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;> decide

theorem extension (hj : j < 4) (len : l.length = 4) (h : middle j l = some z) :
    ∃! p, valid j p = true ∧ trace j p = l := by
  obtain ⟨a,b,rfl,e,ha,hb⟩ := shaped hj len h
  have lift : ∃ u ∈ permutations3, trace j (color j u) = layout j a b := by
    by_cases eq : a = b
    · have hj' := e.mp eq
      subst j b
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl
      · exact ⟨(0,1,2),by decide,rfl⟩
      · exact ⟨(1,0,2),by decide,rfl⟩
      · exact ⟨(2,0,1),by decide,rfl⟩
    · have nj := mt e.mpr eq
      refine ⟨(a,b,3-a-b),rgb ha hb (by omega) eq (by omega) (by omega),?_⟩
      rcases (show j = 0 ∨ j = 1 ∨ j = 3 by omega) with rfl|rfl|rfl <;> rfl
  obtain ⟨u,hu,t⟩ := lift
  have v := checked hj hu
  simp only [facts,Bool.and_eq_true,beq_iff_eq] at v
  refine ⟨_,⟨v.1.1.1.1,t⟩,?_⟩
  rintro q ⟨a',b'⟩
  have v' := counts hj a'
  simp only [facts,Bool.and_eq_true,beq_iff_eq] at v'
  exact v'.1.1.1.2.symm.trans ((congrArg (fill j) (b'.trans t.symm)).trans v.1.1.1.2)

theorem accepted (hj : j < 4) (v : valid j p = true) :
    middle j (trace j p) = some (root (change j p 1 + 2 * change j p 2)) ∧
    change j p 0 + change j p 1 + change j p 2 = -shift[j]! := by
  have u := counts hj v
  simp only [facts,Bool.and_eq_true,beq_iff_eq] at u
  exact ⟨u.1.1.2,u.1.2⟩

theorem link (t : Frame) (hj : j < 4) (h : check t j = true)
    {e : Link} (he : e ∈ interfaces t.input j) :
    ∃! p, valid j p = true ∧ trace j p = e.ends := by
  have a := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e he
  simp only [Bool.and_eq_true,beq_iff_eq] at a
  exact extension hj a.1.2 a.2

theorem link_record {e : Link} (hj : j < 4) (v : valid j p = true) (u : trace j p = e.ends) :
    record j p = Roots.elbow e := by
  rw [record,Roots.elbow,delta hj v (by decide : 0 < 3),delta hj v (by decide : 1 < 3),
    delta hj v (by decide : 2 < 3),u]

end JFlat.Disk.Middle
