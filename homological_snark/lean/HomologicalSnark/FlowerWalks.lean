import Std

/-! Path semantics of the Flower transfer matrices.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerTransfer

abbrev Letter := BitVec 2
abbrev State := Fin 27
abbrev Matrix := Array (BitVec 27)

def colors (s : State) : Letter × Letter × Letter :=
  (.ofNat 2 (s.val / 9 + 1), .ofNat 2 (s.val / 3 % 3 + 1), .ofNat 2 (s.val % 3 + 1))

def label (s : State) : Letter := (colors s).1 ^^^ (colors s).2.1 ^^^ (colors s).2.2

def adjacent (a b : State) : Bool :=
  (colors a).1 != (colors b).1 && (colors a).2.1 != (colors b).2.1 &&
    (colors a).2.2 != (colors b).2.2

def twist (c : Letter) : Letter := if c = 2 then 3 else if c = 3 then 2 else c

def twistState (s : State) : State :=
  let (a,b,c) := colors s
  Fin.ofNat 27 (9 * ((twist a).toNat - 1) + 3 * ((twist b).toNat - 1) + ((twist c).toNat - 1))

theorem twistState_colors : ∀ s : State, colors (twistState s) =
    (twist (colors s).1, twist (colors s).2.1, twist (colors s).2.2) := by decide

def column (M : Matrix) (b : State) : BitVec 27 := M[b.val]?.getD 0

def initial : Matrix := Array.ofFn fun b : State => BitVec.twoPow 27 b.val

private def predecessors (b : State) := (List.finRange 27).filter fun a => adjacent a b

private def join (M : Matrix) : List State → BitVec 27
  | [] => 0
  | a :: tail => column M a ||| join M tail

def step (M : Matrix) (u : Letter) : Matrix :=
  Array.ofFn fun b : State => if label b = u then join M (predecessors b) else 0

private theorem readOfFn (f : State → BitVec 27) (b : State) :
    column (Array.ofFn f) b = f b := by simp [column, b.isLt]

private theorem readJoin (M : Matrix) (ss : List State) (a : State) :
    (join M ss).getLsbD a.val = true ↔ ∃ p ∈ ss, (column M p).getLsbD a.val = true := by
  induction ss with
  | nil => simp [join]
  | cons p ss ih =>
    rw [join, BitVec.getLsbD_or, Bool.or_eq_true, ih]
    simp [List.mem_cons]

/-- The word is in ordinary path order. Each state records three nonzero colours. -/
inductive Path : State → List Letter → State → Prop
  | nil (a) : Path a [] a
  | cons {a b c u w} : adjacent a b = true → label b = u → Path b w c → Path a (u :: w) c

private theorem path_append_one (a b : State) (w : List Letter) (u : Letter) :
    Path a (w ++ [u]) b ↔ ∃ p, Path a w p ∧ adjacent p b = true ∧ label b = u := by
  induction w generalizing a with
  | nil =>
    constructor
    · intro h
      cases h with | cons hn hl t => cases t; exact ⟨a, .nil a, hn, hl⟩
    · rintro ⟨p,h,hn,hl⟩
      cases h
      exact .cons hn hl (.nil _)
  | cons v w ih =>
    constructor
    · intro h
      cases h with
      | cons hn hl t =>
        obtain ⟨p,mid,pend,lb⟩ := (ih _).mp t
        exact ⟨p, .cons hn hl mid, pend, lb⟩
    · rintro ⟨p,h,pend,lb⟩
      cases h with | cons hn hl t => exact .cons hn hl ((ih _).mpr ⟨p,t,pend,lb⟩)

def run (w : List Letter) : Matrix := w.foldl step initial

theorem snocInduction {P : List α → Prop} (nil : P [])
    (snoc : ∀ w a, P w → P (w ++ [a])) (w : List α) : P w := by
  have aux : ∀ l : List α, P l.reverse := by
    intro l
    induction l with
    | nil => exact nil
    | cons a l ih => simpa only [List.reverse_cons] using snoc _ a ih
  simpa using aux w.reverse

private theorem run_snoc (w : List Letter) (u : Letter) : run (w ++ [u]) = step (run w) u := by
  simp [run, List.foldl_append]

theorem entry_iff_path (w : List Letter) (a b : State) :
    (column (run w) b).getLsbD a.val = true ↔ Path a w b := by
  induction w using snocInduction generalizing b with
  | nil =>
    rw [show run [] = initial from rfl, initial, readOfFn, BitVec.getLsbD_twoPow]
    simp only [b.isLt, decide_true, Bool.true_and, decide_eq_true_eq]
    constructor
    · intro h
      have eq : b = a := Fin.ext h
      subst b
      exact Path.nil a
    · intro h; cases h; rfl
  | snoc w u ih =>
    rw [path_append_one, run_snoc, step, readOfFn]
    by_cases h : label b = u
    · simp only [h, ite_true, readJoin, predecessors, List.mem_filter, List.mem_finRange,
        true_and, ih, and_true]
      exact ⟨fun ⟨p,hn,hp⟩ => ⟨p,hp,hn⟩, fun ⟨p,hp,hn⟩ => ⟨p,hn,hp⟩⟩
    · simp [h]

def trace (M : Matrix) : Bool :=
  (List.finRange 27).any fun a => (column M (twistState a)).getLsbD a.val

theorem trace_iff_path (w : List Letter) :
    trace (run w) = true ↔ ∃ a, Path a w (twistState a) := by
  simp only [trace, List.any_eq_true, List.mem_finRange, true_and, entry_iff_path]

end HomologicalSnark.FlowerTransfer
