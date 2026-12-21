/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IndexGram

/-! The raw W4 frame at one. All rows except 178 are orthogonal
to every generator of weight −5. Column 127 is dual to row 178.
Three of its nonzero coordinates have a unique common boundary star. -/
namespace JFlat.Disk.W4Index.Stars
variable {t s e : Frame}

def a : Fin 180 := 29
def b : Fin 180 := 23
def c : Fin 180 := 10

def paint (t : Frame) (j : Fin 180) := (enumerate t.input.web[0]!)[j.val]!

def commonStars (w : Web) (x y z : Paint) :=
  (List.finRange w.length).filter fun i =>
    (labels w[i.val]!).all fun l => decide (hue x l = hue y l ∧ hue x l = hue z l)

def test (t : Frame) : Bool :=
  let u := t.v 0 first.val
  ((List.finRange 180).all fun i =>
    (i == last || !allowed (-5 + degree t 0 i)) &&
    pairing u (t.v 0 i.val) == (if i = last then 1 else 0)) &&
  (u.entries[a.val]! != 0 && u.entries[b.val]! != 0 && u.entries[c.val]! != 0) &&
  (commonStars t.input.web[0]! (paint t a) (paint t b) (paint t c)).length % 2 == 1 &&
  (decorated t.input.web[0]! true).all (fun v => v.deg != -5)

def run (fs : Option (Frame × Frame × Frame)) : Bool :=
  match fs with
  | some (t,_,_) => test t
  | none => false

theorem checked : run wFrames = true := by native_decide

structure Facts (t : Frame) : Prop where
  off : ∀ i : Fin 180, i ≠ last → ∀ k : ℕ, -5 + degree t 0 i ≠ 6 * (k : ℤ)
  dual : ∀ i : Fin 180, pairing (t.v 0 first.val) (t.v 0 i.val) = if i = last then 1 else 0
  support : (t.v 0 first.val).entries[a.val]! ≠ 0 ∧
    (t.v 0 first.val).entries[b.val]! ≠ 0 ∧ (t.v 0 first.val).entries[c.val]! ≠ 0
  odd : (commonStars t.input.web[0]! (paint t a) (paint t b) (paint t c)).length % 2 = 1
  skip : ∀ u ∈ decorated t.input.web[0]! true, u.deg ≠ -5

theorem facts (p : wFrames = some (t,s,e)) : Facts t := by
  have h := checked
  rw [p] at h
  simp only [run,test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,bne_iff_ne,
    Array.all_eq_true] at h
  refine ⟨?_,fun i => (h.1.1.1 i (List.mem_finRange i)).2,and_assoc.mp h.1.1.2,h.1.2,?_⟩
  · intro i ne k
    have u := (h.1.1.1 i (List.mem_finRange i)).1
    simp [allowed,ne] at u
    omega
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hu
    exact h.2 i hi

end JFlat.Disk.W4Index.Stars
