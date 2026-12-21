/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.CellRecords

/-! Colors of the regular-sheet components, with a separate boundary
condition at every top segment. Agreement is tested before any
evaluation. -/
namespace JFlat.Disk.Spherical
variable {w : Web} {p : Path} {s : Soup} {c : Paint}

/-- The off-domain value has no role on a checked complex. -/
def paint (s : Soup) (c : Paint) (f : Region s → Nat) (i : Nat) :=
  if h : i ∈ s.faces then f (Quot.mk (raw s).related ⟨i,h⟩) else shade s c i

def Extends (s : Soup) (c : Paint) (f : Region s → Nat) : Prop :=
  restricts s c (paint s c f) = true ∧ s.seams.all (tricolor (paint s c f)) = true

def extendColor (m : Matched w p s) (c : Paint) : Region s → Nat :=
  Quot.lift (fun i => shade s c i.val) (by
    intro x y e
    exact congrArg (fun i => hue c (i-64)) (Graph.constant m.physical x y e))

theorem paint_extend (m : Matched w p s) (c : Paint) :
    paint s c (extendColor m c) = shade s c := by
  funext i
  unfold paint
  split <;> rfl

theorem determined (m : Matched w p s) {f : Region s → Nat}
    (r : restricts s c (paint s c f) = true) : f = extendColor m c := by
  funext x
  induction x using Quot.inductionOn with
  | _ i =>
    let a := m.label i
    have bond : Quot.mk (raw s).related (m.pick a) = Quot.mk _ i :=
      Graph.connected m.physical (m.reach _ i.property).2
    have eq := eq_of_beq (List.all_eq_true.mp r _ (m.lift _ a.property).2.1)
    change paint s c f (wall 0 a.val) = hue c a.val at eq
    unfold paint at eq
    rw [dite_eq_left (m.lift _ a.property).1] at eq
    change f (Quot.mk _ (m.pick a)) = _ at eq
    rw [bond] at eq
    exact eq

theorem unique (m : Matched w p s) {f g : Region s → Nat}
    (a : Extends s c f) (b : Extends s c g) : f = g :=
  (determined m a.1).trans (determined m b.1).symm

theorem exists_color (m : Matched w p s) (c : Paint) :
    (read s c).isSome = true ↔ ∃ f, Extends s c f := by
  have iff : (read s c).isSome = true ↔
      restricts s c (shade s c) = true ∧ s.seams.all (tricolor (shade s c)) = true := by
    unfold read scan measure
    split <;> simp_all
  rw [iff]
  constructor
  · intro h
    refine ⟨extendColor m c,?_⟩
    rwa [Extends,paint_extend]
  · rintro ⟨f,h⟩
    have := determined m h.1
    rwa [this,Extends,paint_extend] at h

theorem value (m : Matched w p s) {f : Region s → Nat} (h : Extends s c f) :
    read s c = some (#[chi s (paint s c f) 0,chi s (paint s c f) 1,
      chi s (paint s c f) 2],(s.marks.map (paint s c f)).toArray) := by
  have a : paint s c f = shade s c := by rw [determined m h.1,paint_extend]
  unfold read
  rw [← a,scan,ite_eq_left h.1,measure,ite_eq_left h.2]

structure Certificate (w : Web) (p : Path) (g : Globe) (s : Soup) : Prop where
  made : construct w p = some (g,s)
  components : Matched w p s
  domain : active s = true
  agrees : ∀ c ∈ (enumerate w).toList, read s c = sewn p c

theorem valid_sheets {ps : List Path} (h : allWords w ps = true) (hp : p ∈ ps) :
    ∃ g s, Certificate w p g s := by
  have a := List.all_eq_true.mp h p hp
  cases e : construct w p with
  | none => rw [e] at a; contradiction
  | some v =>
    obtain ⟨g,s⟩ := v
    rw [e] at a
    change verify w p (enumerate w).toList s = true at a
    obtain ⟨v,u⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨r,d⟩ := Bool.and_eq_true_iff.mp v
    exact ⟨g,s,e,match_of_check r,d,fun c hc => eq_of_beq (List.all_eq_true.mp u c hc)⟩

theorem from_data {g : Globe} (h : Certificate w p g s) (act : Active w p)
    (hc : c ∈ (enumerate w).toList) :
    (∃ f, Extends s c f) ↔ (∃ f, Agrees w p c f) := by
  rw [← exists_color h.components,h.agrees c hc,← extension_iff act]
  simp [sewn]

end JFlat.Disk.Spherical
