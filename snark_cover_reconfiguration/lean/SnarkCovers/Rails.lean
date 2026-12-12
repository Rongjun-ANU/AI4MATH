-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Std

namespace SnarkCovers.Rails
open List
inductive Rail where
  | a | b | c
  deriving DecidableEq
open Rail

-- The extra path occupies none. The three rails occupy some r.
def swap (r : Rail) : Option Rail → Option Rail
  | none => some r
  | some s => if s = r then none else some s

def run : List Rail → Option Rail → Option Rail
  | [], x => x
  | r::w, x => run w (swap r x)

def reflect : Option Rail → Option Rail
  | some a => some b
  | some b => some a
  | z => z

def closes (visits : List Rail) : Prop :=
  ∃ chosen, chosen <+ visits ∧ run chosen = reflect

private theorem arrival {w : List Rail} {x : Option Rail} {r : Rail}
    (hx : x ≠ some r) (h : run w x = some r) : r ∈ w := by
  induction w generalizing x with
  | nil => exact False.elim (hx h)
  | cons t w ih =>
    by_cases hr : r = t
    · simp [hr]
    have hne : swap t x ≠ some r := by
      cases x with
      | none => simp [swap, Ne.symm hr]
      | some s =>
        simp only [swap]
        split
        · simp
        · exact hx
    exact mem_cons_of_mem t (ih hne h)

private theorem ordered {w : List Rail} {p q : Rail} (ne : p ≠ q)
    (h : run w (some p) = some q) : [p,q] <+ w := by
  induction w with
  | nil => simp [run, ne] at h
  | cons r w ih =>
    by_cases hr : p = r
    · subst r
      simp only [run, swap, ite_true] at h
      exact (singleton_sublist.mpr (arrival (by simp) h)).cons_cons _
    · simp only [run, swap, ite_eq_right hr] at h
      exact (ih h).cons _

private theorem alternating {w : List Rail} (h : [a,b] <+ w) (g : [b,a] <+ w) :
    [a,b,a] <+ w ∨ [b,a,b] <+ w := by
  induction w with
  | nil => simp at h
  | cons r w ih =>
    cases r with
    | a =>
      have h' : [b,a] <+ w := by simpa [sublist_cons_iff] using g
      exact .inl (h'.cons_cons _)
    | b =>
      have h' : [a,b] <+ w := by simpa [sublist_cons_iff] using h
      exact .inr (h'.cons_cons _)
    | c =>
      have h' : [a,b] <+ w := by simpa [sublist_cons_iff] using h
      have g' : [b,a] <+ w := by simpa [sublist_cons_iff] using g
      exact (ih h' g').imp (fun k => k.cons _) (fun k => k.cons _)

theorem criterion (w : List Rail) :
    closes w ↔ [a,b,a] <+ w ∨ [b,a,b] <+ w := by
  constructor
  · rintro ⟨u, hu, eq⟩
    have h : run u (some a) = some b := by rw [eq]; rfl
    have g : run u (some b) = some a := by rw [eq]; rfl
    exact alternating ((ordered (by decide) h).trans hu) ((ordered (by decide) g).trans hu)
  · rintro (h|h)
    · refine ⟨_,h,?_⟩
      funext x
      match x with
      | none | some a | some b | some c => rfl
    · refine ⟨_,h,?_⟩
      funext x
      match x with
      | none | some a | some b | some c => rfl
end SnarkCovers.Rails
