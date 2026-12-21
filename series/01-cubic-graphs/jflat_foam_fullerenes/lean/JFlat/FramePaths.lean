/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Compare
import JFlat.Facets

/-! Check path membership for the words actually used in the
frames, including every summand of an adapted W4 column. -/
namespace JFlat.Disk.Spherical.Fixed

def patchCode (z : Patch) := (z.r,z.x,z.cap)

def appears (ps : List Path) (p : Path) :=
  ps.any fun q => q.map patchCode == p.map patchCode

def inFrame (t : Frame) (j n : Nat) :=
  let w := t.input.web[j]!
  let b := j == 0
  let ps := paths w b
  marked.contains (w,b) && t.input.colors[j]! == enumerate w &&
    (List.finRange n).all fun i =>
      let e := t.original j i.val
      e.valid w b && e.terms.all (fun u => appears ps u.path) &&
        decide (t.v j i.val = t.observe j e)

def allRows (t : Frame) (d : Quad) :=
  inFrame t 0 d.a && inFrame t 1 d.b && inFrame t 2 d.c && inFrame t 3 d.d

def sampled : Bool :=
  (match cFrame with
   | none => false
   | some t => allRows t cDims) &&
  (match wFrames with
   | none => false
   | some (r,t,u) => inFrame r 0 180 && allRows t wSmall && allRows u wDims)

theorem sampled_replay : sampled = true := by native_decide

theorem appears_iff (ps : List Path) (p : Path) : appears ps p = true ↔ p ∈ ps := by
  have inj : ∀ x y, patchCode x = patchCode y → x = y := by
    rintro ⟨a,b,c⟩ ⟨i,j,k⟩
    simp [patchCode]
  simp only [appears,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨q,hq,eq⟩
    have h : q = p := by
      clear hq
      induction q generalizing p with
      | nil => cases p <;> simp_all
      | cons z l ih =>
        cases p with
        | nil => contradiction
        | cons y t =>
          have u := List.cons.inj eq
          rw [inj z y u.1,ih t u.2]
    exact h ▸ hq
  · exact fun hp => ⟨p,hp,rfl⟩

end JFlat.Disk.Spherical.Fixed
