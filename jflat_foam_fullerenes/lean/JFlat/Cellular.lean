/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Rims

namespace JFlat.Disk.Spherical.Fixed
open Radial

def subEuler (d : Grid) (col : Nat → Nat) (k : Nat) : Int :=
  let z := incidences d
  (((positive z).countP (keep col k)) : Int) - z.2.1.countP (keep col k)

def degree (d : Grid) (dots : List Nat) : Int :=
  2 * (dots.sum : Int) - 2 * eulerCount (incidences d) - seamEuler d

theorem graded {d : Grid} {s : Soup} {p : Path} (h : preserves d s p = true)
    (dots : List Nat) : degree d dots = (Word.mk p dots).deg := by
  have e : -2 * eulerCount (incidences d) - seamEuler d = (Word.mk p []).deg :=
    eq_of_beq (Bool.and_eq_true_iff.mp h).1
  simp only [degree,Word.deg,List.sum_nil,Int.ofNat_zero] at *
  omega

theorem norm_keep (col : Nat → Nat) (k : Nat) (l : List Nat) :
    keep col k (l.eraseDups.mergeSort (· ≤ ·)) = keep col k l := by
  have e := List.mergeSort_perm l.eraseDups (· ≤ ·)
  apply Bool.eq_iff_iff.mpr
  simp only [keep,List.any_eq_true,e.mem_iff,List.mem_eraseDups]

theorem norm_count (col : Nat → Nat) (k : Nat) (xs : List (List Nat)) :
    (normalize xs).countP (keep col k) = xs.countP (keep col k) := by
  unfold normalize
  rw [(List.mergeSort_perm _ _).countP_eq,List.countP_map]
  congr 1
  funext l
  exact norm_keep col k l

/-- This identity holds for arbitrary owner colorings. In particular it
does not require enumerating a coloring or assuming a Tait extension. -/
theorem subdivision {d : Grid} {s : Soup} {p : Path} (h : preserves d s p = true)
    (col : Nat → Nat) (k : Nat) : subEuler d col k = chi s col k := by
  have e : normalize (positive (incidences d) ++ (panelCells s).2.1) =
      normalize (positive (panelCells s) ++ (incidences d).2.1) :=
    eq_of_beq (Bool.and_eq_true_iff.mp h).2
  have r := congrArg (List.countP (keep col k)) e
  rw [norm_count,norm_count,List.countP_append,List.countP_append] at r
  have t : (positive (panelCells s)).countP (keep col k) =
      s.sites.countP (keep col k) + s.faces.countP (fun i => col i != k) := by
    simp [positive,panelCells,keep,Function.comp_def]
  rw [t] at r
  change (positive (incidences d)).countP (keep col k) + s.lines.countP (keep col k) = _ at r
  simp only [subEuler,chi]
  omega
end JFlat.Disk.Spherical.Fixed
