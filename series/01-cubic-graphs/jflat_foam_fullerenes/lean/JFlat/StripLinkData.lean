/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripLink
import JFlat.SewnRealization

/-! Certify the pointed homeomorphisms at the interior vertices of
the eight marked films. The two boundary levels use the product collar. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
open Unbounded.Shell.Joint.Local

def fansAt (a : Input) (j : ℕ) :=
  let S := scene a j
  (pool S).all fun p => border p ||
    SimpleLink.verify (graphAt p (atVertex S p)) (shape j (centerNode a j) p)

def allFans (a : Input) := (List.range 4).all (fansAt a)

theorem data_fans (a : Input) :
    allFans ⟨#[],a.web,#[],a.ports,a.mark,#[],#[]⟩ = allFans a := by rfl

theorem fan_input {t : Frame} {w : Web} {m : Nat} {d : Quad} {b : Bool}
    (h : t.source w m d b = true) (p : allFans (baseInput w m) = true) :
    allFans t.input = true := by
  simp only [Frame.source,Bool.and_eq_true,beq_iff_eq] at h
  rw [← data_fans t.input,h.1.1.1.1.1]
  rw [baseInput,h.1.1.1.1.2] at p
  exact p

theorem fan_models {a : Input} (v : allFans a = true) {j : ℕ} (hj : j < 4) :
    ∀ p ∈ pool (scene a j), border p = false →
      Same (fan (graphAt p (atVertex (scene a j) p)))
        (fan (normal (shape j (centerNode a j) p))) := by
  intro p m b
  have z := List.all_eq_true.mp (List.all_eq_true.mp v j (List.mem_range.mpr hj)) p m
  exact SimpleLink.sound (by simpa [b] using z)

theorem eight_fans :
    (allFans (baseInput JFlat.c30 15) && allFans (baseInput JFlat.w4 4)) = true := by
  native_decide

end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film

namespace JFlat.Disk.MarkedInput
open Spherical.Fixed Spherical.Fixed.Ordinary.Sewn.Film

theorem c_fans {t : Frame} (trace : cFrame = some t) : allFans t.input = true := by
  obtain ⟨_,g,_⟩ := c30_certificate
  have src := (Bool.and_eq_true_iff.mp four_replay).1
  rw [trace,g] at src
  exact fan_input (Bool.and_eq_true_iff.mp src).1 (Bool.and_eq_true_iff.mp eight_fans).1

theorem w_fans {t s e : Frame} (trace : wFrames = some (t,s,e)) : allFans t.input = true := by
  obtain ⟨_,g,_⟩ := w4_certificate
  have src := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,g] at src
  simp only [wPass,Bool.and_eq_true] at src
  rw [(w_input trace).2.1]
  exact fan_input src.1.1.1.2 (Bool.and_eq_true_iff.mp eight_fans).2

end JFlat.Disk.MarkedInput
