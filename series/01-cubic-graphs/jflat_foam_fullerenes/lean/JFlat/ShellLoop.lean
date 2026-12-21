/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellLower

/-! The whole rim of every non-zip step is an embedded polygonal
circle on the unit sphere. In particular this includes parallel
bigon edges and squares with coincident exterior labels. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open Exhaust Cells
open Terminal (Strand Ends)
open scoped Classical
variable {w v r : Web} {z : Patch} {R : Sketch} {D V W S T : Set Space}
  {x y u : Space} {i j k : ℕ} {l : List ℕ}

open Rotation
variable {a b c t : Vertex} {P : Prescribed.Diagram} {U : Set PL.Plane} {h : ℝ}


variable {e f g o p q m n : ℕ}

def rim (R : Sketch) (z : Patch) := showAt (fun i => i ∈ z.r) R

theorem rim_cons (R : Sketch) (i : ℕ) (l : List ℕ) :
    showAt (fun j => j ∈ i :: l) R = edge R i ∪ showAt (fun j => j ∈ l) R := by
  ext x
  simp only [edge,shown,List.mem_cons,mem_union]
  grind

theorem rim_end (R : Sketch) (i : ℕ) :
    showAt (fun j => j ∈ [i]) R = edge R i := by simp [edge]

theorem two_loop (s : Step w ⟨[e,f],[o,p],n⟩ v l) (d : Net w R V) :
    Terminal.Loop (edge R e ∪ edge R f) := by
  obtain ⟨π,t⟩ := Terminal.corners_drawn s (by simp) d.embedded
  have h : e ≠ f := by simpa using s.rim
  have b := t (f,o,e) (by simp [corners,sectors]) (e,p,f)
    (by simp [corners,sectors]) (by simp; grind)
  have a := b.2 e (by simp [labels]) (by simp [labels])
  have c := b.2 f (by simp [labels]) (by simp [labels])
  exact a.1.circle c.1 (fun x r y => (a.contact d.toDrawing c h x r y).1)

theorem three_loop (s : Step w ⟨[e,f,g],[o,p,q],n⟩ v l) (d : Net w R V) :
    Terminal.Loop (edge R e ∪ (edge R f ∪ edge R g)) := by
  obtain ⟨π,t⟩ := Terminal.corners_drawn s (by simp) d.embedded
  have h := s.rim
  simp at h
  have ij := t (e,p,f) (by simp [corners,sectors]) (f,q,g)
    (by simp [corners,sectors]) (by simp; grind)
  have jk := t (f,q,g) (by simp [corners,sectors]) (g,o,e)
    (by simp [corners,sectors]) (by simp; grind)
  have ik := t (e,p,f) (by simp [corners,sectors]) (g,o,e)
    (by simp [corners,sectors]) (by simp; grind)
  have a := ij.2 f (by simp [labels]) (by simp [labels])
  have b := jk.2 g (by simp [labels]) (by simp [labels])
  have c := ik.2 e (by simp [labels]) (by simp [labels])
  have u := a.contact d.toDrawing b (by grind)
  have j := c.contact d.toDrawing a (by grind)
  have k := c.contact d.toDrawing b (by grind)
  apply c.1.circle (a.1.chain b.1 (by grind))
  rintro x t (m|m)
  · exact (j x t m).1
  · exact (k x t m).1

theorem four_loop {h : ℕ} (s : Step w ⟨[e,f,g,h],[o,p,q,m],n⟩ v l) (d : Net w R V) :
    Terminal.Loop (edge R e ∪ (edge R f ∪ (edge R g ∪ edge R h))) := by
  obtain ⟨π,t⟩ := Terminal.corners_drawn s (by simp) d.embedded
  have y := s.rim
  simp at y
  have a01 := t (h,o,e) (by simp [corners,sectors]) (e,p,f)
    (by simp [corners,sectors]) (by simp; grind)
  have a02 := t (h,o,e) (by simp [corners,sectors]) (f,q,g)
    (by simp [corners,sectors]) (by simp; grind)
  have a03 := t (h,o,e) (by simp [corners,sectors]) (g,m,h)
    (by simp [corners,sectors]) (by simp; grind)
  have a12 := t (e,p,f) (by simp [corners,sectors]) (f,q,g)
    (by simp [corners,sectors]) (by simp; grind)
  have a13 := t (e,p,f) (by simp [corners,sectors]) (g,m,h)
    (by simp [corners,sectors]) (by simp; grind)
  have a32 := t (g,m,h) (by simp [corners,sectors]) (f,q,g)
    (by simp [corners,sectors]) (by simp; grind)
  rw [show edge R e ∪ (edge R f ∪ (edge R g ∪ edge R h)) =
    edge R e ∪ (edge R g ∪ (edge R h ∪ edge R f)) by ext; simp; tauto]
  exact Terminal.four_edges d.toDrawing (a01.2 e (by simp [labels]) (by simp [labels]))
    (a32.2 g (by simp [labels]) (by simp [labels]))
    (a03.2 h (by simp [labels]) (by simp [labels]))
    (a12.2 f (by simp [labels]) (by simp [labels])) (by simp; grind) (by simp; grind)

theorem rim_loop (s : Step w z v l) (h : z.r.length ≠ 1) (d : Net w R V) :
    Terminal.Loop (rim R z) := by
  obtain ⟨k,_,_,j,_⟩ := s.cut
  obtain ⟨r,x,n⟩ := z
  dsimp only at h j
  unfold sectors at j
  split at j
  · simp_all
  · rename_i h₀ h₁
    dsimp only at h₀ h₁
    subst r x
    unfold rim
    dsimp only
    rw [rim_cons,rim_end]
    exact two_loop s d
  · rename_i h₀ h₁
    dsimp only at h₀ h₁
    subst r x
    unfold rim
    dsimp only
    rw [rim_cons,rim_cons,rim_end]
    exact three_loop s d
  · rename_i h₀ h₁
    dsimp only at h₀ h₁
    subst r x
    unfold rim
    dsimp only
    rw [rim_cons,rim_cons,rim_cons,rim_end]
    exact four_loop s d
  · contradiction

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
