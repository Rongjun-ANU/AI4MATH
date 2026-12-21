/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPortsPath

/-! All three directions at every surviving vertex of the zip agree
with those of the input, in the specified cyclic order. -/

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


namespace Ports
variable {α δ β γ ε n : ℕ} {A B C E X Y G H : Set Space}
  {L : Sketch} {p : Path} {Q : Board}


variable (s : Step w (zip α δ β γ ε n) v [])
  (d : Net w (stubs R α δ β γ ε A D B C E) V)
  (eye : Eye w R α δ β γ ε A D B C E X Y G H V)
  (f : Trim w R V α δ β γ ε E X Y G H)
  (q : Unlooped v)
local notation "z₀" => zip α δ β γ ε n
local notation "R₀" => stubs R α δ β γ ε A D B C E
local notation "T₀" => push z₀ ((α,X)::(β,Y)::R)
local notation "J₀" => Max.max (SDiff.sdiff V E) (gates R X Y)
local notation "M₀" => arcs R X Y
local notation "F₀" => bundle w z₀ α β ε


open Filter

include eye f in
theorem previous (e : x ∈ V \ E) (i : ℕ) :
    coneAt (edge R i) x = coneAt (edge R₀ i) x := by
  have p := PL.Polyhedral.join eye.left_panel.1 eye.right_panel.1
  have h := disjoint_left.mp f.avoids e
  apply same_near
  filter_upwards [(PL.Cone.uniform p 0).1.isClosed.isOpen_compl.mem_nhds h] with y g
  refine ⟨fun t => old_edge A D B C E α δ β γ ε R i t,?_⟩
  intro t
  obtain ⟨o,b,r,m⟩ := shown.mp t
  simp only [stubs,List.mem_cons] at b
  rcases b with rfl|rfl|rfl|rfl|rfl|b
  · exact (g (.inl (eye.first (.inl m)))).elim
  · exact (g (.inl (eye.first (.inr m)))).elim
  · exact (g (.inr (eye.second (.inl m)))).elim
  · exact (g (.inr (eye.second (.inr m)))).elim
  · exact (g (.inl (eye.seam m).1)).elim
  · exact shown.mpr ⟨_,b,r,m⟩

include s d eye f q in
theorem same (e : x ∈ V \ E) (t : x ∈ edge R₀ i) :
    coneAt (edge T₀ (rep (strands z₀) i)) x = coneAt (edge R₀ i) x := by
  let k := rep (strands z₀) i
  let N := F₀ k \ {i+2}
  have b := (kept eye f e).2.2 i
  have h : i+2 ∈ F₀ k := ⟨outside d eye (b.mpr t),rfl⟩
  have a : Curves R := fun _ m => d.curves _ (by simp [stubs,m])
  have closed (j : ℕ) : IsClosed (M₀ j) := by
    have g : Wires (M₀ j) := by
      match j with
      | 0 => exact eye.left_wire.1
      | 1 => exact eye.right_wire.1
      | j+2 => exact (a.arc j).1
    exact (PL.Cone.uniform g.poly 0).1.isClosed
  have fin : N.Finite := (finite w ε).subset (fun _ m => m.1.1)
  have shut : IsClosed (⋃ j ∈ N, M₀ j) := fin.isClosed_biUnion (fun j _ => closed j)
  have miss : x ∉ ⋃ j ∈ N, M₀ j := by
    intro m
    obtain ⟨j,g⟩ := mem_iUnion.mp m
    obtain ⟨p,t'⟩ := mem_iUnion.mp g
    exact p.2 (show j = i+2 from unique s d eye f q e p.1 h t' (b.mpr t))
  rw [← previous eye f e i,parts d eye]
  apply same_near
  filter_upwards [shut.isOpen_compl.mem_nhds miss] with y g
  constructor
  · rintro ⟨j,p,u⟩
    by_cases j₀ : j = i+2
    · subst j; exact u
    · exact (g (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨⟨p,j₀⟩,u⟩⟩)).elim
  · exact fun r => ⟨_,h,r⟩

include s d eye f q in
theorem order : Inherited w R₀ V v T₀ (V \ E) := by
  obtain ⟨r,b⟩ := cut_list s
  refine ⟨sdiff_subset,?_⟩
  intro o m
  obtain ⟨a,t,rfl⟩ := (b.down o).mp m
  have y : a ∈ r.flatMap flags := by simpa [zip,hub] using t
  have j : a ∈ w.flatMap flags := by
    apply b.top.mem_iff.mpr
    rw [List.flatMap_append]
    exact List.mem_append_right _ y
  refine ⟨_,j,?_⟩
  intro x e g
  have u : x ∈ V \ E := by
    obtain ⟨a',t',l⟩ := List.mem_flatMap.mp y
    refine ⟨e,fun m => b.away _ t' ε ((labels_at l _).mpr
      ((g ε).mp (stub_core _ _ _ _ _ _ _ _ _ _ _ m))) (by simp [zip])⟩
  refine ⟨u,pinned d eye f u g,?_⟩
  have k (i) (a' : i ∈ labels a) := same s d eye f q u ((g i).mpr a')
  unfold triple recolor
  exact Prod.ext (k _ (by simp [labels])) (Prod.ext (k _ (by simp [labels])) (k _ (by simp [labels])))

end Ports

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
