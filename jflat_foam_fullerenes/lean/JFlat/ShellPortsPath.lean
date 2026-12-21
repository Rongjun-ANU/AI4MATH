/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPorts
import JFlat.ShellPanels

/-! Only the strip of the smoothed edge needs new planar charts.
Away from it both graphs have the old wall chart. -/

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

local notation "B₀" => wings R α β ε X Y (Max.max A D) (Max.max B C) G H E

def Strip (Q : Board) (V E : Set Space) :=
  ∀ x ∈ showAt all Q.panel, ∃ a : Site, Nonempty (Rows x (Q.read all) a) ∧
    (a.kind = .regular ↔ x ∉ E) ∧ (a.star.upper.length = 3 ↔ x ∈ V) ∧
    a.star.lower.length ≠ 3

def JointRows (Q : Board) (V E : Set Space) :=
  let j := Q.read all
  ∀ x ∈ j.inner ∪ j.panel ∪ j.outer, ∃ a : Site, Nonempty (Rows x j a) ∧
    (a.kind = .regular ↔ x ∉ V ∪ E) ∧ (a.star.upper.length = 3 ↔ x ∈ V) ∧
    (a.star.lower.length = 3 ↔ x ∈ V \ E)

theorem JointRows.panel (r : JointRows Q V E) (last : Bool)
    (b : last → V \ E = ∅) : SectorData Q V (V ∪ E) last := by
  intro x t
  obtain ⟨a,h,g,i,j⟩ := r _ t
  refine ⟨a,h,g,i,fun e k => ?_⟩
  have q := j.mp k
  rw [b e] at q
  exact q

theorem JointRows.lower (r : JointRows Q V E) (z : Patch) :
    Upright (showAt all (push z Q.inner)) (V \ E) := by
  rw [← relabel _ _ (plain z)]
  intro x h
  obtain ⟨_,⟨a⟩,_,_,k⟩ := r _ (.inl (.inl h))
  exact a.wall true rfl h k

theorem board :
    (B₀).read all = ⟨showAt all R₀,X ∪ Y ∪ showAt all R,G ∪ H⟩ := by
  simp only [Board.read,wings,stubs,showAt,lit (I:=all) (by trivial),union_empty]
  congr 1 <;> ext <;> simp only [mem_union] <;> tauto

include eye in
theorem beyond (m : x ∉ G ∪ H) :
    (x ∈ showAt all R₀ ↔ x ∈ showAt all R) ∧
    (x ∈ X ∪ Y ∪ showAt all R ↔ x ∈ showAt all R) ∧ x ∉ E := by
  have g : x ∉ G := fun t => m (.inl t)
  have h : x ∉ H := fun t => m (.inr t)
  have no : x ∉ E := fun t => g (eye.seam t).1
  have a : x ∉ A ∪ D := fun t => g (eye.first t)
  have b : x ∉ B ∪ C := fun t => h (eye.second t)
  have c : x ∉ X := fun t => g (eye.left_arc t)
  have r : x ∉ Y := fun t => h (eye.right_arc t)
  simp only [stubs,showAt,lit (I:=all) (by trivial),mem_union] at *
  tauto

include eye f in
theorem charts (g : Wall (showAt all R₀) V) (r : Strip B₀ V E) : JointRows B₀ V E := by
  have b : (B₀).read all = ⟨showAt all R₀,X ∪ Y ∪ showAt all R,G ∪ H⟩ := board
  dsimp only [JointRows]
  rw [b]
  intro x h
  by_cases m : x ∈ G ∪ H
  · have t : x ∈ showAt all (B₀).panel := by
      change x ∈ ((B₀).read all).panel
      rw [b]; exact m
    obtain ⟨a,j,l,u,y⟩ := r _ t
    rw [b] at j
    have n : x ∉ V \ E := fun q => disjoint_left.mp f.avoids q m
    exact ⟨a,j,l.trans (by simp only [mem_union,mem_sdiff] at *; tauto),u,iff_of_false y n⟩
  · obtain ⟨i,o,n⟩ := beyond eye m
    have t : x ∈ showAt all R₀ := by
      rcases h with (h|h)|h
      · exact i.mpr (o.mp h)
      · exact (m h).elim
      · exact h
    have p := PL.Polyhedral.join eye.left_panel.1 eye.right_panel.1
    have u : coneAt (X ∪ Y ∪ showAt all R) x = coneAt (showAt all R₀) x := by
      apply same_near
      filter_upwards [(PL.Cone.uniform p 0).1.isClosed.isOpen_compl.mem_nhds m] with y l
      exact (beyond eye l).2.1.trans (beyond eye l).1.symm
    have j : coneAt (G ∪ H) x = coneAt ∅ x := by rw [absent p m,no_cone]
    refine ⟨_,copy_rows (g _ t).some rfl u j,?_⟩
    by_cases e : x ∈ V <;> simp [wallSite,Site.star,Site.kind,n,e]

end Ports

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice

/-! Both zip cases on the prescribed plane. The only choices for the
initial step are the regular neighborhood, its own charts and the
trimmed exterior intervals. The subsequent graphs are constructed. -/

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
variable {p : Path} {Q : Board}

/-- A geometric edge neighborhood on the given sketch. Neither
a lower web nor a lower drawing occurs in these data. -/
inductive Neighborhood : Web → Sketch → Set Space → Patch → Board → Set Space → Prop
  | cut {w : Web} {R : Sketch} {a d b c e n : ℕ} {A D B C E X Y G H V : Set Space}
      (eye : Eye w R a d b c e A D B C E X Y G H V)
      (exterior : Trim w R V a d b c e E X Y G H)
      (charts : Strip (wings R a b e X Y (A ∪ D) (B ∪ C) G H E) V E) :
      Neighborhood w (stubs R a d b c e A D B C E) V (zip a d b c e n)
        (wings R a b e X Y (A ∪ D) (B ∪ C) G H E) E

variable {E : Set Space}

theorem Neighborhood.lower (a : Neighborhood w R V z Q E) (s : Step w z v [])
    (t : Net w R V) (q : Unlooped v) : Net v (push z Q.inner) (V \ E) := by
  cases a with
  | cut eye e _ => exact reduce s t eye e q

theorem Neighborhood.path (a : Neighborhood w R V z Q E) (s : Step w z v [])
    (t : Net w R V) (j : History v false p) :
    Reductions v (push z Q.inner) (V \ E) v p (push z Q.inner) (V \ E) :=
  reductions j rfl (a.lower s t j.start.loopless) (.refl ..)

theorem Neighborhood.frame (a : Neighborhood w R V z Q E) (j : History w true (z::p))
    (t : Net w R V) (g : Upright (showAt all R) V)
    (h : ∀ v, Step w z v [] → History v false p → SidesAvailable v (push z Q.inner) (V \ E)) :
    Framed w true (z::p) R V := by
  cases a with
  | @cut R α δ β γ ε n A D B C E X Y G H V eye e b =>
    let Z := zip α δ β γ ε n
    have r := charts eye e (wall g) b
    have rid (v l) (s : Step w Z v l) :
        ridges (stubs R α δ β γ ε A D B C E) V Z = V ∪ E := by
      have t (i : ℕ) (m : i ∈ [α,δ,β,γ]) : i ≠ ε := by simpa [Z,zip] using s.apart i m
      simp [ridges,Z,zip,initial_core eye.clear,select,t α (by simp),t δ (by simp),
        t β (by simp),t γ (by simp)]
    cases j with
    | fill y k u s =>
      have c := r.panel true (fun _ => gone t eye s)
      rw [← rid _ _ s] at c
      exact .fill k u s y.loopless t.toDrawing (.smooth eye) c.panel
        (c.cap Z (Terminal.zip_edges s y.paired y.loopless eye t.toDrawing (cap t eye e s y)))
    | @add w v z _ p y k u s l =>
      have c := r.panel false (by simp)
      rw [← rid _ _ s] at c
      exact .add k u s y.loopless t.toDrawing (.smooth eye) c.panel
        (SidesAvailable.start (h v s l) l (reduce s t eye e l.start.loopless) (r.lower Z))

theorem prescribed (d : Prescribed.PlaneDrawing P w U) (j : History w true (z::p))
    (m : Prescribed.Positioned h P R) (a : Curves R) (r : Uses w R)
    (cut : Neighborhood w R (Prescribed.put h '' U) z Q E)
    (g : Upright (showAt all R) (Prescribed.put h '' U))
    (sides : ∀ v, Step w z v [] → History v false p →
      SidesAvailable v (push z Q.inner) ((Prescribed.put h '' U) \ E)) :
    Standard.ClassFormula P w (z::p) U := by
  have k := cut.frame j (lift_net d j.start.loopless m (d.drawing m a r)) g sides
  obtain ⟨A,Z,u,v⟩ := k.stack
  have t := Standard.realizes (m.half u v)
  rw [Prescribed.project m.pos (fun x i => m.fits x (d.subset i))] at t
  exact Standard.on_quotient (t.cellular d.plan d.finite)

end Ports

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
