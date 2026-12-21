/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPLFrame
import JFlat.ShellPLMarks
import JFlat.ShellPLStrip
import JFlat.ShellZipEnds

/-! Realize any history on a prescribed drawing from surface theorems.
The split sketch has the same trace for every selection of labels. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.BallMap (size)
open PL.Cone (ray)
open Exhaust Cells
open scoped Classical

namespace Atlas
variable {S T D V M E : Set Space} {x y : Space}

variable {w v : Web} {z : Patch} {l : List ℕ} {R : Sketch} {P : Prescribed.Diagram}
  {U : Set PL.Plane} {h : ℝ} {Q : Board} {X Y : Set Space}

open Prescribed (put)
open Ports (Line zip)
open Rotation (flags occurs)
open Terminal (Ends)

variable {o : Directed.Order} {i j α δ β γ ε n : ℕ} {p : Path} {b : Bool}

theorem assigned (d : Prescribed.PlaneDrawing P w U) (m : Prescribed.Positioned h P R)
    (t : Net w R (put h '' U)) (r : Unlooped w) (k : (ε,i,j) ∈ w.flatMap flags)
    (a : x ∈ put h '' U) (e : At R x (ε,i,j))
    (p : o.positive x (triple R x (ε,i,j))) :
    Trivalent o (showAt all R) (edge R ε) (edge R i) (edge R j) x := by
  have y := flag_valid r k
  simp [labels] at y
  have u (l) (v : l ∈ labels (ε,i,j)) := (Directions.split_edge d m ((e l).mpr v)).1 a
  have q (l) : edge R l ⊆ showAt all R := fun _ h => seen_iff.mpr ⟨l,trivial,h⟩
  have g (a b : ℕ) (s : a ∈ labels (ε,i,j)) (k : a ≠ b) :
      coneAt (edge R a) x ≠ coneAt (edge R b) x := by
    intro e
    obtain ⟨c,h,n⟩ := u a s
    exact Directions.distinct t.finite (t.simple _ _ k) h n (e.symm.trans n) rfl
  refine ⟨⟨(t.curves.arc _).1,(t.curves.arc _).1⟩,⟨q _,q _⟩,
    ⟨u _ (by simp [labels]),u _ (by simp [labels]),u _ (by simp [labels])⟩,
    ⟨g _ _ (by simp [labels]) (by grind),g _ _ (by simp [labels]) (by grind),
      g _ _ (by simp [labels]) (by grind)⟩,?_,p⟩
  ext v
  rw [trace_cone t.toDrawing]
  constructor
  · rintro ⟨r,_,h,hit⟩
    have z : r = ε ∨ r = i ∨ r = j := by simpa [labels] using (e r).mp h
    rcases z with eq|eq|eq
    · exact .inl (.inl (eq ▸ hit))
    · exact .inl (.inr (eq ▸ hit))
    exact .inr (eq ▸ hit)
  rintro ((h|h)|h)
  · exact ⟨_,trivial,(e ε).mpr (by simp [labels]),h⟩
  · exact ⟨_,trivial,(e i).mpr (by simp [labels]),h⟩
  exact ⟨_,trivial,(e j).mpr (by simp [labels]),h⟩

theorem ordered_line (d : Prescribed.PlaneDrawing P w U) (m : Prescribed.Positioned h P R)
    (k : ε ∈ edges w) (e : Ends (put h '' U) R ε x y) : Line x y (edge R ε) := by
  obtain ⟨a,i,b,j,r,_⟩ := Ports.mountedEnds d m _ k
  obtain ⟨s,t,u⟩ := r.ends
  rcases e.2 _ s i with h|h <;> rcases e.2 _ t j with g|g
  · exact (u (h.trans g.symm)).elim
  · rw [← h,← g]; exact r
  · rw [← h,← g]; exact r.flip
  exact (u (h.trans g.symm)).elim

theorem arc_open (t : Net w R V) (e : Ends V R ε x y) (u : Space) (a : u ∈ edge R ε)
    (r : u ≠ x) (s : u ≠ y) : coneAt (showAt all R) u = coneAt (edge R ε) u := by
  apply eq_cones t.toDrawing
  intro j p
  have q : j = ε := by
    by_contra n
    exact (e.2 _ a (t.simple _ _ n ⟨p,a⟩)).elim r s
  exact iff_of_true trivial q

theorem zip_shape (d : Prescribed.PlaneDrawing P w U) (m : Prescribed.Positioned h P R)
    (t : Net w R (put h '' U)) (j : PlanarWeb w) (c : Cyclic o)
    (k : Directed.Compatible o w R (put h '' U)) (ds : Disks) (nb : Collars o)
    (s : Step w (zip α δ β γ ε n) v l) :
    ∃ Q E D X Y, Ports.Ribbon.Shape w R (put h '' U) (zip α δ β γ ε n) Q E D X Y ∧
      DiskLinks D (X ∪ Y) := by
  obtain ⟨x,a,y,b,e,i,g,u,r⟩ := Ports.orderedEnds s j t k c
  have p : (ε,α,β) ∈ w.flatMap flags := occurs s (by simp [corners,sectors,zip])
  have q : (ε,γ,δ) ∈ w.flatMap flags := occurs s (by simp [corners,sectors,zip])
  have l₀ := assigned d m t j.loopless p a i u
  have l₁ := assigned d m t j.loopless q b g r
  obtain ⟨f,z⟩ := nb _ _ _ _ _ _ _ x y (t.curves.part all).1 (t.curves.part all).2
    t.finite (ordered_line d m (s.labels.1 (by simp [zip])) e)
    (fun _ h => seen_iff.mpr ⟨_,trivial,h⟩)
    (fun _ h => e.2 _ h.1 h.2) (arc_open t e) l₀ l₁
  have a₀ := flag_valid j.loopless p
  have a₁ := flag_valid j.loopless q
  simp [labels] at a₀ a₁
  exact make_ribbon n ds z a b e i g (by grind) (by grind)

theorem short_patch (s : Step w z v l) (h : (z.r.length == 1) = true) :
    ∃ α δ β γ ε n, z = zip α δ β γ ε n := by
  obtain ⟨vs,_,_,e,_⟩ := s.cut
  cases z with
  | mk r x n =>
    simp only at h e
    unfold sectors at e
    split at e <;> simp_all [zip]

theorem neighborhood (d : Prescribed.PlaneDrawing P w U) (m : Prescribed.Positioned h P R)
    (t : Net w R (put h '' U)) (j : PlanarWeb w) (c : Cyclic o)
    (k : Directed.Compatible o w R (put h '' U)) (ds : Disks) (nb : Collars o)
    (s : Step w z v l) (e : (z.r.length == 1) = true) :
    ∃ R' Q E, (∀ I, showAt I R' = showAt I R) ∧ Curves R' ∧ Uses w R' ∧
      Ports.Neighborhood w R' (put h '' U) z Q E := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := short_patch s e
  obtain ⟨Q,E,_,_,_,r,g⟩ := zip_shape d m t j c k ds nb s
  obtain ⟨R',f,h⟩ := r.ribbon.neighborhood d m t s (strip r d m t s g)
  exact ⟨R',Q,E,f,h⟩

theorem same_order {R' : Sketch} (e : ∀ I, showAt I R' = showAt I R)
    (k : Directed.Compatible o w R V) : Directed.Compatible o w R' V := by
  have eq (i : ℕ) : edge R' i = edge R i := e _
  simpa only [Directed.Compatible,At,triple,eq] using k

open Standard (ClassFormula)
open Standard.Slab

/-- One fixed lift of the boundary, with unrestricted polygonal
reductions after the optional first smoothing. The external surface
inputs have no dependence on the move sequence or the coloring. -/
theorem realization (ds : Triangulation) (s : Separation o)
    (nb : b = true → Cyclic o ∧ Collars o) (d : Prescribed.PlaneDrawing P w U)
    (m : Prescribed.Positioned h P R) (u : Curves R) (v : Uses w R)
    (k : Directed.Compatible o w R (put h '' U)) (j : History w b p) :
    ClassFormula P w p U ∧ ArrowFormula P U w p d.plan d.finite := by
  have t := lift_net d j.start.loopless m (d.drawing m u v)
  have a := compatible d m t j.start.loopless k
  have law := polygon (cuts ds.disks s)
  cases b with
  | false => exact Standard.Slab.realization law d j m u v a (by simp [Initial])
  | true =>
    cases p with
    | nil => cases j
    | cons z p =>
      have step : ∃ v l, Step w z v l ∧ (z.r.length == 1) = true := by
        cases j with
        | fill _ e _ g => exact ⟨_,_,g,e⟩
        | add _ e _ g _ => exact ⟨_,_,g,e⟩
      obtain ⟨_,_,g,e⟩ := step
      obtain ⟨c,n⟩ := nb rfl
      obtain ⟨R',Q,E,f,l,i,r⟩ := neighborhood d m t j.start c k ds.disks n g e
      have m' : Prescribed.Positioned h P R' :=
        ⟨m.pos,m.fits,fun I => (f I).trans (m.matching I)⟩
      apply Standard.Slab.realization law d j m' l i (same_order f a)
      intro _ z' p' y
      cases y
      exact ⟨Q,E,r⟩

theorem plane (ds : Triangulation) (s : Separation o) (c : Cyclic o)
    (nb : Collars o) (d : Prescribed.PlaneDrawing P w U) :
    ∃ h, Prescribed.Positioned h P (Prescribed.raise h P) ∧
      Prescribed.large h '' Prescribed.lens.diagram (put h '' U) = U ∧
      (Directed.Compatible o w (Prescribed.raise h P) (put h '' U) →
        ∀ b p, History w b p →
          ClassFormula P w p U ∧ ArrowFormula P U w p d.plan d.finite) := by
  obtain ⟨h,m,t,_,e,_⟩ := d.prepare_lift
  exact ⟨h,m,e,fun k _ _ j => realization ds s (fun _ => ⟨c,nb⟩) d m t.curves t.uses k j⟩

end Atlas
end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
