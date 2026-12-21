/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellDivision

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}

/-- The new singular graph is the previous one, the horizontal ridges,
and the radial tracks of the upper vertices. -/
def branch (r : ℝ) (Z M V : Set Space) :=
  Z ∪ level M r ∪ sweep V r (r+1)

def addLevel (Q : Board) (A : Tape) : Tape := ⟨Q::A.cuts,A.base⟩

structure Growth (w v : Web) (z : Patch) (p : Path) (R : Sketch) (Q : Board)
    (A : Tape) (V M W Z : Set Space) (r : ℝ) : Prop where
  surgery : ∃ l, Step w z v l
  drawing : Curves R
  tile : Mosaic w R z Q V M W
  tail : Division v p (push z Q.inner) A W Z r
  trace : TraceLabels p (push z Q.inner) A
  height : (A.cuts.length : ℝ) + 1 = r

theorem level_iff (a : 0 < r) : r • x ∈ level S r ↔ x ∈ S := by
  constructor
  · rintro ⟨y,h,m⟩
    exact smul_right_injective _ a.ne' m ▸ h
  · exact fun h => ⟨_,h,rfl⟩

theorem Sheet.at_top (s : Sheet r S T) (u : size x = 1) :
    r • x ∈ S ↔ x ∈ T := by
  constructor
  · intro h
    exact (level_iff s.pos).mp (s.trace.subset ⟨h,radial u s.pos.le⟩)
  · intro h
    exact (s.trace.symm.subset (level_iff s.pos |>.mpr h)).1

theorem Sheet.level_in (s : Sheet r S T) : level T r ⊆ S :=
  s.trace.symm.subset.trans inter_subset_left

namespace Growth
variable (D : Growth w v z p R Q A V M W Z r)
include D

theorem facts : Features R z Q := D.tile.cut.facts D.surgery.choose_spec D.drawing

theorem panels (I : Ink) : PL.Polyhedral (showAt I Q.panel) ∧ OnSphere (showAt I Q.panel) :=
  Board.displayed I .empty (fun x y => .join x y) D.facts.drawn.faces

theorem fused (h : Respects (z::p) I) : Fused z I :=
  h.merge (List.mem_cons_self ..) D.surgery.choose_spec.labels.2.2.1

theorem attach_eq (h : Respects (z::p) I) :
    region (addLevel Q A) I = attach r (region A I) (showAt I Q.panel) (showAt I R) := by
  have e : Beam.height (A.levels I) = r := by
    simpa [Beam.height,Tape.levels,arrange] using D.height
  change attach (Beam.height (A.levels I)) (region A I) (showAt I Q.panel)
    (showAt I Q.outer) = _
  rw [e,D.facts.boundary I (fun _ => D.fused h)]

theorem surface (h : Respects (z::p) I) :
    Sheet (r+1) (region (addLevel Q A) I) (showAt I R) := by
  rw [D.attach_eq h]
  exact (D.tail.sheet I h.tail).attach (D.panels I).2 (D.panels I).1
    (D.drawing.part I).2 (D.drawing.part I).1

theorem lower_sheet (h : Respects (z::p) I) :
    Sheet r (region A I) (showAt I Q.inner) := by
  rw [relabel z Q.inner (D.fused h)]
  exact D.tail.sheet I h.tail

theorem waist_unit (I : Ink) : OnSphere (showAt I (waist R Q)) := by
  rw [waist,show_join,show_join]
  exact ((D.drawing.part I).2.union (D.panels I).2).union (D.facts.curves.part I).2

theorem middle (h : Respects (z::p) I) (u : size x = 1) :
    r • x ∈ region (addLevel Q A) I ↔ x ∈ showAt I (waist R Q) := by
  have a := D.tail.pos
  rw [D.attach_eq h,attach,mem_union,mem_union,(D.lower_sheet h).at_top u,
    level_iff a,slice (D.drawing.part I).2 a u a,waist,show_join,show_join]
  have k : r ∈ Icc r (r+1) := ⟨le_rfl,by linarith⟩
  simp only [k,and_true,mem_union]
  tauto

theorem outer_side (h : Respects (z::p) I) (u : size x = 1) (a : r < t) (b : t ≤ r+1) :
    t • x ∈ region (addLevel Q A) I ↔ x ∈ showAt I R := by
  have g := D.tail.pos.trans a
  rw [D.attach_eq h,attach,mem_union,slice (D.drawing.part I).2 D.tail.pos u g]
  have e : t ∈ Icc r (r+1) := ⟨a.le,b⟩
  have m := (D.tail.sheet I h.tail).panel (D.panels I).2 (D.panels I).1
  refine ⟨fun v => ?_, fun v => .inr ⟨v,e⟩⟩
  rcases v with v|v
  · have k := (m.range _ v).2
    rw [radial u g.le] at k
    exact (a.not_ge k).elim
  · exact v.1

theorem inner_side (h : Respects (z::p) I) (a : size x < r) :
    x ∈ region (addLevel Q A) I ↔ x ∈ region A I := by
  rw [D.attach_eq h,attach]
  refine ⟨?_,fun m => .inl (.inl m)⟩
  rintro ((k|⟨y,m,rfl⟩)|k)
  · exact k
  · exact (a.ne (radial ((D.panels I).2 _ m) D.tail.pos.le)).elim
  · exact (a.not_ge (bounds (D.drawing.part I).2 D.tail.pos k).1).elim
end Growth

end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
namespace Growth
variable (D : Growth w v z p R Q A V M W Z r)
include D

theorem rim_in : OnSphere V := D.tile.graph.sphere D.drawing

theorem branch_inner (a : size x < r) : x ∈ branch r Z M V ↔ x ∈ Z := by
  refine ⟨?_,fun m => .inl (.inl m)⟩
  rintro ((k|⟨y,m,rfl⟩)|k)
  · exact k
  · exact (a.ne (radial (D.tile.unit _ m) D.tail.pos.le)).elim
  · exact (a.not_ge (bounds D.rim_in D.tail.pos k).1).elim

theorem branch_mid (u : size x = 1) : r • x ∈ branch r Z M V ↔ x ∈ M := by
  rw [branch,mem_union,mem_union,D.tail.rim x u,level_iff D.tail.pos,
    slice D.rim_in D.tail.pos u D.tail.pos]
  exact ⟨fun m => m.elim (fun n => n.elim (fun t => D.tile.lower t) id) (fun n => D.tile.upper n.1),
    fun m => .inl (.inr m)⟩

theorem branch_outer (u : size x = 1) (a : r < t) (b : t ≤ r+1) :
    t • x ∈ branch r Z M V ↔ x ∈ V := by
  have g := D.tail.pos.trans a
  rw [branch,mem_union,slice D.rim_in D.tail.pos u g]
  refine ⟨?_,fun m => .inr ⟨m,a.le,b⟩⟩
  rintro ((k|⟨y,m,e⟩)|k)
  · have d := ((D.tail.sheet _ (total _)).range _ (D.tail.inside k)).2
    rw [radial u g.le] at d
    exact (a.not_ge d).elim
  · exact (a.ne ((contact (D.tile.unit _ m) u D.tail.pos g).mp e).1).elim
  · exact k.1

theorem apart (h : Respects (z::p) I) :
    region (addLevel Q A) I ∩ region (addLevel Q A) (opposite I) ⊆ branch r Z M V := by
  rintro x ⟨k,o⟩
  by_cases e : size x < r
  · exact (D.branch_inner e).mpr (D.tail.apart I h.tail
      ⟨(D.inner_side h e).mp k,(D.inner_side h.opposite e).mp o⟩)
  obtain ⟨y,u,t,ht,rfl⟩ : ∃ y : Space, size y = 1 ∧ ∃ t ∈ Icc r (r+1), t • y = x := by
    rw [D.attach_eq h] at k
    rcases k with ((a|⟨y,m,rfl⟩)|⟨y,m,t,g,rfl⟩)
    · have q := D.tail.sheet I h.tail
      obtain ⟨y,b,rfl⟩ := q.trace.subset ⟨a,((q.range x a).2.antisymm (le_of_not_gt e))⟩
      exact ⟨y,q.rim _ b,r,⟨le_rfl,by linarith⟩,rfl⟩
    · exact ⟨y,(D.panels I).2 _ m,r,⟨le_rfl,by linarith⟩,rfl⟩
    · exact ⟨y,(D.drawing.part I).2 _ m,t,g,rfl⟩
  rcases ht.1.eq_or_lt with eq|lt
  · subst t
    exact (D.branch_mid u).mpr (D.tile.separate I h.head
      ⟨(D.middle h u).mp k,(D.middle h.opposite u).mp o⟩)
  · exact (D.branch_outer u lt ht.2).mpr (D.tile.graph.sep I
      ⟨(D.outer_side h u lt ht.2).mp k,(D.outer_side h.opposite u lt ht.2).mp o⟩)

theorem inside : branch r Z M V ⊆ region (addLevel Q A) all := by
  rintro x ((m|⟨y,k,rfl⟩)|⟨y,k,t,h,rfl⟩)
  · rw [D.attach_eq (total _)]
    exact .inl (.inl (D.tail.inside m))
  · obtain ⟨u,_,b⟩ := D.tile.ridge y k
    exact (D.middle (total _) (D.tile.unit _ k)).mpr
      (seen_iff.mpr ⟨u.1,trivial,b _ (by simp [labels])⟩)
  · obtain ⟨u,_,b⟩ := D.tile.graph.vertices y k
    rw [D.attach_eq (total _)]
    exact .inr ⟨_,seen_iff.mpr ⟨u.1,trivial,b _ (by simp [labels])⟩,t,h,rfl⟩

omit D in
theorem pigment {f : ℕ → ℕ} (v : Tait w f) (m : Triple R w x) (u : k < 3) :
    x ∈ showAt (fun i => f i = k) R := by
  obtain ⟨y,b,l⟩ := m
  have e := v y b
  have g : ∃ i ∈ labels y, f i = k := by
    simp [labels]
    dsimp only at e
    omega
  obtain ⟨i,t,j⟩ := g
  exact seen_iff.mpr ⟨i,j,l i t⟩

theorem tricolor (m : x ∈ branch r Z M V) : Always (z::p) w x (addLevel Q A) := by
  intro f h g k u
  have good := respects_color g k
  have s := D.surgery.choose_spec
  have prop := s.propagate h (g _ (List.mem_cons_self ..))
  rcases m with ((m|⟨y,q,rfl⟩)|⟨y,q,t,i,rfl⟩)
  · rw [D.attach_eq good]
    exact .inl (.inl (D.tail.tricolor _ m f prop.2.2
      (fun _ m => g _ (List.mem_cons_of_mem _ m)) k u))
  · have b : Tait (w ++ corners z ++ seams z) f := by
      obtain ⟨vs,used,rest,e,l,c,_⟩ := s.cut
      rw [corners,e,Option.getD_some]
      intro v i
      rcases List.mem_append.mp i with m|m
      · rcases List.mem_append.mp m with n|n
        · exact h _ n
        · exact occ_tait c (fun y i => h _ (l.mem_iff.mpr (List.mem_append_left _ i))) v n
      · exact prop.1 _ m
    exact (D.middle good (D.tile.unit _ q)).mpr (pigment b (D.tile.ridge y q) u)
  · rw [D.attach_eq good]
    exact .inr ⟨_,pigment h (D.tile.graph.vertices y q) u,t,i,rfl⟩

end Growth

end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
namespace Growth
variable (D : Growth w v z p R Q A V M W Z r)
include D

theorem tail_sub :
    below A Z r ⊆ below (addLevel Q A) (branch r Z M V) (r+1) := by
  rintro x ⟨⟨m,h⟩,l⟩
  change size x < r at l
  exact ⟨⟨(D.inner_side (total _) l).mpr m,mt (D.branch_inner l).mp h⟩,
    l.trans (lt_add_one _)⟩

theorem panel_sub {e : ℕ × Set Space} (m : e ∈ Q.panel) :
    level (e.2 \ M) r ⊆ below (addLevel Q A) (branch r Z M V) (r+1) := by
  rintro _ ⟨x,⟨u,q⟩,rfl⟩
  have b : x ∈ showAt all (waist R Q) := by
    rw [waist,show_join,show_join]
    exact .inl (.inr (shown.mpr ⟨e,m,trivial,u⟩))
  have v := D.waist_unit all x b
  exact ⟨⟨(D.middle (total _) v).mpr b,mt (D.branch_mid v).mp q⟩,
    (radial v D.tail.pos.le).trans_lt (lt_add_one _)⟩

theorem strip_sub (i : ℕ) :
    strip (edge R i \ V) r (r+1) ⊆ below (addLevel Q A) (branch r Z M V) (r+1) := by
  rintro _ ⟨⟨x,t⟩,⟨⟨a,k⟩,b,h⟩,rfl⟩
  have u := (D.drawing.arc _).2 _ a
  exact ⟨⟨(D.outer_side (total _) u b h.le).mpr (sub _ _ a),
    mt (D.branch_outer u b h.le).mp k⟩,(radial u (D.tail.pos.le.trans b.le)).trans_lt h⟩

theorem split_mid (m : Splits (below (addLevel Q A) (branch r Z M V) (r+1)) B C) :
    Splits (showAt all R \ M) ((fun x => r • x) ⁻¹' B) ((fun x => r • x) ⁻¹' C) := by
  have g : ∀ x ∈ showAt all R \ M, r • x ∈ below (addLevel Q A) (branch r Z M V) (r+1) := by
    rintro x ⟨u,k⟩
    have v := (D.drawing.part all).2 _ u
    refine ⟨⟨(D.middle (total _) v).mpr ?_,mt (D.branch_mid v).mp k⟩,
      (radial v D.tail.pos.le).trans_lt (lt_add_one _)⟩
    rw [waist,show_join,show_join]
    exact .inl (.inl u)
  exact ⟨fun _ h => m.1 (g _ h),fun _ h => m.2 _ (g _ h)⟩

omit D in
theorem each_sweep (q : ∀ i, I i → sweep (edge R i) r (r+1) ⊆ B) :
    sweep (showAt I R) r (r+1) ⊆ B := by
  rintro _ ⟨x,u,t,h,rfl⟩
  obtain ⟨i,a,l⟩ := seen_iff.mp u
  exact q _ a ⟨_,l,_,h,rfl⟩

omit D in
theorem sections (b : sweep (showAt I R) r (r+1) ⊆ B)
    (c : sweep (showAt (opposite I) R) r (r+1) ⊆ C) :
    Sides R I ((fun x => r • x) ⁻¹' B) ((fun x => r • x) ⁻¹' C) :=
  ⟨fun x u => b ⟨x,u,r,⟨le_rfl,by linarith⟩,rfl⟩,
   fun x u => c ⟨x,u,r,⟨le_rfl,by linarith⟩,rfl⟩⟩

theorem divide (b : IsClosed B) (c : IsClosed C)
    (m : Splits (below (addLevel Q A) (branch r Z M V) (r+1)) B C) :
    ∃ I, Respects (z::p) I ∧ region (addLevel Q A) I ⊆ B ∧
      region (addLevel Q A) (opposite I) ⊆ C := by
  obtain ⟨J,g,h,j⟩ := D.tail.partition _ _ b c (m.mono D.tail_sub)
  let B' : Set Space := (fun x => r • x) ⁻¹' B
  let C' : Set Space := (fun x => r • x) ⁻¹' C
  have down : Sides (push z Q.inner) J B' C' :=
    ⟨fun x u => h ((D.tail.sheet J g).level_in ⟨_,u,rfl⟩),
      fun x u => j ((D.tail.sheet _ g.opposite).level_in ⟨_,u,rfl⟩)⟩
  let I : Ink := fun i => sweep (edge R i) r (r+1) ⊆ B
  have left : sweep (showAt I R) r (r+1) ⊆ B := each_sweep fun _ v => v
  have right : sweep (showAt (opposite I) R) r (r+1) ⊆ C := by
    apply each_sweep
    intro i v
    exact (((D.tile.graph.arcs i).striped (lt_add_one r)).side b c
      (m.mono (D.strip_sub i))).resolve_left v
  have pan : ∀ e ∈ Q.panel, e.2 ⊆ B' ∨ e.2 ⊆ C' := by
    intro e u
    rcases ((D.tile.faces e u).slice r).side b c (m.mono (D.panel_sub u)) with k|k
    · exact .inl fun _ a => k ⟨_,a,rfl⟩
    · exact .inr fun _ a => k ⟨_,a,rfl⟩
  obtain ⟨q,f,l⟩ := D.tile.incidence.lock (D.split_mid m) (sections left right) down pan
  obtain ⟨s,e⟩ := D.trace J I (fun i u => (l i u).symm) g
  have o := (D.trace _ (opposite I) (fun i u => not_congr (l i u).symm) g.opposite).2
  have lock := q.add s
  refine ⟨I,lock,?_,?_⟩
  · rw [D.attach_eq lock,← e]
    exact union_subset (union_subset h (image_subset_iff.mpr f.1)) left
  · rw [D.attach_eq lock.opposite,← o]
    exact union_subset (union_subset j (image_subset_iff.mpr f.2)) right

theorem division : Division w (z::p) R (addLevel Q A) V (branch r Z M V) (r+1) :=
  ⟨by linarith [D.tail.pos],fun _ h => D.surface h,
    .join (.join D.tail.wires (wire_level D.tile.wires r)) (wire_rays D.tile.graph.finite r),
    D.inside,fun _ h => D.branch_outer h (lt_add_one _) le_rfl,fun _ h => D.apart h,
    fun _ h => D.tricolor h,fun _ _ b c m => D.divide b c m⟩

end Growth

end
end JFlat.Disk.Unbounded.Shell
