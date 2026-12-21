/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellDrawingLift

/-! Each actual vertex has its three labels and each oriented flag
has an incident point. Flags at different vertices have different points. -/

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

def At (R : Sketch) (x : Space) (a : Vertex) := ∀ i, x ∈ edge R i ↔ i ∈ labels a

def Located (w : Web) (R : Sketch) (V : Set Space) :=
  ∃ f : Vertex → Space, (∀ a ∈ w.flatMap flags, f a ∈ V ∧ At R (f a) a) ∧
    ∀ a ∈ w.flatMap flags, ∀ b ∈ w.flatMap flags, f a = f b → b ∈ flags a

structure Net (w : Web) (R : Sketch) (V : Set Space) : Prop extends Drawing w R V where
  positions : Located w R V
  ends : ∀ i ∈ edges w, ∃ x ∈ V, ∃ y ∈ V, Ends V R i x y

theorem labels_at (e : b ∈ flags a) (i : ℕ) : i ∈ labels a ↔ i ∈ labels b := by
  simp [flags] at e
  rcases e with rfl|rfl|rfl <;> simp [labels,turn] <;> tauto

theorem flag_at (e : b ∈ flags a) (f : At R x a) : At R x b :=
  fun i => (f i).trans (labels_at e i)

theorem flagged (m : a ∈ w) : a ∈ w.flatMap flags :=
  List.mem_flatMap.mpr ⟨a,m,by simp [flags]⟩

theorem flag_valid (q : Unlooped w) (m : a ∈ w.flatMap flags) : (labels a).Nodup := by
  obtain ⟨b,h,j⟩ := List.mem_flatMap.mp m
  have d := q b h
  simp [flags] at j
  rcases j with rfl|rfl|rfl <;> simp [labels,turn] at * <;> grind

theorem exact_at (d : Drawing w R V) (m : x ∈ V) (n : (labels a).Nodup)
    (p : ∀ i ∈ labels a, x ∈ edge R i) : At R x a := by
  obtain ⟨b,_,u⟩ := d.vertices _ m
  have s : labels a ⊆ labels b := fun i h => (u i).mp (p i h)
  intro i
  rw [u i]
  simp [labels,List.subset_def] at s n ⊢
  grind

theorem Net.realize (d : Net w R V) (m : a ∈ w.flatMap flags) :
    ∃ x ∈ V, At R x a := by
  obtain ⟨f,h,_⟩ := d.positions
  exact ⟨_,h _ m⟩

theorem Net.embedded (d : Net w R V) : Terminal.Embedded w R V := by
  obtain ⟨f,q,j⟩ := d.positions
  refine ⟨f,?_⟩
  intro a u b v r
  have ne := mt (j a u b v) r
  refine ⟨ne,?_⟩
  intro i s t
  have e : i ∈ edges w := by
    obtain ⟨o,y,h,_⟩ := shown.mp (((q _ u).2 i).mpr s)
    exact (show o.1 = i from h) ▸ d.uses _ y
  obtain ⟨x,_,y,_,p⟩ := d.ends _ e
  have h := p.2 _ (((q _ u).2 i).mpr s) (q _ u).1
  have k := p.2 _ (((q _ v).2 i).mpr t) (q _ v).1
  change Ends V R i (f a) (f b)
  rcases h with h|h <;> rcases k with k|k
  · exact (ne (h.trans k.symm)).elim
  · rw [h,k]; exact p
  · rw [h,k]; exact p.swap
  · exact (ne (h.trans k.symm)).elim

theorem lift_net (d : Prescribed.PlaneDrawing P w U) (j : Unlooped w)
    (m : Prescribed.Positioned h P R) (q : Drawing w R (Prescribed.put h '' U)) :
    Net w R (Prescribed.put h '' U) := by
  refine ⟨q,?_,?_⟩
  · obtain ⟨f,k⟩ := d.verticesAtFlags
    refine ⟨Prescribed.put h ∘ f,?_,?_⟩
    · intro a t
      obtain ⟨l,r,_⟩ := k a t
      have x := mem_image_of_mem (Prescribed.put h) l
      exact ⟨x,exact_at q x (flag_valid j t) (fun i u =>
        (Prescribed.PlaneDrawing.on_edge m (d.subset l)).mpr (r _ u))⟩
    · intro a t b l eq
      by_contra ne
      exact (k _ t).2.2 b l ne (m.fits.inj m.pos (d.subset (k a t).1) (d.subset (k b l).1) eq)
  · intro i l
    obtain ⟨x,a,y,b,s,_⟩ := d.run m i l
    exact ⟨x,a,y,b,s⟩

theorem lift (d : Prescribed.PlaneDrawing P w U) (j : Unlooped w) :
    ∃ h, Prescribed.Positioned h P (Prescribed.raise h P) ∧
      Net w (Prescribed.raise h P) (Prescribed.put h '' U) ∧
      Prescribed.large h '' Prescribed.lens.diagram (Prescribed.put h '' U) = U := by
  obtain ⟨k,m,q,_,t,_⟩ := d.prepare_lift
  exact ⟨k,m,lift_net d j m q,t⟩

def recolor (z : Patch) (a : Vertex) : Vertex :=
  (rep (strands z) a.1,rep (strands z) a.2.1,rep (strands z) a.2.2)

structure CutList (w : Web) (z : Patch) (v : Web) (r : Web) : Prop where
  top : (w.flatMap flags).Perm ((corners z ++ r).flatMap flags)
  away : ∀ u ∈ r, ∀ i ∈ labels u, i ∉ z.r
  lower : v = (r ++ hub z).map (recolor z)

theorem cut_list (s : Step w z v l) : ∃ r, CutList w z v r := by
  obtain ⟨vs,used,r,sec,perm,occ,away,eq⟩ := s.cut
  refine ⟨r,?_,away,(congrArg Prod.fst eq).symm⟩
  apply (perm.flatMap (f:=flags) (g:=flags) (fun _ _ => .refl _)).trans
  rw [corners,sec,Option.getD_some,List.flatMap_append,List.flatMap_append]
  exact (same_flags occ).symm.append_right _

theorem CutList.locate (m : CutList w z v r) (d : Net w R V) (b : x ∈ V) :
    ∃ a ∈ corners z ++ r, At R x a := by
  obtain ⟨a,j,k⟩ := d.vertices x b
  obtain ⟨t,h,p⟩ := List.mem_flatMap.mp (m.top.mem_iff.mp (flagged j))
  exact ⟨t,h,fun i => (k i).trans (labels_at p i).symm⟩

theorem recolor_flag (z : Patch) (e : b ∈ flags a) : recolor z b ∈ flags (recolor z a) := by
  simp [flags] at e
  rcases e with rfl|rfl|rfl <;> simp [flags,turn,recolor]

theorem flags_map (z : Patch) (a : Vertex) : flags (recolor z a) = (flags a).map (recolor z) := rfl

theorem CutList.down (m : CutList w z v r) (a : Vertex) :
    a ∈ v.flatMap flags ↔ ∃ t ∈ (r ++ hub z).flatMap flags, recolor z t = a := by
  rw [m.lower]
  constructor
  · intro h
    obtain ⟨b,u,g⟩ := List.mem_flatMap.mp h
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp u
    rw [flags_map] at g
    obtain ⟨t,e,rfl⟩ := List.mem_map.mp g
    exact ⟨t,List.mem_flatMap.mpr ⟨_,m,e⟩,rfl⟩
  · rintro ⟨t,g,rfl⟩
    obtain ⟨c,p,y⟩ := List.mem_flatMap.mp g
    exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨_,p,rfl⟩,recolor_flag z y⟩

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
