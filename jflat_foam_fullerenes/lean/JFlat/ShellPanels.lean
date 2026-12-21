/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellLoop
import JFlat.ShellReduction

/-! Cut the sphere along just the rim. A single test on the outgoing
stub of each corner decides emptiness of a side. An edge that enters
the side forces every edge at both endpoints to enter. Connectivity
of the rotation table then forces a rim edge to enter its own complement. -/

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

open PL.BallMap (size)

def region (R : Sketch) (z : Patch) (x : Space) :=
  connectedComponentIn ({y | size y = 1} \ rim R z) x

def Outside (R : Sketch) (V : Set Space) (z : Patch) (D : Set Space) :=
  ∀ y ∈ V, ∀ a ∈ corners z, At R y a →
    ¬ coneAt (edge R a.2.1) y ⊆ coneAt D y

def Enters (R : Sketch) (z : Patch) (x : Space) (i : ℕ) :=
  (edge R i ∩ region R z x).Nonempty

theorem cone_mono (x : Space) (m : S ⊆ T) : coneAt S x ⊆ coneAt T x := by
  intro v f
  obtain ⟨r,p,u⟩ := test.mp f
  exact test.mpr ⟨r,p,fun t n => m (u t n)⟩

theorem region_point (e : x ∈ {y | size y = 1} \ rim R z)
    (k : y ∈ closure (region R z x)) (m : size y = 1) (n : y ∉ rim R z) :
    y ∈ region R z x := by
  have b : IsPreconnected (insert y (region R z x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset k subset_closure)
  exact b.subset_connectedComponentIn (F := {t | size t = 1} \ rim R z) (mem_insert_of_mem _ (mem_connectedComponentIn e))
    (insert_subset ⟨m,n⟩ (connectedComponentIn_subset _ _)) (mem_insert _ _)

theorem on_rim (h : i ∈ z.r) (k : x ∈ edge R i) : x ∈ rim R z :=
  seen_iff.mpr ⟨_,h,k⟩

theorem avoids (b : Enters R z x i) : i ∉ z.r := by
  obtain ⟨y,u,v⟩ := b
  exact fun e => (connectedComponentIn_subset _ _ v).2 (on_rim e u)

theorem entire (d : Net w R V) (b : Enters R z x i) :
    edge R i ⊆ closure (region R z x) := by
  have n := avoids b
  obtain ⟨y,m,k⟩ := b
  have f := d.toDrawing.strands.arcs i
  have h := f.connected.subset_closure
    (s := edge R i \ V) (t := insert y (edge R i \ V))
    (subset_insert _ _) (insert_subset (f.dense m) subset_closure)
  have g : edge R i \ V ⊆ {y | size y = 1} \ rim R z := by
    rintro u ⟨p,q⟩
    refine ⟨(d.curves.arc i).2 u p,?_⟩
    intro e
    obtain ⟨j,a,t⟩ := seen_iff.mp e
    exact n ((d.toDrawing.strands.crossing i j ⟨_,q,p,t⟩).symm ▸ a)
  refine f.dense.trans (closure_mono ?_)
  unfold region at k ⊢
  rw [connectedComponentIn_eq k]
  exact (subset_insert _ _).trans (h.subset_connectedComponentIn (mem_insert _ _)
    (insert_subset (connectedComponentIn_subset _ _ k) g))

theorem rim_vertex (s : Step w z v l) (d : Net w R V)
    (e : y ∈ V) (u : y ∈ rim R z) : ∃ a ∈ corners z, At R y a := by
  obtain ⟨r,p⟩ := cut_list s
  obtain ⟨a,m,f⟩ := p.locate d e
  rcases List.mem_append.mp m with h|h
  · exact ⟨a,h,f⟩
  · obtain ⟨i,b,k⟩ := seen_iff.mp u
    exact (p.away _ h _ ((f _).mp k) b).elim

theorem reaches_vertex (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (o : Outside R V z (closure (region R z x)))
    (b : Enters R z x i) (e : y ∈ V) (u : y ∈ edge R i) : y ∈ region R z x := by
  have p := entire d b
  have f : x ∈ {a | size a = 1} \ rim R z := connectedComponentIn_nonempty_iff.mp
    ⟨b.choose,b.choose_spec.2⟩
  refine region_point f (p u) ((d.curves.arc i).2 y u) ?_
  intro k
  obtain ⟨a,g,t⟩ := rim_vertex s d e k
  obtain ⟨l₁,l₂,_⟩ := (corner_labels g).resolve_right h
  have n := avoids b
  have q := (t i).mp u
  have r : i = a.2.1 := by simp [labels] at q; grind
  subst i
  exact o y e a g t (cone_mono y p)

theorem next_arrival (e : Rotation.next w a = some b) :
    b ∈ w.flatMap flags ∧ b.1 = a.2.2 := by
  unfold Rotation.next at e
  split at e
  · rename_i c h
    have q := Option.some.inj e
    subst c
    have t : b ∈ Rotation.cross w a := by rw [h]; simp
    have m : b ∈ arrivals w a.2.2 := List.erase_subset t
    simpa [arrivals] using m
  · contradiction

theorem no_entry (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (p : PlanarWeb w) (o : Outside R V z (closure (region R z x))) :
    ∀ i, ¬ Enters R z x i := by
  intro i b
  have spread {a : Vertex} (g : a ∈ w.flatMap flags) {k : ℕ}
      (m : k ∈ labels a) (n : Enters R z x k) : ∀ j ∈ labels a, Enters R z x j := by
    obtain ⟨y,t,f⟩ := d.realize g
    have q := reaches_vertex s h d o n t ((f _).mpr m)
    exact fun j e => ⟨y,(f _).mpr e,q⟩
  obtain ⟨a,u,m⟩ := edge_iff.mp (active d.toDrawing b.choose_spec.1)
  have first := flagged u
  have all (t) (e : t ∈ w.flatMap flags) :
      t ∈ w.flatMap flags ∧ ∀ j ∈ labels t, Enters R z x j := by
    have r := p.choose_spec.connected a first t e
    clear e
    induction r with
    | refl => exact ⟨first,spread first m b⟩
    | @tail c t _ f ih =>
      rcases f with rfl|q
      · obtain ⟨j,k,v⟩ := List.mem_flatMap.mp ih.1
        have t : turn c ∈ flags c := by simp [flags]
        exact ⟨List.mem_flatMap.mpr ⟨_,k,(cyclic_iff v).mp t⟩,
          fun j z => ih.2 _ ((labels_at t _).mpr z)⟩
      · obtain ⟨n,t₁⟩ := next_arrival q
        exact ⟨n,spread n (show t.1 ∈ labels t by simp [labels])
          (t₁.symm ▸ ih.2 c.2.2 (by simp [labels]))⟩
  obtain ⟨a,k⟩ := List.exists_mem_of_ne_nil _ (corners_list s h).2.2
  exact avoids ((all a (Rotation.occurs s k)).2 a.1 (by simp [labels]))
    ((corner_labels k).resolve_right h).1

theorem whole_face (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (p : PlanarWeb w) (o : Outside R V z (closure (region R z x)))
    (e : x ∈ {y | size y = 1} \ rim R z) :
    openFace R x = region R z x := by
  apply Set.Subset.antisymm
  · refine connectedComponentIn_mono _ (sdiff_subset_sdiff Subset.rfl ?_)
    intro y k
    obtain ⟨i,_,u⟩ := seen_iff.mp k
    exact seen_iff.mpr ⟨i,trivial,u⟩
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn e)
    intro y m
    refine ⟨(connectedComponentIn_subset _ _ m).1,?_⟩
    intro j
    obtain ⟨i,_,t⟩ := seen_iff.mp j
    exact no_entry s h d p o i ⟨y,t,m⟩

theorem empty_side (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (p : PlanarWeb w) (e : x ∈ {y | size y = 1} \ rim R z)
    (f : FlatPanel (closure (region R z x))) (k : rim R z ⊆ closure (region R z x))
    (o : Outside R V z (closure (region R z x))) : EmptySector R V z x := by
  have r := whole_face s h d p o e
  constructor
  · rwa [r]
  · rw [r]
    exact fun _ m _ t => k (on_rim m t)
  · rw [r]
    intro y n i t
    have u : y ∈ rim R z := by
      by_contra b
      exact no_entry s h d p o i ⟨y,t,region_point e n (f.unit y n) b⟩
    by_cases j : y ∈ V
    · exact .inr (rim_vertex s d j u)
    · obtain ⟨a,g,v⟩ := seen_iff.mp u
      have z₀ := d.toDrawing.strands.crossing i a ⟨_,j,t,v⟩
      exact .inl ⟨j,z₀.symm ▸ g⟩

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice

/-! Computing the local horizontal traces of a cut. Only the selected
face and the original wires occur in the coordinates. The incoming
set on the new drawing is determined by filtering the old rays. -/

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

open Filter
variable {I : Ink} {q : Beam} {s : Site} {u₀ : Space}

def keep (z : Patch) (i : ℕ) := i ∉ z.r ∨ i ∈ (rails z).map Prod.fst

theorem kept (z : Patch) (i : ℕ) : keep z i ↔ ∃ k, Goes z i k := by
  constructor
  · rintro (h|m)
    · exact ⟨_,.inl ⟨h,rfl⟩⟩
    · obtain ⟨p,n,rfl⟩ := List.mem_map.mp m
      exact ⟨_,.inr ⟨p,n,rfl,rfl⟩⟩
  · rintro ⟨k,h|⟨p,m,rfl,_⟩⟩
    · exact .inl h.1
    · exact .inr (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem board_read (t : PolygonData z) (R : Sketch) (D : Set Space) :
    (removeRim R z D).read all = ⟨showAt all R, showAt (keep z) R, D⟩ := by
  rw [t.board]
  apply show ∀ a b : Beam, a.outer = b.outer → a.inner = b.inner →
    a.panel = b.panel → a = b from by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp; tauto
  · exact by_tags _ _ _
  · dsimp only [Board.read,planarBoard]
    ext x
    rw [show_join,mem_union,seen_iff (I:=keep z)]
    constructor
    · rintro (h|h)
      · obtain ⟨j,k,_,f⟩ := shown.mp h
        obtain ⟨p,m,rfl⟩ := List.mem_map.mp k
        exact ⟨_,.inr (List.mem_map.mpr ⟨_,m,rfl⟩),f⟩
      · obtain ⟨j,k,_,f⟩ := shown.mp h
        obtain ⟨m,g⟩ := List.mem_filter.mp k
        exact ⟨_,.inl (of_decide_eq_true g),edge_in m rfl f⟩
    · rintro ⟨i,n|m,h⟩
      · right
        rw [← untouched (R:=R) n] at h
        exact seen_iff.mpr ⟨_,trivial,h⟩
      · obtain ⟨p,k,rfl⟩ := List.mem_map.mp m
        exact .inl (shown.mpr ⟨_,List.mem_map.mpr ⟨p,k,rfl⟩,trivial,h⟩)
  · simp [Board.read,planarBoard,showAt,lit (by trivial : all (lidLabel z))]

theorem absent (h : PL.Polyhedral S) (e : x ∉ S) : coneAt S x = ∅ := by
  rw [← no_cone x]
  apply same_near
  filter_upwards [(PL.Cone.uniform h 0).1.isClosed.isOpen_compl.mem_nhds e] with y m
  exact iff_of_false m id

theorem trace_cone (d : Drawing w R V) (I : Ink) (x : Space) (u : Space) :
    u ∈ coneAt (showAt I R) x ↔
    ∃ i, I i ∧ x ∈ edge R i ∧ u ∈ coneAt (edge R i) x := by
  have h (T : Sketch) (m : Curves T) :
      u ∈ coneAt (showAt I T) x → ∃ e ∈ T, I e.1 ∧ u ∈ coneAt e.2 x := by
    induction T with
    | nil => simp [showAt,no_cone]
    | cons e t ih =>
      intro j
      have a := m.tail
      have y := ih a
      rw [showAt] at j
      by_cases b : I e.1
      · rw [lit b,cone_union m.head.1.poly (a.part I).1.poly] at j
        rcases j with j|j
        · exact ⟨_,List.mem_cons_self ..,b,j⟩
        · obtain ⟨f,g,k⟩ := y j
          exact ⟨_,List.mem_cons_of_mem _ g,k⟩
      · rw [dark b,empty_union] at j
        obtain ⟨f,g,k⟩ := y j
        exact ⟨_,List.mem_cons_of_mem _ g,k⟩
  constructor
  · intro e
    obtain ⟨a,j,k,p⟩ := h R d.curves e
    refine ⟨a.1,k,?_,cone_mono _ (edge_in j rfl) p⟩
    by_contra ne
    rw [absent (d.curves a j).1.poly (fun t => ne (edge_in j rfl t))] at p
    exact p
  · rintro ⟨i,g,_,t⟩
    exact cone_mono _ (fun _ y => seen_iff.mpr ⟨_,g,y⟩) t

theorem eq_cones (d : Drawing w R V) {J : Ink}
    (e : ∀ i, x ∈ edge R i → (I i ↔ J i)) :
    coneAt (showAt I R) x = coneAt (showAt J R) x := by
  ext v
  rw [trace_cone d,trace_cone d]
  exact ⟨fun ⟨i,j,a,l⟩ => ⟨_,(e i a).mp j,a,l⟩,fun ⟨i,j,a,l⟩ => ⟨_,(e i a).mpr j,a,l⟩⟩

theorem no_wires (d : Drawing w R V) (e : ∀ i, x ∈ edge R i → ¬ I i) :
    coneAt (showAt I R) x = ∅ := by
  apply absent (d.curves.part I).1.poly
  intro k
  obtain ⟨i,j,u⟩ := seen_iff.mp k
  exact e i u j

theorem copy_rows {T : Beam} (r : Rows x q s)
    (a : coneAt T.outer x = coneAt q.outer x)
    (b : coneAt T.inner x = coneAt q.inner x)
    (c : coneAt T.panel x = coneAt q.panel x) : Nonempty (Rows x T s) := by
  refine ⟨⟨r.f,r.back,r.cont,r.inv,r.radial,?_,by rw [b,r.low],by rw [c,r.face],
    by rw [a,r.high]⟩⟩
  intro v p
  apply r.left
  rwa [localRows,b,c,a] at p

theorem copy_ridge (r : Rows x ⟨S,∅,D⟩ .upperCap)
    (a : coneAt q.outer x = coneAt S x) (b : coneAt q.inner x = coneAt S x)
    (c : q.panel = D) : Nonempty (Rows x q .ridge) := by
  have e : r.f '' coneAt S x = legs [0,1] := r.high
  refine ⟨⟨r.f,r.back,r.cont,r.inv,r.radial,?_,by rw [b]; exact e,?_,by rw [a]; exact e⟩⟩
  · intro v p
    apply r.left
    simp only [localRows,a,b,c,no_cone,empty_union,mem_union] at p ⊢
    tauto
  · rw [c]; exact r.face

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice

/-! Three rays and one sector in the original drawing. The same
coordinates decide which side is outside, and give both the ordinary
two-ray smoothing and the trivalent hub. -/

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

/-- The two orders only change which rim ray is numbered first. -/
def Sides (a : Vertex) (i j : ℕ) :=
  (i = a.1 ∧ j = a.2.2) ∨ (i = a.2.2 ∧ j = a.1)

structure Angle (A B C F : Set Space) where
  f : Space → Space
  back : Space → Space
  cont : Continuous f
  inv : Continuous back
  radial : ∀ v : Space, ∀ t : ℝ, 0 ≤ t → f (t • v) = t • f v
  left : ∀ v ∈ (A ∪ B ∪ C) ∪ F, back (f v) = v
  stem : f '' A = legs [0]
  first : f '' B = legs [1]
  last : f '' C = legs [2]
  face : f '' F = angles [(1,2)]

def Corners (R : Sketch) (V : Set Space) (z : Patch) (D : Set Space) :=
  ∀ x ∈ V, ∀ a ∈ corners z, At R x a → ∀ i j, Sides a i j →
    Nonempty (Angle (coneAt (edge R a.2.1) x) (coneAt (edge R i) x)
      (coneAt (edge R j) x) (coneAt D x))

theorem Corners.outside (c : Corners R V z D) : Outside R V z D := by
  intro x m a h t sub
  obtain ⟨g⟩ := c x m a h t _ _ (.inl ⟨rfl,rfl⟩)
  have f := image_mono (f:=g.f) sub
  rw [g.stem,g.face] at f
  have p : spoke 0 ∈ legs [0] := ⟨0,by simp,1,zero_le_one,by simp⟩
  obtain ⟨e,r,u,v,_,_,j⟩ := f p
  cases List.mem_singleton.mp r
  simpa [spoke] using congrArg Prod.fst j

theorem legs_append (a b : List ℕ) : legs (a ++ b) = legs a ∪ legs b := by
  ext v
  simp only [legs,List.mem_append,mem_union,mem_ofPred_eq]
  grind

theorem Angle.rows {A B C F : Set Space} (g : Angle A B C F)
    (q : Beam) (x : Space) (k : Prop) [Decidable k]
    (a : coneAt q.outer x = A ∪ B ∪ C)
    (b : coneAt q.inner x = if k then A ∪ B ∪ C else A ∪ B)
    (u : coneAt q.panel x = F) :
    Nonempty (Rows x q (if k then .hub else .side)) := by
  have l₁ : g.f '' (A ∪ B) = legs [0,1] := by
    rw [image_union,g.stem,g.first,← legs_append]; rfl
  have l₂ : g.f '' (A ∪ B ∪ C) = legs [0,1,2] := by
    rw [image_union,l₁,g.last,← legs_append]; rfl
  refine ⟨⟨g.f,g.back,g.cont,g.inv,g.radial,?_,?_,?_,?_⟩⟩
  · intro v m
    apply g.left
    simp only [localRows,b,a,u] at m
    split at m <;> simp only [mem_union] at m ⊢ <;> tauto
  · rw [b]
    split_ifs <;> first | exact l₂ | exact l₁
  · rw [u]
    split_ifs <;> exact g.face
  · rw [a]
    split_ifs <;> exact l₂

theorem choose_side (s : Step w z v l) (h : z.r.length ≠ 1) (e : a ∈ corners z) :
    ∃ i j, Sides a i j ∧ keep z i := by
  suffices keep z a.1 ∨ keep z a.2.2 by
    rcases this with y|y
    · exact ⟨_,_,.inl ⟨rfl,rfl⟩,y⟩
    · exact ⟨_,_,.inr ⟨rfl,rfl⟩,y⟩
  obtain ⟨u,_,_,m,_⟩ := s.cut
  unfold sectors at m
  split at m <;> simp_all [corners,sectors,keep,rails] <;> grind

theorem Sides.labels_iff (o : Sides a i j) (n : ℕ) :
    n ∈ labels a ↔ n = a.2.1 ∨ n = i ∨ n = j := by
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [labels] <;> tauto

theorem angle_trace (d : Net w R V) (m : At R x a) (o : Sides a i j)
    {I : Ink} (b : I a.2.1) (y : I i) :
    coneAt (showAt I R) x =
      if I j then coneAt (edge R a.2.1) x ∪ coneAt (edge R i) x ∪ coneAt (edge R j) x
      else coneAt (edge R a.2.1) x ∪ coneAt (edge R i) x := by
  ext v
  rw [trace_cone d.toDrawing]
  have e (n) := (m n).trans (o.labels_iff n)
  split <;> simp only [mem_union] <;> grind

theorem corner_rows (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (c : Corners R V z D) (u : x ∈ V) (e : a ∈ corners z)
    (m : At R x a) (o : Sides a i j) (k : keep z i) :
    Nonempty (Rows x ⟨showAt all R,showAt (keep z) R,D⟩
      (if keep z j then .hub else .side)) := by
  obtain ⟨f⟩ := c _ u _ e m _ _ o
  have t : keep z a.2.1 := .inl (s.apart _ ((corner_labels e).resolve_right h).2.2)
  refine f.rows _ _ (keep z j) ?_ (angle_trace d m o t k) rfl
  simpa [all] using angle_trace d m o (I:=all) trivial trivial

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice

/-! A lower vertex is trivalent exactly when all three of its old
directions survive. This includes the triangle hub and also applies
with the empty web as target. -/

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

theorem all_directions (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (u : Unlooped w) (q : Unlooped v) (e : x ∈ V)
    (m : At R x a) (f : a ∈ corners z) (D : Set Space) :
    x ∈ vertices R V z D ↔ ∀ i ∈ labels a, keep z i := by
  obtain ⟨r,y⟩ := cut_list s
  have p := polygon_data s h
  have n := flag_valid u (Rotation.occurs s f)
  rcases classify s h y q (List.mem_append_left _ f) with b|⟨t,j,k⟩
  · refine iff_of_false (bypass d.toDrawing p m b D) ?_
    intro g
    obtain ⟨i,j,k,_,b⟩ := b
    have r (o) (l : o ∈ labels a) : o = i ∨ o = j := by
      obtain ⟨k₀,t⟩ := (kept z o).mp (g o l)
      exact ((b o k₀).mp ⟨l,t⟩).1
    simp [labels] at n r
    grind
  · have t₀ : recolor z t ∈ v := by rw [y.lower]; exact List.mem_map.mpr ⟨_,j,rfl⟩
    have l := q _ t₀
    refine iff_of_true (remains d.toDrawing p m e k l D).1 ?_
    let b := recolor z t
    have f₀ (o) (a₀ : o ∈ labels b) := (k.1 o).mpr a₀
    obtain ⟨i,g₁⟩ := f₀ b.1 (by simp [labels])
    obtain ⟨j,g₂⟩ := f₀ b.2.1 (by simp [labels])
    obtain ⟨r,g₃⟩ := f₀ b.2.2 (by simp [labels])
    have d₁ : i ≠ j := by
      rintro rfl
      have z₀ : b.1 = b.2.1 := dest s p g₁.2 g₂.2
      change (labels b).Nodup at l
      simp [labels,z₀] at l
    have d₂ : i ≠ r := by
      rintro rfl
      have z₀ : b.1 = b.2.2 := dest s p g₁.2 g₃.2
      change (labels b).Nodup at l
      simp [labels,z₀] at l
    have d₃ : j ≠ r := by
      rintro rfl
      have z₀ : b.2.1 = b.2.2 := dest s p g₂.2 g₃.2
      change (labels b).Nodup at l
      simp [labels,z₀] at l
    intro o v
    have cover : o = i ∨ o = j ∨ o = r := by
      have h₁ := g₁.1
      have h₂ := g₂.1
      have h₃ := g₃.1
      simp [labels] at v h₁ h₂ h₃
      grind
    rw [kept]
    rcases cover with rfl|rfl|rfl
    · exact ⟨_,g₁.2⟩
    · exact ⟨_,g₂.2⟩
    · exact ⟨_,g₃.2⟩

theorem corner_degree (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (u : Unlooped w) (q : Unlooped v) (e : x ∈ V)
    (m : At R x a) (f : a ∈ corners z) (o : Sides a i j) (k : keep z i)
    (D : Set Space) : x ∈ vertices R V z D ↔ keep z j := by
  rw [all_directions s h d u q e m f D]
  have g : keep z a.2.1 := .inl (s.apart _ ((corner_labels f).resolve_right h).2.2)
  simp only [o.labels_iff]
  grind

theorem off_degree (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (q : Unlooped v) (e : x ∉ rim R z) (D : Set Space) :
    x ∈ vertices R V z D ↔ x ∈ V := by
  refine ⟨fun g => g.1,?_⟩
  intro t
  obtain ⟨r,y⟩ := cut_list s
  obtain ⟨a,u,m⟩ := y.locate d t
  rcases List.mem_append.mp u with f|f
  · exact (e (on_rim ((corner_labels f).resolve_right h).1 ((m _).mpr (by simp [labels])))).elim
  · have p := polygon_data s h
    have k := keeps_outside y p q f
    have j : recolor z a ∈ v := by
      rw [y.lower]
      exact List.mem_map.mpr ⟨a,List.mem_append_left _ f,rfl⟩
    exact (remains d.toDrawing p m t k (q _ j) D).1

def wallSite (V : Set Space) (x : Space) : Site := if x ∈ V then .vertex else .edge

def Wall (S V : Set Space) :=
  ∀ x ∈ S, Nonempty (Rows x ⟨S,S,∅⟩ (wallSite V x))

def Local (R : Sketch) (V : Set Space) (z : Patch) (D : Set Space) (x : Space) :=
  ∃ s : Site, Nonempty (Rows x ⟨showAt all R,showAt (keep z) R,D⟩ s) ∧
    (s.kind = .regular ↔ x ∉ railing R z V) ∧
    (s.star.upper.length = 3 ↔ x ∈ V) ∧ (s.star.lower.length = 3 ↔ x ∈ vertices R V z D)

theorem vertex_case (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (u : Unlooped w) (q : Unlooped v)
    (c : Corners R V z D) (e : x ∈ V) (t : x ∈ rim R z) :
    Local R V z D x := by
  obtain ⟨a,f,m⟩ := rim_vertex s d e t
  obtain ⟨i,j,o,k⟩ := choose_side s h f
  have y := corner_degree s h d u q e m f o k D
  refine ⟨_,corner_rows s h d c e f m o k,?_⟩
  rw [y]
  split_ifs <;> simp_all only [Site.star,Site.kind,railing,mem_union,List.length_cons,
    List.length_nil,Nat.reduceAdd,true_or,not_true_eq_false,reduceCtorEq] <;> grind

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice

/-! Compute all rows on the cut from a single side of its rim.
The geometric data on the side never refer to a lower graph,
to any future reduction, or to a three-dimensional foam. -/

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

open PL.BallMap (size)

structure DiskSide (R : Sketch) (V : Set Space) (z : Patch) (x : Space) : Prop where
  sample : x ∈ {t | size t = 1} \ rim R z
  panel : FlatPanel (closure (region R z x))
  boundary : rim R z ⊆ closure (region R z x)
  inside : ∀ y ∈ closure (region R z x), y ∉ rim R z →
    Nonempty (Rows y ⟨∅,∅,closure (region R z x)⟩ .sheet)
  edge : ∀ y ∈ rim R z, y ∉ V →
    Nonempty (Rows y ⟨rim R z,∅,closure (region R z x)⟩ .upperCap)
  corners : Corners R V z (closure (region R z x))

theorem regular_case (d : Net w R V) (m : x ∈ rim R z) (n : x ∉ V)
    (r : Rows x ⟨rim R z,∅,D⟩ .upperCap) :
    Local R V z D x := by
  obtain ⟨i,j,g⟩ := seen_iff.mp m
  have uniq (a) (o : x ∈ edge R a) := d.toDrawing.strands.crossing a i ⟨_,n,o,g⟩
  have t : coneAt (showAt all R) x = coneAt (rim R z) x := by
    apply eq_cones d.toDrawing
    intro a h
    rw [uniq a h]
    exact iff_of_true trivial j
  have a : x ∉ vertices R V z D := fun f => n f.1
  by_cases y : keep z i
  · have k : x ∈ railing R z V :=
      .inr (seen_iff.mpr ⟨i,y.resolve_left (fun v => v j),g⟩)
    have b : coneAt (showAt (keep z) R) x = coneAt (rim R z) x := by
      apply eq_cones d.toDrawing
      intro o p
      rw [uniq o p]
      exact iff_of_true y j
    exact ⟨.ridge,copy_ridge r t b rfl,by simp [Site.kind,k],
      by simp [Site.star,n],by simp [Site.star,a]⟩
  · have k : x ∉ railing R z V := by
      intro h
      obtain ⟨o,p,q⟩ := seen_iff.mp (h.resolve_left n)
      exact y (.inr (uniq o q ▸ p))
    have b : coneAt (showAt (keep z) R) x = coneAt ∅ x := by
      rw [no_cone]
      exact no_wires d.toDrawing (fun o p => by rw [uniq o p]; exact y)
    exact ⟨.upperCap,copy_rows r t b rfl,by simp [Site.kind,k],
      by simp [Site.star,n],by simp [Site.star,a]⟩

theorem off_rail (p : PolygonData z) (m : x ∉ rim R z) :
    x ∈ railing R z V ↔ x ∈ V := by
  refine ⟨fun v => v.resolve_right ?_,fun h => .inl h⟩
  intro e
  obtain ⟨i,g,f⟩ := seen_iff.mp e
  obtain ⟨j,b,rfl⟩ := List.mem_map.mp g
  exact m (on_rim (p.rim _ b).1 f)

theorem inside_case (p : PolygonData z) (d : Net w R V)
    (e : x ∉ rim R z) (n : x ∉ showAt all R)
    (r : Rows x ⟨∅,∅,D⟩ .sheet) : Local R V z D x := by
  have no (i) (m : x ∈ edge R i) := n (seen_iff.mpr ⟨i,trivial,m⟩)
  have k : x ∉ V := fun h => n (rail_in d.toDrawing z (.inl h))
  have a : x ∉ vertices R V z D := fun m => k m.1
  have t (I : Ink) : coneAt (showAt I R) x = coneAt ∅ x := by
    rw [no_cone]
    exact no_wires d.toDrawing (fun i u => (no i u).elim)
  exact ⟨.sheet,copy_rows r (t _) (t _) rfl,by simp [Site.kind,off_rail p e,k],
    by simp [Site.star,k],by simp [Site.star,a]⟩

theorem outside_case (s : Step w z v l) (h : z.r.length ≠ 1)
    (d : Net w R V) (q : Unlooped v) (g : FlatPanel D)
    (t : x ∈ showAt all R) (e : x ∉ rim R z) (u : x ∉ D)
    (f : Wall (showAt all R) V) : Local R V z D x := by
  obtain ⟨r⟩ := f _ t
  have b : coneAt (showAt (keep z) R) x = coneAt (showAt all R) x := by
    apply eq_cones d.toDrawing
    exact fun i m => iff_of_true (.inl (fun k => e (on_rim k m))) trivial
  have p : coneAt D x = coneAt ∅ x := by rw [no_cone,absent g.flat u]
  refine ⟨_,copy_rows r rfl b p,?_⟩
  rw [off_rail (polygon_data s h) e,off_degree s h d q e]
  by_cases m : x ∈ V <;> simp [wallSite,m,Site.star,Site.kind]

theorem DiskSide.empty (a : DiskSide R V z x) (s : Step w z v l)
    (h : z.r.length ≠ 1) (d : Net w R V) (p : PlanarWeb w) : EmptySector R V z x :=
  empty_side s h d p a.sample a.panel a.boundary a.corners.outside

theorem DiskSide.rows (a : DiskSide R V z x) (s : Step w z v l)
    (h : z.r.length ≠ 1) (d : Net w R V) (p : PlanarWeb w)
    (q : Unlooped v) (f : Wall (showAt all R) V)
    (e : y ∈ showAt (keep z) R ∪ closure (region R z x) ∪ showAt all R) :
    Local R V z (closure (region R z x)) y := by
  by_cases b : y ∈ rim R z
  · by_cases t : y ∈ V
    · exact vertex_case s h d p.loopless q a.corners t b
    · exact regular_case d b t (a.edge _ b t).some
  · by_cases k : y ∈ closure (region R z x)
    · apply inside_case (polygon_data s h) d b _ (a.inside y k b).some
      intro m
      obtain ⟨i,_,n⟩ := seen_iff.mp m
      exact no_entry s h d p a.corners.outside i ⟨y,n,region_point a.sample k (a.panel.unit _ k) b⟩
    · apply outside_case s h d q a.panel _ b k f
      rcases e with (e|e)|e
      · obtain ⟨j,_,t⟩ := seen_iff.mp e
        exact seen_iff.mpr ⟨_,trivial,t⟩
      · contradiction
      · exact e

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice

/-! Propagation along the entire path. The only geometric choice
for a polygon is a side of an embedded Jordan curve on the original
sphere with its planar coordinates. -/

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

variable {p : Path} {b₀ : Bool} {w₀ : Web} {R₀ : Sketch} {V₀ : Set Space}

theorem wall (e : Upright S V) : Wall S V := by
  intro x m
  obtain ⟨u,⟨d⟩,n⟩ := e _ m
  have h : u.star.sectors = [] := by
    have a : angles u.star.sectors = ∅ := by
      rw [← d.face]
      simp [no_cone]
    by_contra t
    obtain ⟨i,f⟩ := List.exists_mem_of_ne_nil _ t
    have g : (0:Space) ∈ angles u.star.sectors := ⟨i,f,0,0,le_rfl,le_rfl,by simp⟩
    rw [a] at g
    exact g
  have b : u = wallSite V x := by
    cases u <;> simp [Site.star,Site.kind] at h n <;> simp [wallSite,n]
  exact b ▸ Nonempty.intro d

theorem DiskSide.propagate (a : DiskSide R V z x) (s : Step w z v l)
    (h : z.r.length ≠ 1) (d : Net w R V) (p : PlanarWeb w)
    (q : Unlooped v) (f : Wall (showAt all R) V) :
    Wall (showAt all (lower R z (closure (region R z x))))
      (vertices R V z (closure (region R z x))) := by
  have g : showAt all (lower R z (closure (region R z x))) = showAt (keep z) R := by
    rw [lower,← relabel _ _ (plain z)]
    exact congrArg Beam.inner (board_read (polygon_data s h) R _)
  rw [g]
  apply wall
  intro y t
  obtain ⟨_,⟨r⟩,_,_,k⟩ := a.rows s h d p q f (.inl (.inl t))
  exact r.wall true rfl t k

theorem DiskSide.sectors (a : DiskSide R V z x) (s : Step w z v l)
    (h : z.r.length ≠ 1) (d : Net w R V) (p : PlanarWeb w)
    (q : Unlooped v) (f : Wall (showAt all R) V) (last : l ≠ [] → v = []) :
    SectorData (removeRim R z (closure (openFace R x))) V (ridges R V z) (!l.isEmpty) := by
  rw [whole_face s h d p a.corners.outside a.sample,ridges,ite_eq_right h]
  simp only [SectorData,board_read (polygon_data s h)]
  intro y e
  obtain ⟨t,r,i,j,k⟩ := a.rows s h d p q f e
  refine ⟨t,r,i,j,?_⟩
  intro b e₀
  obtain ⟨u,m,_⟩ := vertex_labels s h d q (k.mp e₀)
  rw [last (by rintro rfl; simp at b)] at m
  contradiction

/-- Only tests on simple Jordan curves in subgraphs of the initial
drawing. No assumption on intermediate net validity or lifting of
isotopies is needed. -/
def SidesAvailable (w₀ : Web) (R₀ : Sketch) (V₀ : Set Space) :=
  ∀ {w R V z v l}, Inherited w₀ R₀ V₀ w R V → showAt all R ⊆ showAt all R₀ →
    Net w R V → PlanarWeb w → Step w z v l → z.r.length ≠ 1 →
    Wires (rim R z) → OnSphere (rim R z) → Terminal.Loop (rim R z) →
    ∃ x, DiskSide R V z x

theorem lower_subset (s : Step w z v l) (h : z.r.length ≠ 1) (R : Sketch) (D : Set Space) :
    showAt all (lower R z D) ⊆ showAt all R := by
  have k : showAt all (lower R z D) = showAt (keep z) R := by
    rw [lower,← relabel _ _ (plain z)]
    exact congrArg Beam.inner (board_read (polygon_data s h) R D)
  rw [k]
  intro x m
  obtain ⟨i,_,t⟩ := seen_iff.mp m
  exact seen_iff.mpr ⟨_,trivial,t⟩

theorem SidesAvailable.pick (f : SidesAvailable w₀ R₀ V₀)
    (r : Inherited w₀ R₀ V₀ w R V) (sub : showAt all R ⊆ showAt all R₀)
    (d : Net w R V) (a : PlanarWeb w) (s : Step w z v l) (h : z.r.length ≠ 1) :
    ∃ x, DiskSide R V z x := by
  obtain ⟨g,k⟩ := d.curves.part (fun i => i ∈ z.r)
  exact f r sub d a s h g k (rim_loop s h d)

theorem SidesAvailable.path (f : SidesAvailable w₀ R₀ V₀)
    (j : History w b₀ p) (nz : b₀ = false) (d : Net w R V)
    (r : Inherited w₀ R₀ V₀ w R V) (sub : showAt all R ⊆ showAt all R₀)
    (g : Wall (showAt all R) V) : Framed w b₀ p R V := by
  induction j generalizing R V with
  | @fill w z b a k n s =>
    have h : z.r.length ≠ 1 := by simpa using k.trans nz
    obtain ⟨x,m⟩ := f.pick r sub d a s h
    have e := m.sectors s h d a (by simp [Unlooped]) g (fun _ => rfl)
    exact .fill k n s a.loopless d.toDrawing (.polygon h (m.empty s h d a)) e.panel
      (e.cap z (Terminal.polygon_loop s h a.paired d.toDrawing d.embedded _))
  | @add w v z b p a k n s t ih =>
    have h : z.r.length ≠ 1 := by simpa using k.trans nz
    obtain ⟨x,m⟩ := f.pick r sub d a s h
    have u := t.start.loopless
    have e := m.sectors s h d a u g (by simp)
    apply Framed.add k n s a.loopless d.toDrawing (.polygon h (m.empty s h d a)) e.panel
    rw [whole_face s h d a m.corners.outside m.sample]
    let D := closure (region R z x)
    exact ih rfl (reduce s h d u D) (r.trans (rotation s h d u D))
      ((lower_subset s h R D).trans sub) (m.propagate s h d a u g)

theorem SidesAvailable.start (f : SidesAvailable w R V) (j : History w false p)
    (d : Net w R V) (g : Upright (showAt all R) V) : Framed w false p R V :=
  f.path j rfl d (.refl ..) Subset.rfl (wall g)

theorem drawn_formula (d : Prescribed.PlaneDrawing P w U) (j : History w false p)
    (m : Prescribed.Positioned h P R) (a : Drawing w R (Prescribed.put h '' U))
    (f : SidesAvailable w R (Prescribed.put h '' U))
    (g : Upright (showAt all R) (Prescribed.put h '' U)) :
    Standard.ClassFormula P w p U := by
  have y := f.start j (lift_net d j.start.loopless m a) g
  obtain ⟨A,Z,u,v⟩ := y.stack
  have t := Standard.realizes (m.half u v)
  rw [Prescribed.project m.pos (fun x i => m.fits x (d.subset i))] at t
  exact Standard.on_quotient (t.cellular d.plan d.finite)

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
