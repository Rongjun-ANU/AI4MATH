/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellReduction

/-! The two new arcs and the exterior of a smoothing are kept
separate until the quotient by the two port identifications. -/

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

def zip (α δ β γ ε n : ℕ) : Patch := ⟨[ε],[α,δ,β,γ],n⟩

def arcs (R : Sketch) (X Y : Set Space) : ℕ → Set Space
  | 0 => X
  | 1 => Y
  | i+2 => edge R i

def tag (α β : ℕ) : ℕ → ℕ
  | 0 => α
  | 1 => β
  | i+2 => i

def live (w : Web) (ε : ℕ) : Set ℕ :=
  {o | o = 0 ∨ o = 1 ∨ ∃ i ∈ edges w, i ≠ ε ∧ o = i+2}

def bundle (w : Web) (z : Patch) (α β ε k : ℕ) :=
  {o ∈ live w ε | rep (strands z) (tag α β o) = k}

def gates (R : Sketch) (X Y : Set Space) :=
  (X ∪ Y) ∩ showAt all R

def interval (V S : Set Space) :=
  ∃ x ∈ V, ∃ y ∈ V, Strand x y S ∧ ∀ t ∈ S, t ∈ V → t = x ∨ t = y

/-- Data on the cut, before gluing any arcs or merging names. The
exterior is cut into closed intervals, with endpoints either surviving
vertices or ports. A port can share a label with another port. -/
structure Trim (w : Web) (R : Sketch) (V : Set Space) (α δ β γ ε : ℕ)
    (E X Y G H : Set Space) : Prop where
  avoids : Disjoint (V \ E) (G ∪ H)
  regular : Disjoint V (gates R X Y)
  west : interval (V \ E ∪ gates R X Y) X
  east : interval (V \ E ∪ gates R X Y) Y
  cuts : ∀ i ∈ edges w, i ≠ ε →
    CellTree (edge R i) ∧ interval (V \ E ∪ gates R X Y) (edge R i)
  a : (X ∩ edge R α).Nonempty
  d : (X ∩ edge R δ).Nonempty
  b : (Y ∩ edge R β).Nonempty
  c : (Y ∩ edge R γ).Nonempty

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

theorem finite (w : Web) (ε : ℕ) : (live w ε).Finite := by
  refine ((List.finite_toSet (edges w)).image (fun i => i+2) |>.insert 1 |>.insert 0).subset ?_
  rintro i (rfl|rfl|⟨j,m,_,rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨_,m,rfl⟩)

theorem live_out : i + 2 ∈ live w ε ↔ i ∈ edges w ∧ i ≠ ε := by
  simp [live]

include d eye in
theorem outside (t : x ∈ edge R i) : i + 2 ∈ live w ε := by
  obtain ⟨e,m,k,_⟩ := shown.mp t
  exact live_out.mpr ⟨active d.toDrawing (old_edge A D B C E α δ β γ ε R i t),
    (show e.1 = i from k) ▸ eye.clear _ m⟩

include d eye in
theorem parts (k : ℕ) :
    edge T₀ k = trace M₀ (F₀ k) := by
  ext x
  constructor
  · intro t
    obtain ⟨_,m,g,l⟩ := shown.mp t
    obtain ⟨e,y,rfl⟩ := List.mem_map.mp m
    rcases List.mem_cons.mp y with rfl|m
    · exact ⟨0,⟨.inl rfl,g⟩,l⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨1,⟨.inr (.inl rfl),g⟩,l⟩
    have r := edge_in m rfl l
    exact ⟨e.1+2,⟨outside d eye r,g⟩,r⟩
  · rintro ⟨i,⟨_,rfl⟩,t⟩
    apply after_push
    match i with
    | 0 => exact edge_in (e:=(α,X)) (by simp) rfl t
    | 1 => exact edge_in (e:=(β,Y)) (by simp) rfl t
    | j+2 =>
      obtain ⟨o,m,g,p⟩ := shown.mp t
      exact shown.mpr ⟨_,by simp [m],g,p⟩

include s in
theorem reaches (a : i ∈ live w ε) :
    rep (strands z₀) (tag α β i) ∈ edges v := by
  suffices p : tag α β i ∈ edges w ∧ tag α β i ∉ (z₀).r by
    simpa using (s.survivors _).mpr ⟨_,p.1,p.2,rfl⟩
  have t (o) (m : o ∈ (z₀).x) := And.intro
    (s.labels.1 (List.mem_append_right _ m)) (s.apart _ m)
  rcases a with rfl|rfl|⟨j,m,b,rfl⟩
  · exact t α (by simp [zip])
  · exact t β (by simp [zip])
  · exact ⟨m,by simpa [tag,zip] using b⟩

include d eye s in
theorem drawing_data : Curves T₀ ∧ Uses v T₀ := by
  have a : Curves R := fun _ m => d.curves _ (by simp [stubs,m])
  refine ⟨((a.add eye.right_wire β).add eye.left_wire α).push _,?_⟩
  intro j m
  obtain ⟨o,t,rfl⟩ := List.mem_map.mp m
  rcases List.mem_cons.mp t with rfl|t
  · exact reaches s (i:=0) (.inl rfl)
  rcases List.mem_cons.mp t with rfl|t
  · exact reaches s (i:=1) (.inr (.inl rfl))
  exact reaches s (i:=o.1+2) (live_out.mpr ⟨d.uses _ (by simp [stubs,t]),eye.clear o t⟩)

include f eye in
theorem segments (m : i ∈ live w ε) : CellTree (M₀ i) ∧ interval J₀ (M₀ i) := by
  rcases m with rfl|rfl|⟨j,a,k,rfl⟩
  · exact ⟨eye.low,f.west⟩
  · exact ⟨eye.high,f.east⟩
  · exact f.cuts _ a k

include d eye in
theorem cross (ne : i ≠ j) (b : x ∈ M₀ i) (c : x ∈ M₀ j) :
    x ∈ J₀ := by
  have g (o) (a : x ∈ edge R o) (h : x ∈ X ∪ Y) : x ∈ J₀ :=
    .inr ⟨h,seen_iff.mpr ⟨_,trivial,a⟩⟩
  have m (a : x ∈ X) (b : x ∈ Y) : False := disjoint_left.mp eye.apart a (eye.right_arc b)
  match i,j with
  | 0,0 | 1,1 => exact (ne rfl).elim
  | 0,1 => exact (m b c).elim
  | 1,0 => exact (m c b).elim
  | 0,j+2 => exact g j c (.inl b)
  | 1,j+2 => exact g j c (.inr b)
  | i+2,0 => exact g i b (.inl c)
  | i+2,1 => exact g i b (.inr c)
  | i+2,j+2 =>
    have l := old_edge A D B C E α δ β γ ε R
    have p := d.simple i j (fun e => ne (by rw [e])) ⟨l _ b,l _ c⟩
    by_cases o : x ∈ E
    · obtain ⟨t,k,_,v⟩ := shown.mp b
      obtain ⟨a,e,_,r⟩ := shown.mp (eye.left_ports t k ⟨v,(eye.seam o).1⟩)
      have r' : x ∈ X := by simp at e; rcases e with rfl|rfl <;> exact r
      exact g _ b (.inl r')
    exact .inl ⟨p,o⟩

end Ports

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice

/-! Connectivity of each resulting strand and the two branches at a gate. -/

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

include d eye f in
theorem pair (m : x ∈ gates R X Y) :
    ∃ i j, i ≠ j ∧ i ∈ live w ε ∧ j ∈ live w ε ∧
      (∀ o, x ∈ M₀ o ↔ o = i ∨ o = j) ∧
      rep (strands z₀) (tag α β i) = rep (strands z₀) (tag α β j) := by
  obtain ⟨e,t,_,p⟩ := shown.mp m.2
  have r : x ∈ edge R e.1 := edge_in t rfl p
  have uniq (i) : x ∈ edge R i ↔ i = e.1 := by
    refine ⟨fun j => ?_,fun eq => eq ▸ r⟩
    by_contra ne
    have b := old_edge A D B C E α δ β γ ε R
    exact disjoint_left.mp f.regular (d.simple _ _ ne ⟨b _ j,b _ r⟩) m
  rcases m.1 with a|a
  · have b : x ∉ Y := fun g => disjoint_left.mp eye.apart a (eye.right_arc g)
    refine ⟨0,e.1+2,by omega,.inl rfl,outside d eye r,?_,?_⟩
    · intro o
      match o with
      | 0 => exact iff_of_true a (.inl rfl)
      | 1 => exact iff_of_false b (by omega)
      | i+2 => simp [arcs,uniq]
    obtain ⟨o,h,k,_⟩ := shown.mp (eye.left_ports e t ⟨p,eye.left_arc a⟩)
    have y : e.1 = α ∨ e.1 = δ := by simp at h; grind
    change rep (strands z₀) α = rep (strands z₀) e.1
    rcases y with y|y
    · rw [y]
    · rw [y]; exact rep_equal _ (α,δ) (by simp [zip,strands])
  · have b : x ∉ X := fun g => disjoint_left.mp eye.apart g (eye.right_arc a)
    refine ⟨1,e.1+2,by omega,.inr (.inl rfl),outside d eye r,?_,?_⟩
    · intro o
      match o with
      | 0 => exact iff_of_false b (by omega)
      | 1 => exact iff_of_true a (.inl rfl)
      | i+2 => simp [arcs,uniq]
    obtain ⟨o,h,k,_⟩ := shown.mp (eye.right_ports e t ⟨p,eye.right_arc a⟩)
    have y : e.1 = β ∨ e.1 = γ := by simp at h; grind
    change rep (strands z₀) β = rep (strands z₀) e.1
    rcases y with y|y
    · rw [y]
    · rw [y]; exact rep_equal _ (β,γ) (by simp [zip,strands])

include d eye f in
theorem linked (N : Set ℕ) (sub : N ⊆ F₀ k) (hit : N.Nonempty)
    (sat : ∀ i ∈ N, ∀ j ∈ F₀ k, (M₀ i ∩ M₀ j).Nonempty → j ∈ N) : F₀ k ⊆ N := by
  have bridge (i j) (a : i ∈ live w ε) (b : j ∈ live w ε)
      (u : rep (strands z₀) (tag α β i) = rep (strands z₀) (tag α β j))
      (p : (M₀ i ∩ M₀ j).Nonempty) : i ∈ N ↔ j ∈ N :=
    ⟨fun m => sat _ m j ⟨b,u.symm.trans (sub m).2⟩ p,
      fun m => sat _ m i ⟨a,u.trans (sub m).2⟩ (inter_comm _ _ ▸ p)⟩
  have ext (i) (e : ((X ∪ Y) ∩ edge R i).Nonempty) : i+2 ∈ live w ε := by
    obtain ⟨_,_,h⟩ := e
    exact outside d eye h
  have a : 0 ∈ N ↔ α+2 ∈ N :=
    bridge 0 (α+2) (.inl rfl) (ext _ (f.a.mono (inter_subset_inter subset_union_left Subset.rfl))) rfl f.a
  have b : 1 ∈ N ↔ β+2 ∈ N :=
    bridge 1 (β+2) (.inr (.inl rfl)) (ext _ (f.b.mono (inter_subset_inter subset_union_right Subset.rfl))) rfl f.b
  have g : 0 ∈ N ↔ δ+2 ∈ N :=
    bridge 0 (δ+2) (.inl rfl) (ext _ (f.d.mono (inter_subset_inter subset_union_left Subset.rfl)))
      (rep_equal _ (α,δ) (by simp [zip,strands])) f.d
  have h : 1 ∈ N ↔ γ+2 ∈ N :=
    bridge 1 (γ+2) (.inr (.inl rfl)) (ext _ (f.c.mono (inter_subset_inter subset_union_right Subset.rfl)))
      (rep_equal _ (β,γ) (by simp [zip,strands])) f.c
  let χ := fun i : ℕ => if i+2 ∈ N then 1 else 0
  have y : EqualOn χ (strands z₀) := by
    intro p m
    simp [zip,strands] at m
    rcases m with rfl|rfl <;> simp [χ,← a,← b,← g,← h]
  have e (i) (t : i ∈ F₀ k) : i ∈ N ↔ k+2 ∈ N := by
    have p : i ∈ N ↔ tag α β i+2 ∈ N := by
      match i with
      | 0 => exact a
      | 1 => exact b
      | j+2 => rfl
    have c := rep_color y (tag α β i)
    rw [t.2] at c
    rw [p]
    simp only [χ] at c
    split_ifs at c <;> grind
  obtain ⟨o,m⟩ := hit
  exact fun i j => (e i j).mpr ((e o (sub m)).mp m)

end Ports

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice

/-! Recover the surviving trivalent vertices of a smoothing, and prove
that each cut endpoint has exactly one continuation. -/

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

include eye s in
theorem core : edge R₀ ε = E := by
  refine Subset.antisymm ?_ (stub_core ..)
  intro x h
  obtain ⟨o,b,k,p⟩ := shown.mp h
  have a := s.apart
  simp [zip] at a
  simp only [stubs,List.mem_cons] at b
  rcases b with rfl|rfl|rfl|rfl|rfl|b <;> first | exact p | exact (eye.clear _ b k).elim | simp at k; grind

include eye f in
theorem kept (m : x ∈ V \ E) :
    x ∉ X ∧ x ∉ Y ∧ ∀ i, x ∈ edge R i ↔ x ∈ edge R₀ i := by
  have k := disjoint_left.mp f.avoids m
  have g : x ∉ G := fun t => k (.inl t)
  have h : x ∉ H := fun t => k (.inr t)
  refine ⟨fun t => g (eye.left_arc t),fun t => h (eye.right_arc t),fun i =>
    ⟨fun t => old_edge A D B C E α δ β γ ε R i t,?_⟩⟩
  intro t
  obtain ⟨o,b,r,p⟩ := shown.mp t
  simp only [stubs,List.mem_cons] at b
  rcases b with rfl|rfl|rfl|rfl|rfl|b
  · exact (g (eye.first (.inl p))).elim
  · exact (g (eye.first (.inr p))).elim
  · exact (h (eye.second (.inl p))).elim
  · exact (h (eye.second (.inr p))).elim
  · exact (m.2 p).elim
  · exact shown.mpr ⟨_,b,r,p⟩

include s d eye in
theorem away (b : CutList w z₀ v r) (h : x ∈ V \ E) :
    ∃ a ∈ r, At R₀ x a := by
  obtain ⟨a,l,t⟩ := b.locate d h.1
  refine ⟨a,(List.mem_append.mp l).resolve_left ?_,t⟩
  intro e
  apply h.2
  rw [← core s eye]
  apply (t _).mpr
  simp [zip,corners,sectors] at e
  rcases e with rfl|rfl <;> simp [labels]

include d eye f in
theorem pinned (h : x ∈ V \ E) (t : At R₀ x a) :
    At T₀ x (recolor z₀ a) := by
  obtain ⟨b,c,r⟩ := kept eye f h
  intro k
  rw [parts d eye]
  have y (i) : x ∈ edge R i ↔ i ∈ labels a := (r i).trans (t i)
  constructor
  · rintro ⟨i,⟨_,rfl⟩,e⟩
    match i with
    | 0 => exact (b e).elim
    | 1 => exact (c e).elim
    | i+2 =>
      have u := (y i).mp e
      simp [labels,recolor,tag] at u ⊢
      grind
  · intro v
    have g (i) (p : i ∈ labels a) : x ∈ trace M₀ (F₀ (rep (strands z₀) i)) :=
      ⟨i+2,⟨outside d eye ((y i).mpr p),rfl⟩,(y i).mpr p⟩
    simp [labels,recolor] at v
    rcases v with rfl|rfl|rfl <;> apply g <;> simp [labels]

include s d eye f q in
theorem unique (h : x ∈ V \ E) (u : i ∈ F₀ k) (o : j ∈ F₀ k)
    (p : x ∈ M₀ i) (t : x ∈ M₀ j) : i = j := by
  obtain ⟨r,b⟩ := cut_list s
  obtain ⟨a,y,l⟩ := away s d eye b h
  have g : recolor z₀ a ∈ v := by
    rw [b.lower]
    exact List.mem_map.mpr ⟨_,List.mem_append_left _ y,rfl⟩
  have n := q _ g
  obtain ⟨e,c,w⟩ := kept eye f h
  have m (i) (p : x ∈ M₀ i) : i = tag α β i + 2 ∧ tag α β i ∈ labels a := by
    match i with
    | 0 => exact (e p).elim
    | 1 => exact (c p).elim
    | i+2 => exact ⟨rfl,(l _).mp ((w _).mp p)⟩
  obtain ⟨a₁,a₂⟩ := m i p
  obtain ⟨b₁,b₂⟩ := m j t
  have e₀ := u.2.trans o.2.symm
  simp [labels,recolor] at n a₂ b₂
  grind

include s d eye f q in
theorem degree (u : i ∈ F₀ k) (p : x ∈ M₀ i) (h : x ∈ J₀) :
    (x ∈ V \ E ↔ ∀ j ∈ F₀ k, x ∈ M₀ j → i = j) ∧
    ∀ j ∈ F₀ k, ∀ o ∈ F₀ k, x ∈ M₀ j → x ∈ M₀ o → i = j ∨ i = o ∨ j = o := by
  rcases h with a|a
  · have v := fun j b t => unique s d eye f q a u (j:=j) b p t
    exact ⟨iff_of_true a v,fun j b _ _ t _ => .inl (v j b t)⟩
  obtain ⟨l,r,ne,m,n₀,g,e⟩ := pair d eye f (n:=n) a
  have t := (g i).mp p
  have l₀ : l ∈ F₀ k ∧ r ∈ F₀ k := by
    have j := u.2
    exact ⟨⟨m,by grind⟩,⟨n₀,by grind⟩⟩
  refine ⟨iff_of_false (fun o => disjoint_left.mp f.regular o.1 a) ?_,?_⟩
  · intro b
    exact ne ((b l l₀.1 ((g _).mpr (.inl rfl))).symm.trans (b r l₀.2 ((g _).mpr (.inr rfl))))
  · intro j _ o _ y h
    have u₁ := (g _).mp y
    have u₂ := (g _).mp h
    grind

end Ports

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice

/-! An arbitrary nonterminal smoothing. The cut data concern only the
trimmed arcs and their ports. The lower embedding follows from them. -/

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

include s d eye f q in
theorem strands_join (k : ℕ) : Family M₀ (F₀ k) J₀ (V \ E) := by
  refine ⟨(finite w ε).subset (fun _ m => m.1),fun _ m => .inl m,
    fun _ m => segments eye f m.1,fun _ _ _ _ ne _ t => cross d eye ne t.1 t.2,
    fun _ h _ p t => (degree s d eye f q h p t).1,?_,linked d eye f⟩
  intro i a j b o c x g h t
  by_cases e : i = j
  · exact .inl e
  exact (degree s d eye f q a g (cross d eye e g h)).2 j b o c h t

include s d eye f in
theorem pin_map : Located v T₀ (V \ E) := by
  obtain ⟨r,b⟩ := cut_list s
  have z : hub z₀ = [] := rfl
  obtain ⟨g,h,y⟩ := d.positions
  have a : ∀ t, ∃ a, t ∈ v.flatMap flags → a ∈ r.flatMap flags ∧ recolor z₀ a = t := by
    intro t
    by_cases e : t ∈ v.flatMap flags
    · obtain ⟨a,m,k⟩ := (b.down t).mp e
      exact ⟨_,fun _ => ⟨by simpa [z] using m,k⟩⟩
    · exact ⟨t,fun n => (e n).elim⟩
  choose A' v₀ using a
  have top (t) (m : t ∈ v.flatMap flags) : A' t ∈ w.flatMap flags := by
    apply b.top.mem_iff.mpr
    rw [List.flatMap_append]
    exact List.mem_append_right _ (v₀ t m).1
  refine ⟨g ∘ A',?_,?_⟩
  · intro t m
    obtain ⟨o,r₀,l⟩ := List.mem_flatMap.mp (v₀ t m).1
    obtain ⟨i,j⟩ := h _ (top _ m)
    have x : g (A' t) ∈ V \ E := by
      refine ⟨i,fun p => b.away _ r₀ ε ((labels_at l _).mpr ((j ε).mp ?_)) (by simp [zip])⟩
      exact stub_core _ _ _ _ _ _ _ _ _ _ _ p
    have t' := pinned d eye f (n:=n) x j
    rw [(v₀ t m).2] at t'
    exact ⟨x,t'⟩
  · intro t m o r eq
    have e := recolor_flag z₀ (y _ (top _ m) _ (top _ r) eq)
    rwa [(v₀ t m).2,(v₀ o r).2] at e

include s d eye f q in
theorem run (m : i ∈ edges v) :
    ∃ x ∈ V \ E, ∃ y ∈ V \ E, Ends (V \ E) T₀ i x y ∧ CellTree (edge T₀ i) := by
  obtain ⟨g,h,_⟩ := pin_map s d eye f
  obtain ⟨a,t,b⟩ := edge_iff.mp m
  obtain ⟨o,l⟩ := h _ (flagged t)
  have p := (l _).mpr b
  rw [parts d eye] at p
  obtain ⟨y,u,c,r,j⟩ := (strands_join s d eye f q i).join o p
  refine ⟨_,o,_,u,?_⟩
  rw [Ends,parts d eye]
  exact ⟨⟨r,j⟩,c⟩

include d eye f in
theorem simple (a : i ≠ j) : edge T₀ i ∩ edge T₀ j ⊆ V \ E := by
  rw [parts d eye,parts d eye]
  rintro x ⟨⟨o,m,b⟩,⟨p,l,c⟩⟩
  have t : o ≠ p := by
    rintro rfl
    exact a (m.2.symm.trans l.2)
  refine (show x ∈ V \ E ∨ x ∈ gates R X Y from cross d eye t b c).resolve_right ?_
  intro u
  obtain ⟨m₁,m₂,_,_,_,y,r⟩ := pair d eye f (n:=n) u
  apply a
  rw [← m.2,← l.2]
  rcases (y _).mp b with rfl|rfl <;> rcases (y _).mp c with e|e <;> grind

include s d eye f q in
theorem reduce : Net v T₀ (V \ E) := by
  obtain ⟨a,b⟩ := drawing_data s d eye
  refine ⟨⟨a,b,d.finite.subset sdiff_subset,?_,?_,fun _ _ => simple d eye f,?_⟩,
    pin_map s d eye f,?_⟩
  · intro x h
    obtain ⟨r,j⟩ := cut_list s
    obtain ⟨o,m,l⟩ := away s d eye j h
    have e : recolor z₀ o ∈ v := by
      rw [j.lower]
      exact List.mem_map.mpr ⟨_,List.mem_append_left _ m,rfl⟩
    exact ⟨_,e,pinned d eye f h l⟩
  · intro i h
    obtain ⟨_,a,_,b,⟨t,u⟩,_⟩ := run s d eye f q h
    exact Prescribed.trace_interval t a b u
  · intro i h
    obtain ⟨_,_,_,_,_,r⟩ := run s d eye f q h
    exact r
  · intro i h
    obtain ⟨x,a,y,b,t,_⟩ := run s d eye f q h
    exact ⟨x,a,y,b,t⟩

end Ports

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice

/-! The same trimmed intervals give the last circle, including when
the same exterior label occurs at two different gates. -/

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

theorem interval.ends (h : interval V S) (p : x ∈ S) (a : x ∈ V) (t : y ∈ S)
    (b : y ∈ V) (n : x ≠ y) :
    Strand x y S ∧ ∀ z ∈ S, z ∈ V → z = x ∨ z = y := by
  obtain ⟨i,_,j,_,f,g⟩ := h
  rcases g _ p a with rfl|rfl <;> rcases g _ t b with rfl|rfl
  · contradiction
  · exact ⟨f,g⟩
  · exact ⟨f.flip,fun _ u m => (g _ u m).symm⟩
  · contradiction

variable (last : Step w (zip α δ β γ ε n) [] [n])

include last d eye in
theorem gone : V \ E = ∅ := by
  have top : edge R₀ ε = E := by
    have h (i : ℕ) (m : i ∈ [α,δ,β,γ]) : i ≠ ε := by simpa [zip] using last.apart i m
    rw [initial_core eye.clear]
    simp [select,h α (by simp),h δ (by simp),h β (by simp),h γ (by simp)]
  obtain ⟨r,b⟩ := cut_list last
  have j := b.lower
  have e : r = [] := by simpa [zip,hub,eq_comm] using congrArg List.length j
  apply eq_empty_of_forall_notMem
  intro x m
  obtain ⟨a,k,l⟩ := b.locate d m.1
  apply m.2
  rw [← top]
  apply (l _).mpr
  simp [e,zip,corners,sectors] at k
  rcases k with rfl|rfl <;> simp [labels]

include last d eye f in
theorem residual (i) (m : i ∈ R) (x) (p : x ∈ i.2) : x ∉ V := by
  intro t
  have k : x ∈ E := by
    by_contra h
    have y : x ∈ V \ E := ⟨t,h⟩
    rw [gone d eye last] at y
    exact y
  obtain ⟨o,g,_,q⟩ := shown.mp (eye.left_ports _ m ⟨p,(eye.seam k).1⟩)
  have a : x ∈ X := by simp at g; rcases g with rfl|rfl <;> exact q
  exact disjoint_left.mp f.regular t ⟨.inl a,shown.mpr ⟨_,m,trivial,p⟩⟩

include last d eye f in
theorem cap (a : PlanarWeb w) :
    Terminal.CutEnds (V:=V) R α δ β γ X Y := by
  obtain ⟨h,k⟩ := Terminal.terminal_four (z:=z₀) (a:=α) (b:=δ) (c₀:=β) (d:=γ)
    last a.paired rfl rfl
  obtain ⟨rfl,rfl⟩ := k.resolve_left (fun b => Terminal.simple_zip last a.loopless b.1)
  obtain ⟨p,l₁,l₂⟩ := f.a
  obtain ⟨r,l₃,l₄⟩ := f.d
  obtain ⟨o,l₅,l₆⟩ := f.b
  obtain ⟨t,l₇,l₈⟩ := f.c
  have ep (x) (i) (v : x ∈ X ∪ Y) (m : x ∈ edge R i) : x ∈ J₀ :=
    .inr ⟨v,seen_iff.mpr ⟨_,trivial,m⟩⟩
  have ne (x) (t : x ∈ edge R α) (y : x ∈ edge R δ) : False := by
    obtain ⟨i,m,_,q⟩ := shown.mp t
    have e := old_edge A D B C E α δ δ α ε R
    exact residual d eye f last _ m _ q (d.simple _ _ h ⟨e _ t,e _ y⟩)
  have dg (x) (t : x ∈ X) (y : x ∈ Y) := disjoint_left.mp eye.apart t (eye.right_arc y)
  have vp := ep _ _ (.inl l₁) l₂
  have vr := ep _ _ (.inl l₃) l₄
  have vo := ep _ _ (.inr l₅) l₆
  have vt := ep _ _ (.inr l₇) l₈
  obtain ⟨u,g⟩ := f.west.ends l₁ vp l₃ vr (fun k => ne _ l₂ (k ▸ l₄))
  obtain ⟨v,j⟩ := f.east.ends l₅ vo l₇ vt (fun k => ne _ (k ▸ l₈) l₆)
  have b (i) (m : i ∈ [α,δ,δ,α]) :=
    (f.cuts i (last.labels.1 (List.mem_append_right _ m)) (by simpa [zip] using last.apart i m)).2
  refine ⟨p,r,o,t,u,v,fun _ => ?_,fun _ => ?_,?_,?_,?_,?_,residual d eye f last⟩
  · exact ((b _ (by simp)).ends l₂ vp l₈ vt (fun k => dg _ l₁ (k ▸ l₇))).1
  · exact ((b _ (by simp)).ends l₄ vr l₆ vo (fun k => dg _ l₃ (k ▸ l₅))).1
  · exact fun x m b => (g x m (ep _ _ (.inl m) b)).resolve_right (fun t => ne _ b (t ▸ l₄))
  · exact fun x m b => (g x m (ep _ _ (.inl m) b)).resolve_left (fun t => ne _ (t ▸ l₂) b)
  · exact fun x m b => (j x m (ep _ _ (.inr m) b)).resolve_right (fun t => ne _ (t ▸ l₈) b)
  · exact fun x m b => (j x m (ep _ _ (.inr m) b)).resolve_left (fun t => ne _ b (t ▸ l₆))

end Ports

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
