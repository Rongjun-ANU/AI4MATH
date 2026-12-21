/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellRealization

/-! Cutting a polygonal edge ribbon on an existing drawing. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane)
open PL.Cone (ray)
open Exhaust Cells
open Terminal (Strand Ends)
open scoped Classical
variable {w v : Web} {z : Patch} {R : Sketch} {D V W S T : Set Space}
  {x y u p q : Space} {i j k : ℕ} {l : List ℕ}
  {α δ β γ ε n : ℕ} {A B C E X Y G H : Set Space} {Q : Board}
  {P : Prescribed.Diagram} {U : Set Plane} {h : ℝ}

/-- An embedded polygonal arc on the mounted drawing. -/
inductive Line : Space → Space → Set Space → Prop
  | straight {x y : Space} (ne : x ≠ y) : Line x y (Between x y)
  | glue {x y u : Space} {S T : Set Space}
      (first : Line x u S) (last : Line u y T)
      (meet : ∀ p ∈ S, p ∈ T → p = u) : Line x y (S ∪ T)

namespace Line

theorem parts (a : Line x y S) : Strand x y S ∧ Wires S ∧ CellTree S := by
  induction a with
  | straight n => exact ⟨Prescribed.segment_strand n,.single ⟨_,_,rfl⟩,Prescribed.segment_tree _ _⟩
  | @glue x y u S T _ _ m i j =>
    have e : S ∩ T = {u} :=
      Subset.antisymm (fun _ p => m _ p.1 p.2)
        (singleton_subset_iff.mpr ⟨(ends_of_strand i.1).2.1,(ends_of_strand j.1).1⟩)
    exact ⟨i.1.chain j.1 m,i.2.1.join j.2.1,.weld i.2.2 j.2.2
      (by rw [e]; exact Prescribed.point_tree _)⟩

theorem ends (a : Line x y S) : x ∈ S ∧ y ∈ S ∧ x ≠ y :=
  ends_of_strand a.parts.1

theorem flip (a : Line x y S) : Line y x S := by
  induction a with
  | @straight x y n =>
    have e : Between x y = Between y x := by
      have f (a b : Space) : Between a b ⊆ Between b a := by
        rintro _ ⟨t,m,rfl⟩
        exact ⟨1-t,⟨by linarith [m.2],by linarith [m.1]⟩,by simp [ray,add_comm]⟩
      exact Subset.antisymm (f x y) (f y x)
    rw [e]
    exact .straight n.symm
  | glue _ _ meet i j =>
    rw [union_comm]
    exact .glue j i (fun p m n => meet p n m)

theorem mounted {a b : Plane} {K : Set Plane} (c : Prescribed.Arc a b K)
    (p : 0 < h) (d : Prescribed.FitsBox h K) :
    Line (Prescribed.put h a) (Prescribed.put h b) (Prescribed.put h '' K) := by
  induction c with
  | line ne =>
    have t := (Prescribed.Arc.line ne).ends
    rw [Prescribed.put_segment d]
    exact .straight (fun e => ne (d.inj p t.1 t.2 e))
  | @join a b c A B _ _ m i j =>
    rw [image_union]
    refine .glue (i (fun _ w => d _ (.inl w))) (j (fun _ w => d _ (.inr w))) ?_
    rintro _ ⟨u,g,rfl⟩ ⟨v,l,t⟩
    have e := d.inj p (.inr l) (.inl g) t
    exact congrArg _ (m _ g (e ▸ l))

private theorem portion (x y : Space) {a b : ℝ} (h : a < b) :
    ray x y '' Icc a b = Between (ray x y a) (ray x y b) := by
  have f (t : ℝ) : ray (ray x y a) (ray x y b) t = ray x y (a+t*(b-a)) := by
    ext <;> simp [ray] <;> ring
  ext p
  constructor
  · rintro ⟨t,m,rfl⟩
    exact ⟨(t-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr m.1) (by linarith),
      (div_le_one (by linarith : 0 < b-a)).mpr (by linarith [m.2])⟩,
      by rw [f,div_mul_cancel₀ _ (by linarith : b-a ≠ 0),add_sub_cancel]⟩
  rintro ⟨t,m,rfl⟩
  exact ⟨_,⟨by nlinarith [m.1],by nlinarith [m.2]⟩,(f t).symm⟩

/-- A cut inside a linear segment or at an old polygonal joint. -/
theorem split (a : Line x y S) (t : p ∈ S) (l : p ≠ x) (r : p ≠ y) :
    ∃ A B, Line x p A ∧ Line p y B ∧ S = A ∪ B ∧ ∀ u ∈ A, u ∈ B → u = p := by
  induction a with
  | @straight x y n =>
    obtain ⟨s,m,rfl⟩ := t
    have b : 0 < s := m.1.lt_of_ne (fun e => l (by rw [← e]; simp [ray]))
    have c : s < 1 := m.2.lt_of_ne (fun e => r (by rw [e]; simp [ray]))
    refine ⟨_,_,.straight l.symm,.straight r,?_⟩
    have i := portion x y b
    have j := portion x y c
    rw [show ray x y 0 = x by simp [ray]] at i
    rw [show ray x y 1 = y by simp [ray]] at j
    rw [← i,← j]
    refine ⟨by rw [← image_union,Icc_union_Icc_eq_Icc b.le c.le]; rfl,?_⟩
    rintro _ ⟨a,g,rfl⟩ ⟨d,e,f⟩
    have o (u : ℝ) : ray x y u = x + u • (y-x) := by ext <;> simp [ray] <;> ring
    rw [o,o,add_right_inj] at f
    have m := smul_left_injective ℝ (sub_ne_zero.mpr n.symm) f
    exact congrArg _ (le_antisymm g.2 (m ▸ e.1))
  | @glue x y u S T h k m i j =>
    by_cases e : p = u
    · subst p
      exact ⟨_,_,h,k,rfl,m⟩
    rcases t with pS|pT
    · obtain ⟨A,B,a,b,rfl,d⟩ := i pS l e
      refine ⟨_,_,a,.glue b k (fun v g => m v (.inr g)),union_assoc ..,?_⟩
      rintro v g (vB|vT)
      · exact d v g vB
      exact d v g ((m _ (.inl g) vT).symm ▸ b.ends.2.1)
    obtain ⟨A,B,a,b,rfl,d⟩ := j pT e r
    refine ⟨_,_,.glue h a (fun v g t => m v g (.inl t)),b,(union_assoc ..).symm,?_⟩
    rintro v (vS|vA) g
    · exact d v ((m _ vS (.inr g)).symm ▸ a.ends.1) g
    exact d v vA g

end Line

namespace Line

private theorem closed (a : Line x y S) : IsClosed S := by
  obtain ⟨f,c,_,_,_,rfl⟩ := a.parts.1
  exact (isCompact_Icc.image c).isClosed

private theorem openEnd (a : Line x y S) : IsPreconnected (S \ {y}) := by
  obtain ⟨f,c,i,_,rfl,rfl⟩ := a.parts.1
  have e : f '' Icc (-1) 1 \ {f 1} = f '' Ico (-1) 1 := by
    ext u
    constructor
    · rintro ⟨⟨s,m,rfl⟩,n⟩
      exact ⟨s,⟨m.1,m.2.lt_of_ne (fun b => n (by rw [b]; rfl))⟩,rfl⟩
    rintro ⟨s,m,rfl⟩
    have d : s ∈ Icc (-1:ℝ) 1 := ⟨m.1,m.2.le⟩
    exact ⟨mem_image_of_mem _ d,fun e => m.2.ne (i d (by norm_num) e)⟩
  rw [e]
  exact isPreconnected_Ico.image _ c.continuousOn

/-- Any polygonal subarc from the first endpoint to a prescribed cut
is the entire initial portion. A second branch there would contradict
connectedness of the open-ended subarc. -/
theorem initial (s : Line x y S) (a : Line x p A) (b : A ⊆ S) (n : y ∉ A) :
    ∃ T, Line p y T ∧ S = A ∪ T ∧ ∀ u ∈ A, u ∈ T → u = p := by
  obtain ⟨L,T,l,t,rfl,m⟩ := s.split (b a.ends.2.1) a.ends.2.2.symm
    (fun e => n (e ▸ a.ends.2.1))
  have c : A ⊆ L := by
    intro u d
    rcases b d with h|h
    · exact h
    by_cases e : u = p
    · exact e.symm ▸ l.ends.2.1
    obtain ⟨v,⟨_,j⟩,k,g⟩ := isPreconnected_closed_iff.mp a.openEnd _ _ l.closed t.closed
      (fun _ w => b w.1) ⟨_,⟨a.ends.1,a.ends.2.2⟩,l.ends.1⟩ ⟨_,⟨d,e⟩,h⟩
    exact (j (m _ k g)).elim
  have d : L ⊆ A := by
    intro u h
    by_cases j : u = x
    · exact j.symm ▸ a.ends.1
    by_cases k : u = p
    · exact k.symm ▸ a.ends.2.1
    obtain ⟨B,C,r,t,e,i⟩ := l.split h j k
    obtain ⟨v,g,w,z⟩ := isPreconnected_closed_iff.mp
      (show IsPreconnected A by
        obtain ⟨f,h,_,_,_,rfl⟩ := a.parts.1
        exact isPreconnected_Icc.image _ h.continuousOn)
      _ _ r.closed t.closed (e ▸ c) ⟨_,a.ends.1,r.ends.1⟩ ⟨_,a.ends.2.1,t.ends.2.1⟩
    exact i _ w z ▸ g
  rw [Subset.antisymm d c] at m ⊢
  exact ⟨_,t,rfl,m⟩

end Line

/-- At an uncut end the prefix consists of its vertex alone. -/
def PrefixArc (x p : Space) (A : Set Space) :=
  (x = p ∧ A = {x}) ∨ Line x p A

theorem PrefixArc.ends (a : PrefixArc x p A) : x ∈ A ∧ p ∈ A := by
  rcases a with ⟨rfl,rfl⟩|a
  · exact ⟨rfl,rfl⟩
  exact ⟨a.ends.1,a.ends.2.1⟩

theorem PrefixArc.drop (a : PrefixArc x p A) (s : Line x y S) (b : A ⊆ S) (n : y ∉ A) :
    ∃ T, Line p y T ∧ S = A ∪ T ∧ ∀ u ∈ A, u ∈ T → u = p := by
  rcases a with ⟨rfl,rfl⟩|a
  · exact ⟨_,s,(union_eq_right.mpr (singleton_subset_iff.mpr s.ends.1)).symm,
      fun _ h _ => h⟩
  exact s.initial a b n

/-- Delete both endpoint prefixes from one label simultaneously. This
includes a second edge parallel to the marked one. -/
theorem middle (s : Line x y S) (a : PrefixArc x p A) (b : PrefixArc y q B)
    (c : A ⊆ S) (d : B ⊆ S) (e : Disjoint A B)
    (u : S ∩ W = A ∪ B) (f : A ∩ V = {p}) (g : B ∩ V = {q}) (h : Wᶜ ⊆ V) :
    Line p q (S ∩ V) ∧ ∀ t ∈ S ∩ V, t ∈ W → t = p ∨ t = q := by
  obtain ⟨L,l,k,j⟩ := a.drop s c (fun v => disjoint_left.mp e v b.ends.1)
  have d' : B ⊆ L := fun t n => (show t ∈ A ∪ L from k ▸ d n).resolve_left
    (fun v => disjoint_left.mp e v n)
  obtain ⟨M,m,r,o⟩ := b.drop l.flip d' (disjoint_left.mp e a.ends.2)
  have last (t) (w : t ∈ S ∩ V) (tW : t ∈ W) : t = p ∨ t = q := by
    rcases (show t ∈ A ∪ B from u ▸ (show t ∈ S ∩ W from ⟨w.1,tW⟩)) with v|v
    · exact .inl (show t ∈ ({p} : Set Space) from f ▸ (show t ∈ A ∩ V from ⟨v,w.2⟩))
    exact .inr (show t ∈ ({q} : Set Space) from g ▸ (show t ∈ B ∩ V from ⟨v,w.2⟩))
  have eq : S ∩ V = M := by
    ext t
    constructor
    · intro w
      by_cases i : t ∈ W
      · rcases last _ w i with rfl|rfl
        · exact m.ends.2.1
        exact m.ends.1
      have r' := w.1
      rw [k,r] at r'
      rcases r' with z|z|z
      · exact (i ((show t ∈ S ∩ W from u.symm ▸ Or.inl z).2)).elim
      · exact (i ((show t ∈ S ∩ W from u.symm ▸ Or.inr z).2)).elim
      exact z
    intro z
    have v : t ∈ L := by rw [r]; exact .inr z
    have k' : t ∈ S := by rw [k]; exact .inr v
    refine ⟨k',?_⟩
    by_cases i : t ∈ W
    · rcases (show t ∈ A ∪ B from u ▸ (show t ∈ S ∩ W from ⟨k',i⟩)) with w|w
      · exact (show t ∈ A ∩ V from f.symm ▸ (show t ∈ ({p} : Set Space) from j _ w v)).2
      exact (show t ∈ B ∩ V from g.symm ▸ (show t ∈ ({q} : Set Space) from o _ w z)).2
    exact h i
  exact ⟨eq.symm ▸ m.flip,last⟩

/-- Retain the old edges outside the ribbon, including the cut points. -/
def keep (G H X Y : Set Space) := (G ∪ H)ᶜ ∪ (X ∪ Y)

def exterior (w : Web) (R : Sketch) (ε : ℕ) (G H X Y : Set Space) : Sketch :=
  ((edges w).filter fun i => i ≠ ε).map (fun i => (i,edge R i ∩ keep G H X Y))

variable {a b c d : Space} {F : ℕ → Space → Set Space}

/-- The stub at a flag, up to a regular cut in its incident edge. -/
structure Stub (R : Sketch) (V : Set Space) (i : ℕ) (x p : Space) (A G : Set Space) : Prop where
  route : Line x p A
  sub : A ⊆ edge R i
  base : x ∈ V
  regular : p ∉ V
  vertices : A ∩ V ⊆ {x}
  inside : A ⊆ G

/-- One closed side of the ribbon. Its parametrized open square misses
the original drawing. Only the old graph and the prescribed rim occur
in the contact tests. -/
structure Wing (R : Sketch) (V : Set Space) (ε i j : ℕ) (x y p q : Space)
    (A B X G : Set Space) : Prop where
  panel : FlatPanel G
  square : ∃ f : ℝ × ℝ → Space, Continuous f ∧
    f '' (Icc 0 1 ×ˢ Icc 0 1) = G ∧ Disjoint (f '' (Ioo 0 1 ×ˢ Ioo 0 1)) (showAt all R)
  left : Stub R V i x p A G
  right : Stub R V j y q B G
  rim : Line p q X
  border : X ⊆ G
  contacts : X ∩ showAt all R ⊆ {p,q}
  trace : G ∩ showAt all R = edge R ε ∪ (A ∪ B)

/-- The stub indexed by an edge label and its actual end. Opposite
ends with the same label are two independent flags. -/
structure Band (R : Sketch) (V : Set Space) (α δ β γ ε : ℕ)
    (x y a d b c : Space) (F : ℕ → Space → Set Space) (X Y G H : Set Space) : Prop where
  mark : Ends V R ε x y
  first : At R x (ε,α,β)
  last : At R y (ε,δ,γ)
  west : Wing R V ε α δ x y a d (F α x) (F δ y) X G
  east : Wing R V ε β γ x y b c (F β x) (F γ y) Y H
  seam : G ∩ H = edge R ε
  apart : Disjoint (F α x ∪ F β x) (F δ y ∪ F γ y)

inductive Ribbon : Web → Sketch → Set Space → Patch → Board → Set Space → Prop
  | placed {w : Web} {R : Sketch} {V : Set Space} {α δ β γ ε n : ℕ}
      {x y a d b c : Space} {F : ℕ → Space → Set Space} {X Y G H : Set Space}
      (r : Band R V α δ β γ ε x y a d b c F X Y G H) :
      Ribbon w R V (zip α δ β γ ε n)
        (wings (exterior w R ε G H X Y) α β ε X Y
          (F α x ∪ F δ y) (F β x ∪ F γ y) G H (edge R ε)) (edge R ε)

private theorem on_graph (t : u ∈ edge R i) : u ∈ showAt all R :=
  seen_iff.mpr ⟨_,trivial,t⟩

namespace Wing
variable (r : Wing R V ε i j x y p q A B X G)
include r

theorem dense : DensePiece (G \ showAt all R) G := by
  obtain ⟨f,h,e,n⟩ := r.square
  have d : DensePiece (f '' (Ioo 0 1 ×ˢ Ioo 0 1)) G := by
    refine ⟨(isPreconnected_Ioo.prod isPreconnected_Ioo).image _ h.continuousOn,?_⟩
    rw [← e]
    apply Subset.trans _ (image_closure_subset_closure_image h)
    rw [closure_prod_eq,closure_Ioo zero_ne_one]
  refine d.enlarge ?_ sdiff_subset
  intro u t
  refine ⟨?_,disjoint_left.mp n t⟩
  rw [← e]
  exact image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) t

theorem noMark (t : Net w R V) (i₀ : i ≠ ε) (j₀ : j ≠ ε) (e : G ∩ H = edge R ε) :
    Disjoint X H := by
  refine disjoint_left.mpr ?_
  intro u l h
  have g : u ∈ edge R ε := e ▸ (show u ∈ G ∩ H from ⟨r.border l,h⟩)
  rcases r.contacts ⟨l,on_graph g⟩ with rfl|m
  · exact r.left.regular (t.simple _ _ i₀ ⟨r.left.sub r.left.route.ends.2.1,g⟩)
  have : u = q := m
  subst u
  exact r.right.regular (t.simple _ _ j₀ ⟨r.right.sub r.right.route.ends.2.1,g⟩)

theorem touch (s : Disjoint A B) : A ∩ X = {p} ∧ B ∩ X = {q} := by
  have a := r.left.route.ends.2.1
  have b := r.right.route.ends.2.1
  refine ⟨Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨a,r.rim.ends.1⟩),
    Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨b,r.rim.ends.2.1⟩)⟩
  · rintro u ⟨k,h⟩
    rcases r.contacts ⟨h,on_graph (r.left.sub k)⟩ with rfl|m
    · rfl
    exact (disjoint_left.mp s k ((show u = q from m).symm ▸ b)).elim
  rintro u ⟨k,h⟩
  rcases r.contacts ⟨h,on_graph (r.right.sub k)⟩ with rfl|m
  · exact (disjoint_left.mp s a k).elim
  exact m

theorem vertices (l₀ : x ∈ edge R ε) (r₀ : y ∈ edge R ε) : G ∩ V ∩ showAt all R ⊆ edge R ε := by
  rintro u ⟨⟨g,v⟩,t⟩
  rcases (show u ∈ edge R ε ∪ (A ∪ B) from r.trace ▸
    (show u ∈ G ∩ showAt all R from ⟨g,t⟩)) with l|l|l
  · exact l
  · have : u = x := r.left.vertices ⟨l,v⟩
    subst u
    exact l₀
  have : u = y := r.right.vertices ⟨l,v⟩
  subst u
  exact r₀

end Wing

private theorem swapKept : keep G H X Y = keep H G Y X := by
  rw [keep,keep,union_comm G,union_comm X]

private theorem extEntry {o : ℕ × Set Space} (m : o ∈ exterior w R ε G H X Y) :
    o.1 ∈ edges w ∧ o.1 ≠ ε ∧ o.2 = edge R o.1 ∩ keep G H X Y := by
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
  exact ⟨(List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2,rfl⟩

private theorem extEdge (t : Net w R V) (e : i ≠ ε) :
    edge (exterior w R ε G H X Y) i = edge R i ∩ keep G H X Y := by
  ext u
  constructor
  · intro h
    obtain ⟨o,m,d,a⟩ := shown.mp h
    change o.1 = i at d
    rw [(extEntry m).2.2,d] at a
    exact a
  intro g
  exact edge_in (e:=(i,edge R i ∩ keep G H X Y))
    (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨active t.toDrawing g.1,decide_eq_true e⟩,rfl⟩) rfl g

private theorem extGraph : showAt all (exterior w R ε G H X Y) ⊆ showAt all R := by
  intro u h
  obtain ⟨o,m,_,a⟩ := shown.mp h
  rw [(extEntry m).2.2] at a
  exact on_graph a.1

private theorem gateMem (t : Net w R V) (e : i ≠ ε) (g : u ∈ edge R i) (h : u ∈ X ∪ Y) :
    u ∈ gates (exterior w R ε G H X Y) X Y :=
  ⟨h,on_graph (R:=exterior w R ε G H X Y) (i:=i) (by rw [extEdge t e]; exact ⟨g,.inr h⟩)⟩

namespace Wing
variable (r : Wing R V ε i j x y p q A B X G)
include r

theorem lands (t : Net w R V) (d : Disjoint Y G) :
    Lands (exterior w R ε G H X Y) G [(i,X),(j,X)] := by
  rintro o m u ⟨a,b⟩
  rw [(extEntry m).2.2] at a
  have v : u ∈ X := by
    rcases a.2 with n|g|g
    · exact (n (.inl b)).elim
    · exact g
    exact (disjoint_left.mp d g b).elim
  rcases r.contacts ⟨v,on_graph a.1⟩ with h|h
  · have e : i = o.1 := Classical.byContradiction fun ne =>
      r.left.regular (t.simple _ _ ne ⟨r.left.sub r.left.route.ends.2.1,h ▸ a.1⟩)
    exact edge_in (e:=(i,X)) (by simp) e v
  have eq : u = q := h
  have e : j = o.1 := Classical.byContradiction fun ne =>
    r.right.regular (t.simple _ _ ne ⟨r.right.sub r.right.route.ends.2.1,eq ▸ a.1⟩)
  exact edge_in (e:=(j,X)) (by simp) e v

theorem span (t : Net w R V) (i₀ : i ≠ ε) (j₀ : j ≠ ε) :
    interval (V \ edge R ε ∪ gates (exterior w R ε G H X Y) X Y) X := by
  refine ⟨p,.inr (gateMem t i₀ (r.left.sub r.left.route.ends.2.1) (.inl r.rim.ends.1)),
    q,.inr (gateMem t j₀ (r.right.sub r.right.route.ends.2.1) (.inl r.rim.ends.2.1)),
    r.rim.parts.1,?_⟩
  intro u h z
  have g : u ∈ showAt all R := by
    rcases z with z|z
    · obtain ⟨⟨k,b,c⟩,_,l⟩ := t.vertices _ z.1
      exact on_graph ((l k).mpr (by simp [labels]))
    exact extGraph z.2
  exact r.contacts ⟨h,g⟩

end Wing

/-- At each old endpoint one either removes an initial arc or retains
the vertex itself. -/
def toe (F : ℕ → Space → Set Space) (E : Set Space) (i : ℕ) (u : Space) :=
  if u ∈ E then F i u else {u}

namespace Band
variable (r : Band R V α δ β γ ε x y a d b c F X Y G H)
  (t : Net w R V) (s : Step w (zip α δ β γ ε n) v l)
local notation "O" => exterior w R ε G H X Y
local notation "M" => edge R ε
local notation "K" => keep G H X Y
local notation "J" => Max.max (SDiff.sdiff V M) (gates O X Y)
local notation "L" => toe F M
local notation "N" => Max.max V (Max.max G H)
local notation "R₀" => stubs O α δ β γ ε (F α x) (F δ y) (F β x) (F γ y) M

private theorem distinct (s : Step w (zip α δ β γ ε n) v l) :
    α ≠ ε ∧ δ ≠ ε ∧ β ≠ ε ∧ γ ≠ ε := by
  have h := s.apart
  simp [zip] at h
  grind

include r

private theorem endpoints : x ∈ M ∧ y ∈ M ∧ x ≠ y := ends_of_strand r.mark.1

include t in
private theorem avoids : Disjoint (V \ M) (G ∪ H) := by
  apply disjoint_left.mpr
  rintro u ⟨v,g⟩
  obtain ⟨⟨k,b,c⟩,_,l⟩ := t.vertices _ v
  have uR := on_graph ((l k).mpr (by simp [labels]))
  have i := r.endpoints
  rintro (m|m)
  · exact g (r.west.vertices i.1 i.2.1 ⟨⟨m,v⟩,uR⟩)
  exact g (r.east.vertices i.1 i.2.1 ⟨⟨m,v⟩,uR⟩)

include t s in
private theorem separate : Disjoint X H ∧ Disjoint Y G := by
  obtain ⟨i,j,k,m⟩ := distinct s
  exact ⟨r.west.noMark t i j r.seam,r.east.noMark t k m ((inter_comm ..).trans r.seam)⟩

private theorem atEnd (m : u ∈ V) (e : u ∈ edge R i) (j : i ≠ ε) (o : u ∈ M) :
    (u = x ∧ i = α) ∨ (u = x ∧ i = β) ∨ (u = y ∧ i = δ) ∨ (u = y ∧ i = γ) := by
  rcases r.mark.2 _ o m with rfl|rfl
  · have h := (r.first _).mp e
    simp [labels] at h
    grind
  have h := (r.last _).mp e
  simp [labels] at h
  grind

include t s in
private theorem tip (m : u ∈ V) (e : u ∈ edge R i) (j : i ≠ ε) :
    ∃ p, PrefixArc u p (L i u) ∧ L i u ⊆ edge R i ∩ N ∧
      L i u ∩ K = {p} ∧ p ∈ J ∧ (∀ z ∈ L i u, z ∈ V → z = u) := by
  by_cases f : u ∈ M
  · rw [toe,ite_eq_left f]
    have cut {v o : Space} {A D : Set Space} (a : Stub R V i v o A D)
        (s : D ⊆ G ∪ H) (k : A ∩ (X ∪ Y) = {o}) :
        ∃ p, PrefixArc v p A ∧ A ⊆ edge R i ∩ N ∧ A ∩ K = {p} ∧
          p ∈ J ∧ (∀ z ∈ A, z ∈ V → z = v) := by
      have g : o ∈ X ∪ Y := ((show A ∩ (X ∪ Y) = {o} from k).symm.subset
        (mem_singleton o)).2
      refine ⟨o,.inr a.route,fun _ h => ⟨a.sub h,.inr (s (a.inside h))⟩,?_,
        .inr (gateMem t j (a.sub a.route.ends.2.1) g),fun _ h l => a.vertices ⟨h,l⟩⟩
      rw [← k]
      exact Subset.antisymm (fun _ z => ⟨z.1,z.2.resolve_left
        (fun h => h (s (a.inside z.1)))⟩) (fun _ z => ⟨z.1,.inr z.2⟩)
    have no := r.separate t s
    have left := r.west.touch (r.apart.mono subset_union_left subset_union_left)
    have right := r.east.touch (r.apart.mono subset_union_right subset_union_right)
    have low {A} (a : A ⊆ G) : A ∩ (X ∪ Y) = A ∩ X :=
      Subset.antisymm (fun _ z => ⟨z.1,z.2.resolve_right (fun h => disjoint_left.mp no.2 h
        (a z.1))⟩) (fun _ z => ⟨z.1,.inl z.2⟩)
    have high {A} (a : A ⊆ H) : A ∩ (X ∪ Y) = A ∩ Y :=
      Subset.antisymm (fun _ z => ⟨z.1,z.2.resolve_left (fun h => disjoint_left.mp no.1 h
        (a z.1))⟩) (fun _ z => ⟨z.1,.inr z.2⟩)
    rcases r.atEnd m e j f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact cut r.west.left subset_union_left ((low r.west.left.inside).trans left.1)
    · exact cut r.east.left subset_union_right ((high r.east.left.inside).trans right.1)
    · exact cut r.west.right subset_union_left ((low r.west.right.inside).trans left.2)
    exact cut r.east.right subset_union_right ((high r.east.right.inside).trans right.2)
  rw [toe,ite_eq_right f]
  have q : u ∈ K := .inl (disjoint_left.mp (r.avoids t) ⟨m,f⟩)
  exact ⟨_,.inl ⟨rfl,rfl⟩,singleton_subset_iff.mpr ⟨e,.inl m⟩,
    inter_eq_left.mpr (singleton_subset_iff.mpr q),.inl ⟨m,f⟩,fun _ h _ => h⟩

include t s in
private theorem disjointTips (m : p ∈ V) (e : p ∈ edge R i) (n : q ∈ V) (f : q ∈ edge R i)
    (j : i ≠ ε) (ne : p ≠ q) : Disjoint (L i p) (L i q) := by
  obtain ⟨_,_,_,_,_,vp⟩ := r.tip t s m e j
  obtain ⟨_,_,_,_,_,vq⟩ := r.tip t s n f j
  by_cases h : p ∈ M
  · by_cases k : q ∈ M
    · rw [toe,ite_eq_left h,toe,ite_eq_left k]
      have a : Disjoint (F α x ∪ F β x) (F δ y ∪ F γ y) := r.apart
      rcases r.atEnd m e j h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases r.atEnd n f j k with ⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩ <;>
        simp only [disjoint_left,mem_union] at a ⊢ <;> grind
    rw [show L i q = {q} by simp only [toe,ite_eq_right k]]
    exact disjoint_singleton_right.mpr (fun z => ne (vp _ z n).symm)
  rw [show L i p = {p} by simp only [toe,ite_eq_right h]]
  exact disjoint_singleton_left.mpr (fun z => ne (vq _ z m))

include t s in
private theorem cover (e : u ∈ edge R i) (j : i ≠ ε) (m : u ∈ N) :
    ∃ p ∈ V, p ∈ edge R i ∧ u ∈ L i p := by
  by_cases g : u ∈ V
  · obtain ⟨_,p,_⟩ := r.tip t s g e j
    exact ⟨_,g,e,p.ends.1⟩
  have reach {k : ℕ} {z p : Space} {D : Set Space}
      (h : Stub R V k z p (F k z) D) (q : z ∈ M) (l : u ∈ F k z) :
      ∃ p ∈ V, p ∈ edge R i ∧ u ∈ L i p := by
    have d : i = k := Classical.byContradiction fun ne => g (t.simple _ _ ne ⟨e,h.sub l⟩)
    subst i
    exact ⟨_,h.base,h.sub h.route.ends.1,by rw [toe,ite_eq_left q]; exact l⟩
  have h : u ∉ M := fun o => g (t.simple _ _ j ⟨e,o⟩)
  rcases m with k|k|k
  · exact (g k).elim
  · rcases (r.west.trace.subset ⟨k,on_graph e⟩).resolve_left h with l|l
    · exact reach r.west.left r.endpoints.1 l
    exact reach r.west.right r.endpoints.2.1 l
  rcases (r.east.trace.subset ⟨k,on_graph e⟩).resolve_left h with l|l
  · exact reach r.east.left r.endpoints.1 l
  exact reach r.east.right r.endpoints.2.1 l

include t s in
/-- Each original arc is chopped just once. Neither the other labels
at a vertex nor the label of a port at the opposite end must be fresh. -/
theorem chopped (j : i ≠ ε)
    (e : ∃ p ∈ V, ∃ q ∈ V, Line p q (edge R i) ∧ Ends V R i p q) :
    Wires (edge O i) ∧ CellTree (edge O i) ∧ interval J (edge O i) ∧
      (edge O i \ V).Nonempty := by
  obtain ⟨p,v,q,z,l,g⟩ := e
  obtain ⟨i₀,i₁,ne⟩ := l.ends
  obtain ⟨p',a,b,c,d,_⟩ := r.tip t s v i₀ j
  obtain ⟨q',a',b',c',d',_⟩ := r.tip t s z i₁ j
  have u : edge R i ∩ N = L i p ∪ L i q := by
    refine Subset.antisymm ?_ (union_subset b b')
    rintro x ⟨w,k⟩
    obtain ⟨y,f,i,e⟩ := r.cover t s w j k
    rcases g.2 _ i f with rfl|rfl
    · exact .inl e
    exact .inr e
  obtain ⟨run,ends⟩ := middle l a a' (b.trans inter_subset_left) (b'.trans inter_subset_left)
    (r.disjointTips t s v i₀ z i₁ j ne) u c c' (fun _ h => .inl (fun n => h (.inr n)))
  rw [extEdge t j]
  obtain ⟨path,wire,cells⟩ := run.parts
  refine ⟨wire,cells,⟨_,d,_,d',path,fun u h k => ends _ h ?_⟩,?_⟩
  · rcases k with k|k
    · exact .inl k.1
    exact .inr (k.1.imp (fun g => r.west.border g) (fun g => r.east.border g))
  obtain ⟨f,_,inj,rfl,rfl,rfl'⟩ := path
  have c₀ : (0:ℝ) ∈ Icc (-1) 1 := by norm_num
  have e₀ : f 0 ∈ edge R i ∩ K := rfl' ▸ mem_image_of_mem f c₀
  refine ⟨_,e₀,fun k => ?_⟩
  rcases ends _ e₀ (.inl k) with h|h
  · exact (by norm_num : (0:ℝ) ≠ -1) (inj c₀ (by norm_num) h)
  exact zero_ne_one (inj c₀ (by norm_num) h)

include t s in
theorem matching (I : Ink) : showAt I R₀ = showAt I R := by
  ext u
  constructor
  · intro h
    obtain ⟨o,m,k,l⟩ := shown.mp h
    simp only [stubs,List.mem_cons] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|m
    · exact seen_iff.mpr ⟨_,k,r.west.left.sub l⟩
    · exact seen_iff.mpr ⟨_,k,r.west.right.sub l⟩
    · exact seen_iff.mpr ⟨_,k,r.east.left.sub l⟩
    · exact seen_iff.mpr ⟨_,k,r.east.right.sub l⟩
    · exact seen_iff.mpr ⟨_,k,l⟩
    rw [(extEntry m).2.2] at l
    exact seen_iff.mpr ⟨_,k,l.1⟩
  intro h
  obtain ⟨i,v,e⟩ := seen_iff.mp h
  refine seen_iff.mpr ⟨_,v,?_⟩
  by_cases f : i = ε
  · subst i
    exact stub_core _ _ _ _ _ _ _ _ _ _ _ e
  by_cases j : u ∈ G ∪ H
  · obtain ⟨p,yv,i₀,k⟩ := r.cover t s e f (.inr j)
    have m : p ∈ M := by
      by_contra b
      rw [toe,ite_eq_right b] at k
      exact disjoint_left.mp (r.avoids t) ⟨yv,b⟩ ((show u = p from k) ▸ j)
    rw [toe,ite_eq_left m] at k
    rcases r.atEnd yv i₀ f m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact edge_in (e:=(i,F i p)) (by simp [stubs]) rfl k
    · exact edge_in (e:=(i,F i p)) (by simp [stubs]) rfl k
    · exact edge_in (e:=(i,F i p)) (by simp [stubs]) rfl k
    exact edge_in (e:=(i,F i p)) (by simp [stubs]) rfl k
  apply old_edge
  rw [extEdge t f]
  exact ⟨e,.inl j⟩

variable (poly : ∀ i ∈ edges w, ∃ p ∈ V, ∃ q ∈ V, Line p q (edge R i) ∧ Ends V R i p q)

include t s poly in
theorem drawn : Curves R₀ ∧ Uses w R₀ := by
  have u : Curves O := by
    intro o m
    obtain ⟨f,g,k⟩ := extEntry m
    have l := (r.chopped t s g (poly _ f)).1
    rw [extEdge t g] at l
    rw [k]
    exact ⟨l,fun x a => (t.curves.arc _).2 x a.1⟩
  have arc {i u v A D} (a : Stub R V i u v A D) : Wires A ∧ OnSphere A :=
    ⟨a.route.parts.2.1,fun x h => (t.curves.arc _).2 x (a.sub h)⟩
  have h := (u.add (t.curves.arc ε) ε).add (arc r.east.right) γ
  refine ⟨((h.add (arc r.east.left) β).add (arc r.west.right) δ).add (arc r.west.left) α,?_⟩
  have name {i u v A D} (a : Stub R V i u v A D) : i ∈ edges w :=
    active t.toDrawing (a.sub a.route.ends.1)
  intro o m
  simp only [stubs,List.mem_cons] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|m
  · exact name r.west.left
  · exact name r.west.right
  · exact name r.east.left
  · exact name r.east.right
  · exact active t.toDrawing r.endpoints.1
  exact (extEntry m).1

omit r in
private theorem reverse : exterior w R ε H G Y X = O := by
  unfold exterior
  rw [swapKept (G:=H) (H:=G) (X:=Y) (Y:=X)]

include t s poly in
theorem eye : Eye w O α δ β γ ε (F α x) (F δ y) (F β x) (F γ y) M X Y G H V := by
  obtain ⟨p,q⟩ := r.separate t s
  have a : ε ∈ edges w := active t.toDrawing r.endpoints.1
  have m := r.matching t s all
  have dense := r.west.dense
  have dense' := r.east.dense
  rw [← m] at dense dense'
  have h : Lands O H [(β,Y),(γ,Y)] := by
    rw [← reverse]
    exact r.east.lands t p
  have z : Zip O α δ β γ X Y (F α x ∪ F δ y) (F β x ∪ F γ y) G H M :=
    ⟨r.west.panel.tree,r.east.panel.tree,by rw [r.seam]; exact t.cells _ a,
      r.west.rim.parts.2.2,r.east.rim.parts.2.2,r.west.border,r.east.border,
      union_subset r.west.left.inside r.west.right.inside,
      union_subset r.east.left.inside r.east.right.inside,
      r.seam.symm.subset,p,q,r.west.lands t q,h⟩
  exact ⟨z,⟨r.west.rim.parts.2.1,fun _ g => r.west.panel.unit _ (r.west.border g)⟩,
    ⟨r.east.rim.parts.2.1,fun _ g => r.east.panel.unit _ (r.east.border g)⟩,
    ⟨r.west.panel.flat,r.west.panel.unit⟩,⟨r.east.panel.flat,r.east.panel.unit⟩,
    r.seam.subset,fun _ k => (extEntry k).2.1,
    fun i k b => (r.chopped t s b (poly i k)).2.2.2,
    ⟨_,r.west.left.route.ends.2.1,r.west.left.regular⟩,
    ⟨_,r.east.left.route.ends.2.1,r.east.left.regular⟩,dense,dense'⟩

include t s poly in
theorem trim : Trim w O V α δ β γ ε M X Y G H := by
  obtain ⟨i,j,k,l⟩ := distinct s
  have b : Disjoint V (gates O X Y) := by
    apply disjoint_left.mpr
    rintro u g ⟨h,q⟩
    have l := extGraph q
    rcases h with h|h
    · rcases r.west.contacts ⟨h,l⟩ with rfl|a'
      · exact r.west.left.regular g
      exact r.west.right.regular ((show u = d from a') ▸ g)
    rcases r.east.contacts ⟨h,l⟩ with rfl|a'
    · exact r.east.left.regular g
    exact r.east.right.regular ((show u = c from a') ▸ g)
  have a : interval J Y := by
    have eq : gates O X Y = gates (exterior w R ε H G Y X) Y X := by
      rw [reverse,gates,gates,union_comm X Y]
    rw [eq]
    exact r.east.span t k l
  refine ⟨r.avoids t,b,r.west.span t i j,a,?_,?_,?_,?_,?_⟩
  · intro i g j
    obtain ⟨_,cells,seg,_⟩ := r.chopped t s j (poly i g)
    exact ⟨cells,seg⟩
  · rw [extEdge t i]
    exact ⟨_,r.west.rim.ends.1,r.west.left.sub r.west.left.route.ends.2.1,
      .inr (.inl r.west.rim.ends.1)⟩
  · rw [extEdge t j]
    exact ⟨_,r.west.rim.ends.2.1,r.west.right.sub r.west.right.route.ends.2.1,
      .inr (.inl r.west.rim.ends.2.1)⟩
  · rw [extEdge t k]
    exact ⟨_,r.east.rim.ends.1,r.east.left.sub r.east.left.route.ends.2.1,
      .inr (.inr r.east.rim.ends.1)⟩
  rw [extEdge t l]
  exact ⟨_,r.east.rim.ends.2.1,r.east.right.sub r.east.right.route.ends.2.1,
    .inr (.inr r.east.rim.ends.2.1)⟩

include t s in
private theorem keepAll : showAt all O = showAt all R ∩ K := by
  ext u
  constructor
  · intro h
    obtain ⟨o,m,_,k⟩ := shown.mp h
    rw [(extEntry m).2.2] at k
    exact ⟨on_graph k.1,k.2⟩
  rintro ⟨h,k⟩
  obtain ⟨i,a,l⟩ := seen_iff.mp h
  have ne : i ≠ ε := by
    rintro rfl
    obtain ⟨g,h⟩ := r.seam.symm.subset l
    rcases k with o|o|o
    · exact o (.inl g)
    · exact disjoint_left.mp (r.separate t s).1 o h
    exact disjoint_left.mp (r.separate t s).2 o g
  exact seen_iff.mpr ⟨i,a,by rw [extEdge t ne]; exact ⟨l,k⟩⟩

include t s in
private theorem corners :
    (G ∪ H) ∩ V = M ∩ ((F α x ∪ F δ y) ∪ (F β x ∪ F γ y)) := by
  ext u
  constructor
  · rintro ⟨g,h⟩
    have l : u ∈ M := Classical.byContradiction fun k => disjoint_left.mp
      (r.avoids t) ⟨h,k⟩ g
    refine ⟨l,.inl ?_⟩
    rcases r.mark.2 _ l h with rfl|rfl
    · exact .inl r.west.left.route.ends.1
    exact .inr r.west.right.route.ends.1
  rintro ⟨h,k⟩
  refine ⟨.inl (r.seam.symm.subset h).1,?_⟩
  obtain ⟨i,j,k',l⟩ := distinct s
  rcases k with (g|g)|(g|g)
  · exact t.simple _ _ i ⟨r.west.left.sub g,h⟩
  · exact t.simple _ _ j ⟨r.west.right.sub g,h⟩
  · exact t.simple _ _ k' ⟨r.east.left.sub g,h⟩
  exact t.simple _ _ l ⟨r.east.right.sub g,h⟩

end Band

theorem mountedEnds (d : Prescribed.PlaneDrawing P w U) (m : Prescribed.Positioned h P R)
    (i : ℕ) (l : i ∈ edges w) :
    ∃ p ∈ Prescribed.put h '' U, ∃ q ∈ Prescribed.put h '' U,
      Line p q (edge R i) ∧ Ends (Prescribed.put h '' U) R i p q := by
  obtain ⟨x,g,y,k,e,a⟩ := d.arcs i l
  have f := Line.mounted e m.pos (m.box (· = i))
  have j : edge R i = Prescribed.put h '' Prescribed.traceEdge P i := m.matching _
  simp only [Ends,j]
  refine ⟨_,mem_image_of_mem _ g,_,mem_image_of_mem _ k,f,f.parts.1,?_⟩
  rintro _ ⟨u,l,rfl⟩ ⟨z,b,v⟩
  have j := m.fits.inj m.pos (d.subset b) (Prescribed.trace_sub _ _ l) v
  rcases a u l (j ▸ b) with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

/-- The prescribed lift can be resplit without changing the trace of any
set of labels. The chart hypothesis refers to the board of this very cut. -/
theorem Ribbon.neighborhood (r : Ribbon w R (Prescribed.put h '' U) z Q E)
    (d : Prescribed.PlaneDrawing P w U) (m : Prescribed.Positioned h P R)
    (t : Net w R (Prescribed.put h '' U)) (s : Step w z v l)
    (charts : Strip Q (Prescribed.put h '' U) E) :
    ∃ R', (∀ I, showAt I R' = showAt I R) ∧ Curves R' ∧ Uses w R' ∧
      Neighborhood w R' (Prescribed.put h '' U) z Q E := by
  cases r with
  | placed b =>
    obtain ⟨c,u⟩ := b.drawn t s (mountedEnds d m)
    exact ⟨_,b.matching t s,c,u,.cut (b.eye t s (mountedEnds d m))
      (b.trim t s (mountedEnds d m)) charts⟩

/-- A ribbon with its closed disk, old boundary arcs and new boundary
arcs exposed as indices for local coordinate constructions. -/
inductive Ribbon.Shape : Web → Sketch → Set Space → Patch → Board →
    Set Space → Set Space → Set Space → Set Space → Prop
  | placed {w : Web} {R : Sketch} {V : Set Space} {α δ β γ ε n : ℕ}
      {x y a d b c : Space} {F : ℕ → Space → Set Space} {X Y G H : Set Space}
      (r : Band R V α δ β γ ε x y a d b c F X Y G H) :
      Ribbon.Shape w R V (zip α δ β γ ε n)
        (wings (exterior w R ε G H X Y) α β ε X Y
          (F α x ∪ F δ y) (F β x ∪ F γ y) G H (edge R ε)) (edge R ε)
        (G ∪ H) ((F α x ∪ F δ y) ∪ (F β x ∪ F γ y)) (X ∪ Y)

theorem Ribbon.Shape.ribbon (r : Ribbon.Shape w R V z Q E D X Y) : Ribbon w R V z Q E := by
  cases r with
  | placed b => exact .placed b

theorem Ribbon.shape (r : Ribbon w R V z Q E) :
    ∃ D X Y, Ribbon.Shape w R V z Q E D X Y := by
  cases r with
  | placed b => exact ⟨_,_,_,.placed b⟩

private theorem allCons (R : Sketch) (i : ℕ) (S : Set Space) :
    showAt all ((i,S) :: R) = S ∪ showAt all R := by
  rw [showAt,lit (show all i from trivial)]

theorem Ribbon.Shape.geometry (r : Ribbon.Shape w R V z Q E D X Y) (t : Net w R V)
    (s : Step w z v l) :
    showAt all Q.panel = D ∧ showAt all Q.outer = showAt all R ∧
    showAt all Q.inner = (showAt all R ∩ (Dᶜ ∪ Y)) ∪ Y ∧
    D ∩ showAt all R = E ∪ X ∧ (showAt all R ∩ Y) ⊆ X ∧ Disjoint E Y ∧
    D ∩ V = E ∩ X ∧ E ⊆ D ∧ X ⊆ D ∧ Y ⊆ D := by
  cases r with
  | @placed α δ β γ ε n x y a d b c F X Y G H r =>
    have e : edge R ε ⊆ G ∪ H := fun _ u => .inl (r.seam.symm.subset u).1
    have j : X ∪ Y ⊆ G ∪ H := union_subset_union r.west.border r.east.border
    have i : Disjoint (edge R ε) (X ∪ Y) := by
      apply disjoint_left.mpr
      rintro u h (k|k)
      · exact disjoint_left.mp (r.separate t s).1 k (r.seam.symm.subset h).2
      exact disjoint_left.mp (r.separate t s).2 k (r.seam.symm.subset h).1
    have k : (G ∪ H) ∩ showAt all R =
        edge R ε ∪ ((F α x ∪ F δ y) ∪ (F β x ∪ F γ y)) := by
      rw [union_inter_distrib_right,r.west.trace,r.east.trace]
      ext u
      simp only [mem_union]
      tauto
    refine ⟨?_,?_,?_,k,?_,i,r.corners t s,e,?_,j⟩
    · simp only [wings,allCons,showAt,lit (show all β from trivial),union_empty]
    · rw [← r.matching t s all]
      simp only [wings,stubs,allCons,union_assoc]
    · simp only [wings,allCons,r.keepAll t s,keep]
      rw [← union_assoc,union_comm]
    · rintro u ⟨h,g⟩
      exact (k.subset ⟨j g,h⟩).resolve_left (fun z => disjoint_left.mp i z g)
    exact union_subset_union (union_subset r.west.left.inside r.west.right.inside)
      (union_subset r.east.left.inside r.east.right.inside)

theorem Ribbon.Shape.closed (r : Ribbon.Shape w R V z Q E D X Y) :
    PL.Polyhedral D ∧ PL.Polyhedral X ∧ PL.Polyhedral Y := by
  cases r with
  | placed b =>
    exact ⟨.join b.west.panel.flat b.east.panel.flat,
      .join (.join b.west.left.route.parts.2.1.poly b.west.right.route.parts.2.1.poly)
        (.join b.east.left.route.parts.2.1.poly b.east.right.route.parts.2.1.poly),
      .join b.west.rim.parts.2.1.poly b.east.rim.parts.2.1.poly⟩

private theorem Wing.graph (r : Wing R V ε i j x y p q A B X G) :
    A ∪ B ⊆ showAt all R := by
  rintro u (k|k)
  · exact on_graph (r.left.sub k)
  exact on_graph (r.right.sub k)

theorem Ribbon.Shape.points (r : Ribbon.Shape w R V z Q E D X Y)
    (t : Net w R V) (s : Step w z v l) : (X ∩ Y).Finite ∧ (E ∩ X).Finite := by
  cases r with
  | @placed α δ β γ ε n x y a d b c F X Y G H r =>
    rw [← r.corners t s]
    refine ⟨?_,t.finite.inter_of_right _⟩
    have ends : ({a,d} ∪ ({b,c} : Set Space)).Finite :=
      ((finite_singleton d).insert a).union ((finite_singleton c).insert b)
    refine ends.subset ?_
    rintro u ⟨g,k⟩
    have h := union_subset r.west.graph r.east.graph g
    rcases k with k|k
    · exact .inl (r.west.contacts ⟨k,h⟩)
    exact .inr (r.east.contacts ⟨k,h⟩)

theorem Line.profile (a : Line x y S) : Directions.Profile x y S := by
  induction a with
  | straight e => exact Directions.segment e
  | glue h k m i j => exact i.glue j m h.ends.1 k.ends.2.1

private theorem addSingle (t : Directions.Single S x) (a : PL.Polyhedral S)
    (b : PL.Polyhedral T) (c : x ∉ T) : Directions.Single (S ∪ T) x := by
  unfold Directions.Single
  rw [cone_union a b,absent b c,union_empty]
  exact t

private theorem Wing.profile (r : Wing R V ε i j x y p q A B X G)
    (k : Disjoint A B) (a : u ∈ X) (h : u ∈ showAt all R) :
    Directions.Single (A ∪ B) u ∧ Directions.Single X u := by
  have l := r.left.route.profile
  have b := r.right.route.profile
  rcases r.contacts ⟨a,h⟩ with s|s
  · subst u
    exact ⟨addSingle l.last l.poly b.poly
      (disjoint_left.mp k r.left.route.ends.2.1),r.rim.profile.first⟩
  have : u = q := s
  subst u
  rw [union_comm]
  exact ⟨addSingle b.last b.poly l.poly
    (disjoint_left.mp k.symm r.right.route.ends.2.1),r.rim.profile.last⟩

/-- At a cut both the shortened old graph inside the disk and the new
rim have a single direction. -/
theorem Ribbon.Shape.split (r : Ribbon.Shape w R V z Q E D X Y)
    (t : Net w R V) (s : Step w z v l) {x : Space} (m : x ∈ X ∩ Y) :
    Directions.Single X x ∧ Directions.Single Y x := by
  cases r with
  | @placed α δ β γ ε n u v a d b c F X Y G H r =>
    have w := PL.Polyhedral.join r.west.left.route.parts.2.1.poly r.west.right.route.parts.2.1.poly
    have e := PL.Polyhedral.join r.east.left.route.parts.2.1.poly r.east.right.route.parts.2.1.poly
    have f := r.west.rim.parts.2.1.poly
    have g := r.east.rim.parts.2.1.poly
    have k := union_subset r.west.graph r.east.graph m.1
    obtain ⟨p,q⟩ := r.separate t s
    rcases m.2 with l|l
    · have z := disjoint_left.mp p l
      obtain ⟨j,i⟩ := r.west.profile (r.apart.mono subset_union_left subset_union_left) l k
      exact ⟨addSingle j w e (fun h => z (union_subset r.east.left.inside r.east.right.inside h)),
        addSingle i f g (fun h => z (r.east.border h))⟩
    have z := disjoint_left.mp q l
    obtain ⟨j,i⟩ := r.east.profile (r.apart.mono subset_union_right subset_union_right) l k
    rw [union_comm,union_comm X Y]
    exact ⟨addSingle j e w (fun h => z (union_subset r.west.left.inside r.west.right.inside h)),
      addSingle i g f (fun h => z (r.west.border h))⟩

theorem Ribbon.Shape.remainder (r : Ribbon.Shape w R (Prescribed.put h '' U) z Q E D X Y)
    (d : Prescribed.PlaneDrawing P w U) (m : Prescribed.Positioned h P R)
    (t : Net w R (Prescribed.put h '' U)) (s : Step w z v l) :
    PL.Polyhedral (showAt all R ∩ (Dᶜ ∪ Y)) ∧ ∃ i, E = edge R i := by
  cases r with
  | placed b =>
    obtain ⟨c,_⟩ := b.drawn t s (mountedEnds d m)
    refine ⟨?_,_,rfl⟩
    rw [← show _ = showAt all R ∩ ((_ ∪ _)ᶜ ∪ (_ ∪ _)) from b.keepAll t s]
    exact (c.tail.tail.tail.tail.tail.part all).1.poly

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice.Ports
