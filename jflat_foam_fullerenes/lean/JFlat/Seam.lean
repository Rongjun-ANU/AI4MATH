/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedLift

/-! Incidence along the singular graph of a regular half-foam.
A boundary star records all the global facets on its three open
edges. An internal node gives four stars, one for each vertex of
its tetrahedral link. Along a seam we use the actual closures of
the connected components of the regular locus. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Set Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Film.Boundary
open PL (Space atLevel)
open scoped Classical

variable {w : Web} {V : View w} {A : Rep V} {a b c : Paint}

namespace Seam
variable {X : Type}

/-- The three colors occur on the indicated components. -/
def Full (f : X → ℕ) (s : Set X) := ∀ k < 3, ∃ C ∈ s, f C = k

theorem three {f : X → ℕ} {x y z : X} (p : Full f {x,y,z}) :
    f x + f y + f z = 3 ∧ f x ≠ f y ∧ f x ≠ f z ∧ f y ≠ f z := by
  have h₀ := p 0 (by decide)
  have h₁ := p 1 (by decide)
  have h₂ := p 2 (by decide)
  simp at h₀ h₁ h₂
  omega

theorem unique {f : X → ℕ} {s : Set X} (p : Full f s)
    (limit : ∃ x y z, s ⊆ {x,y,z}) : InjOn f s := by
  obtain ⟨x,y,z,h⟩ := limit
  have q : Full f {x,y,z} := by
    intro k hk
    obtain ⟨t,ht,m⟩ := p k hk
    exact ⟨t,h ht,m⟩
  obtain ⟨_,xy,xz,yz⟩ := three q
  intro i hi j hj e
  have u := h hi
  have v := h hj
  simp at u v
  grind

def around (A : Rep V) (x : Space) : Set (Components A.regular) :=
  {C | x ∈ closure C.val}

theorem full (f : A.Painting w a) {x : Space} (m : x ∈ A.seams) :
    Full f.val (around A x) := by
  let _ := A.finite
  intro k hk
  have h : Cellular.nearColor f.val k ⊆ Spherical.Fixed.band f.val (· = k) := by
    refine closure_minimal ?_ (closed_band _ _)
    rintro y ⟨n,p⟩
    exact mem_iUnion.mpr ⟨⟨atom n,p⟩,subset_closure (mem_connectedComponentIn n)⟩
  obtain ⟨⟨C,t⟩,u⟩ := mem_iUnion.mp (h (f.property.2.1 x m k hk))
  exact ⟨C,u,t⟩

/-- A connected part of a seam away from the tetrahedral points.
The three local pages can belong to fewer than three global facets. -/
structure Segment (A : Rep V) where
  trace : Set Space
  within : trace ⊆ A.seams
  connected : IsPreconnected trace
  pages : ∀ x ∈ trace, ∃ C D E, around A x ⊆ {C,D,E}
  start : trace
  stop : trace

namespace Segment
variable (p : Segment A)

/-- A color can only change its incident component by having two
components of that color present at the same point. -/
theorem same (f : A.Painting w a) (x y : p.trace) : around A x = around A y := by
  let _ := A.finite
  suffices h : ∀ u v : p.trace, around A u ⊆ around A v from
    Subset.antisymm (h x y) (h y x)
  intro u v C hC
  let B := Spherical.Fixed.band (id : Components A.regular → _) (fun D => D ≠ C ∧ f.val D = f.val C)
  have cover : p.trace ⊆ closure C.val ∪ B := by
    intro t ht
    obtain ⟨D,m,e⟩ := full f (p.within ht) _ (f.property.1 C)
    by_cases q : D = C
    · subst D
      exact .inl m
    exact .inr (mem_iUnion.mpr ⟨⟨D,q,e⟩,m⟩)
  by_contra miss
  obtain ⟨z,hz,uC,uB⟩ := isPreconnected_closed_iff.mp p.connected _ _
    isClosed_closure (show IsClosed B from closed_band _ _) cover
    ⟨u.val,u.property,hC⟩ ⟨v.val,v.property,(cover v.property).resolve_left miss⟩
  obtain ⟨⟨D,d,e⟩,m⟩ := mem_iUnion.mp uB
  exact d (unique (full f (p.within hz)) (p.pages z hz) m uC e)

end Segment

def agrees (f g h : X → ℕ) (s : Set X) : Bool :=
  decide (∀ C ∈ s, f C = g C ∧ f C = h C)

/-- Label the six edges of the tetrahedral link by their
global facets. Opposite edges may have the same label. -/
structure Node (X : Type) where
  ab : X
  ac : X
  ad : X
  bc : X
  bd : X
  cd : X

namespace Node
variable (t : Node X)

def stars : List (Set X) :=
  [{t.ab,t.ac,t.ad}, {t.ab,t.bc,t.bd}, {t.ac,t.bc,t.cd}, {t.ad,t.bd,t.cd}]

theorem opposite {f : X → ℕ} (p : ∀ s ∈ t.stars, Full f s) :
    f t.ab = f t.cd ∧ f t.ac = f t.bd ∧ f t.ad = f t.bc := by
  have u := (three (p {t.ab,t.ac,t.ad} (by simp [stars]))).1
  have v := (three (p {t.ab,t.bc,t.bd} (by simp [stars]))).1
  have w := (three (p {t.ac,t.bc,t.cd} (by simp [stars]))).1
  have z := (three (p {t.ad,t.bd,t.cd} (by simp [stars]))).1
  omega

theorem even {f g h : X → ℕ}
    (pf : ∀ s ∈ t.stars, Full f s) (pg : ∀ s ∈ t.stars, Full g s)
    (ph : ∀ s ∈ t.stars, Full h s) :
    (t.stars.countP (agrees f g h)) % 2 = 0 := by
  obtain ⟨f₁,f₂,f₃⟩ := t.opposite pf
  obtain ⟨g₁,g₂,g₃⟩ := t.opposite pg
  obtain ⟨h₁,h₂,h₃⟩ := t.opposite ph
  have same : ∀ s ∈ t.stars, agrees f g h s ↔ agrees f g h {t.ab,t.ac,t.ad} := by
    intro s hs
    simp only [stars,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl <;>
      simp [agrees,← f₁,← f₂,← f₃,← g₁,← g₂,← g₃,← h₁,← h₂,← h₃,
        and_assoc,and_left_comm,and_comm]
  rw [List.countP_congr (q:=fun _ => agrees f g h {t.ab,t.ac,t.ad}) same]
  cases (agrees f g h {t.ab,t.ac,t.ad}) <;> simp [stars]

end Node

theorem nodes {f g h : X → ℕ} (ts : List (Node X))
    (p : ∀ s ∈ ts.flatMap Node.stars, Full f s ∧ Full g s ∧ Full h s) :
    ((ts.flatMap Node.stars).countP (agrees f g h)) % 2 = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons] at p ⊢
    have u := t.even (f:=f) (g:=g) (h:=h)
      (fun s e => (p s (List.mem_append_left _ e)).1)
      (fun s e => (p s (List.mem_append_left _ e)).2.1)
      (fun s e => (p s (List.mem_append_left _ e)).2.2)
    have v := ih (fun s e => p s (List.mem_append_right _ e))
    rw [List.countP_append]
    omega

/-- Actual facets on the regular points of the three labelled edges. -/
def border (A : Rep V) (i : Fin w.length) : Set (Components A.regular) :=
  {C | ∃ e ∈ labels w[i.val]!, ∃ u ∈ Prescribed.traceEdge (prescription V) e,
    ∃ m : atLevel u 1 ∈ A.regular, atom m = C}

def Visible (A : Rep V) :=
  ∀ e ∈ edges w, ∃ u ∈ Prescribed.traceEdge (prescription V) e, atLevel u 1 ∈ A.regular

theorem visible {b : Bool} {m : (w,b) ∈ Disk.marked} (S : Site V m) (A : Rep V) :
    Visible A := by
  intro e he
  obtain ⟨u,v⟩ := S.rim.2.1 e he
  obtain ⟨q,n⟩ := (prescription_rim m S.draw he).mpr v
  refine ⟨u,q,?_⟩
  obtain ⟨F,G,z⟩ := A.extension
  have t : PL.up (atLevel u 1) ∈ Ioo (3/4:ℝ) (5/4) := by
    change (1:ℝ) ∈ Ioo (3/4:ℝ) (5/4)
    norm_num [Set.mem_Ioo]
  rw [← A.parts,← z.body,← z.cut]
  exact ⟨⟨(z.upper _ t).mpr (Prescribed.trace_sub _ _ q),zero_le_one,le_rfl⟩,
    fun h => n ((z.ends _ t).mp h.1)⟩

theorem border_iff (vis : Visible A) (f : A.Painting w a) (g : A.Painting w b)
    (h : A.Painting w c) (i : Fin w.length) :
    agrees f.val g.val h.val (border A i) ↔ (labels w[i.val]!).all fun e =>
      decide (hue a e = hue b e ∧ hue a e = hue c e) := by
  have he (e : ℕ) (l : e ∈ labels w[i.val]!) : e ∈ edges w :=
    Unbounded.edge_iff.mpr ⟨w[i.val]!,by rw [getElem!_pos w i.val i.isLt]; exact List.getElem_mem _,l⟩
  have read (e : ℕ) (l : e ∈ labels w[i.val]!) (u : PL.Plane)
      (t : u ∈ Prescribed.traceEdge (prescription V) e) (v : atLevel u 1 ∈ A.regular) :
      (f.val (atom v) = g.val (atom v) ∧ f.val (atom v) = h.val (atom v)) ↔
        hue a e = hue b e ∧ hue a e = hue c e := by
    rw [f.property.2.2 ⟨e,he e l⟩ u t v,g.property.2.2 ⟨e,he e l⟩ u t v,
      h.property.2.2 ⟨e,he e l⟩ u t v]
  simp only [agrees,decide_eq_true_eq,List.all_eq_true]
  constructor
  · intro p e l
    obtain ⟨u,t,v⟩ := vis e (he e l)
    exact (read e l u t v).mp (p _ ⟨e,l,u,t,v,rfl⟩)
  · rintro p _ ⟨e,l,u,t,v,rfl⟩
    exact (read e l u t v).mpr (p e l)

def Segment.left (p : Segment A) := around A p.start
def Segment.right (p : Segment A) := around A p.stop

/-- Only endpoint incidence data are needed. Record two samples
on each seam interval, one near each end. Closed circles without
nodes can be omitted. The permutation counts with multiplicity,
including intervals returning to the same tetrahedral point. -/
structure Incidence (A : Rep V) where
  arcs : List (Segment A)
  knots : List (Node (Components A.regular))
  ends : ((List.finRange w.length).map (border A) ++ knots.flatMap Node.stars).Perm
    (arcs.map Segment.left ++ arcs.map Segment.right)

namespace Incidence
variable (D : Incidence A)

theorem right_eq (f : A.Painting w a) :
    D.arcs.map Segment.right = D.arcs.map Segment.left :=
  List.map_congr_left fun p _ => p.same f _ _

theorem complete (f : A.Painting w a) (s : Set (Components A.regular))
    (m : s ∈ D.knots.flatMap Node.stars) : Full f.val s := by
  have h := D.ends.mem_iff.mp (List.mem_append_right _ m)
  rw [D.right_eq f,List.mem_append,or_self] at h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact full f (p.within p.start.property)

include D in
theorem parity (f : A.Painting w a) (g : A.Painting w b) (h : A.Painting w c) :
    (((List.finRange w.length).map (border A)).countP (agrees f.val g.val h.val)) % 2 = 0 := by
  have total := D.ends.countP_eq (agrees f.val g.val h.val)
  rw [D.right_eq f,List.countP_append,List.countP_append] at total
  have inside := nodes (f:=f.val) (g:=g.val) (h:=h.val) D.knots fun s m =>
    ⟨D.complete f s m,D.complete g s m,D.complete h s m⟩
  omega

end Incidence

end Seam

/-- Finite incidence data for the singular graph, with regular
points on each labelled boundary edge. -/
structure SeamAtlas (A : Rep V) extends Seam.Incidence A where
  visible : Seam.Visible A

namespace SeamAtlas

def ofSite {d : Bool} {m : (w,d) ∈ Disk.marked} (S : Site V m)
    (D : Seam.Incidence A) : SeamAtlas A :=
  ⟨D,Seam.visible S A⟩

theorem even (D : SeamAtlas A) (f : A.Painting w a)
    (g : A.Painting w b) (h : A.Painting w c) :
    ((List.finRange w.length).filter (fun i => (labels w[i.val]!).all fun e =>
      decide (hue a e = hue b e ∧ hue a e = hue c e))).length % 2 = 0 := by
  have p := D.toIncidence.parity f g h
  rw [List.countP_map] at p
  rw [← List.countP_eq_length_filter]
  refine Eq.trans (congrArg (· % 2) (List.countP_congr ?_)) p
  exact fun i _ => (Seam.border_iff D.visible f g h i).symm

theorem no_triple (D : SeamAtlas A) (ha : Nonempty (A.Painting w a))
    (hb : Nonempty (A.Painting w b)) (hc : Nonempty (A.Painting w c))
    (odd : ((List.finRange w.length).filter (fun i => (labels w[i.val]!).all fun e =>
      decide (hue a e = hue b e ∧ hue a e = hue c e))).length % 2 = 1) : False := by
  obtain ⟨f⟩ := ha
  obtain ⟨g⟩ := hb
  obtain ⟨h⟩ := hc
  exact Nat.zero_ne_one ((D.even f g h).symm.trans odd)

end SeamAtlas

end
end JFlat.Disk.MarkedInput.CutTests
