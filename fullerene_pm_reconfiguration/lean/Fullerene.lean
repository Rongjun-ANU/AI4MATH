-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Bridges
import Fullerene.Belt
import Fullerene.Example
import Fullerene.Arithmetic
import Fullerene.Cases

namespace Fullerene
set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace Belt

/-- Along any route whose endpoints have different flux there is an
    allowed crossing. E can impose extra restrictions on the moves. -/
theorem first_crossing {α : Type} {E : α → α → Prop} {x y : α} {n : Nat}
    (f : α → Nat) (r : Route E x y n) (ne : f x ≠ f y) :
    ∃ a b, E a b ∧ f a ≠ f b := by
  induction r with
  | stop => exact False.elim (ne rfl)
  | @step a b c m h _ ih =>
    by_cases e : f a = f b
    · exact ih (fun z => ne (e.trans z))
    · exact ⟨a,b,h,e⟩

/-- Exact distance between heights 0 and 2k-1 in a layered graph
    supplied with a forward column. -/
theorem cap_distance {α : Type} {E : α → α → Prop} {k : Nat} (hk : 1 ≤ k)
    (f : α → Nat) (edge : ∀ x y, E x y → f y ≤ f x + 1)
    (v : Nat → α) (top : f (v 0) = 0) (bot : f (v (2*k-1)) = 2*k-1)
    (forw : ∀ i, i < 2*k-1 → E (v i) (v (i+1))) :
    (∃ x y, f x = 0 ∧ f y = 2*k-1 ∧ Route E x y (2*k-1)) ∧
    (∀ x y n, f x = 0 → f y = 2*k-1 → Route E x y n → 2*k-1 ≤ n) ∧
    2*(2*k-1)+2 = 4*k := by
  refine ⟨⟨_,_,top,bot,column_route v _ forw⟩,?_,by omega⟩
  intro x y n a b r
  have h := height_bound f edge r
  omega

/-- Full cuts let us start at a top port. Every internal vertex
    has a next edge (a ring edge for black, a cut edge for white). -/
theorem full_distance {α : Type} {E : α → α → Prop} {k : Nat} (hk : 2 ≤ k)
    (f : α → Nat) (edge : ∀ x y, E x y → f y ≤ f x + 1)
    (port : ∃ x y, f x = 0 ∧ f y = 1 ∧ E x y)
    (full : ∀ x, 1 ≤ f x → f x < 2*k-1 → ∃ y, E x y ∧ f y = f x + 1) :
    (∃ x y, f x = 0 ∧ f y = 2*k-1 ∧ Route E x y (2*k-1)) ∧
    (∀ x y n, f x = 0 → f y = 2*k-1 → Route E x y n → 2*k-1 ≤ n) ∧
    2*(2*k-1)+2 = 4*k := by
  have go : ∀ r x, 1 ≤ f x → f x + r = 2*k-1 →
      ∃ y, f y = 2*k-1 ∧ Route E x y r := by
    intro r
    induction r with
    | zero =>
      intro x _ a
      exact ⟨x,by omega,.stop _⟩
    | succ r ih =>
      intro x h a
      obtain ⟨y,e,fy⟩ := full x h (by omega)
      obtain ⟨z,g,t⟩ := ih y (by omega) (by omega)
      exact ⟨z,g,.step e t⟩
  constructor
  · obtain ⟨x,y,h,j,e⟩ := port
    obtain ⟨z,fz,r⟩ := go (2*k-2) y (by omega) (by omega)
    refine ⟨x,z,h,fz,?_⟩
    rw [show 2*k-1 = 2*k-2+1 by omega]
    exact .step e r
  · refine ⟨?_,by omega⟩
    intro x y n a b r
    have h := height_bound f edge r
    omega

end Belt

/-- The 13 entries consist of five intermediates in flux two and
    all eight zero-flux words, in the canonical enumeration. -/
def detourList : List Word :=
  [0,1,2,22,26].map (fun i => (words 6 4 1)[i]?.getD []) ++ words 6 6 1

theorem detour24 {x y : Word} (hx : Sec 6 1 6 x) (hy : Sec 6 1 6 y) :
    Route 6 1 (fun _ => True) 8 x y := by
  let data : Cert := [(0,0),(1,0),(2,1),(4,4),(3,2),(1,0),(2,5),
    (4,8),(3,2),(2,5),(3,6),(5,7),(4,8)]
  have good : detourList.all (fun w =>
      (words 6 4 1).contains w || (words 6 6 1).contains w) = true := by decide +kernel
  have inc : ∀ w, w ∈ detourList → PM 6 1 w := by
    intro w hw
    have h := List.all_eq_true.mp good w hw
    simp only [Bool.or_eq_true,List.contains_iff_mem] at h
    rcases h with a|a <;> exact ((mem_words (by decide : Width 6)).mp a).1
  have sub {u} (a : Sec 6 1 6 u) : u ∈ detourList :=
    List.mem_append_right _ ((mem_words (by decide)).mpr a)
  have t : tree 8 detourList data = true := by unfold data; decide +kernel
  have c := tree_ok (S := fun u => u ∈ detourList) (fun _ => Iff.rfl) t (sub hx) (sub hy)
  apply (route_iff (S := PM 6 1) (by decide) (by intro w; simp)).mpr
  exact (c.mono inc (Nat.le_refl _)).walk fun _ _ _ _ _ h _ => h

def sizes (p q r : Nat) := ((prefixes p q r).length,(states p q).length)
def totals (p q : Nat) :=
  let a := states p q
  (2*a.length^2,2*(a.flatMap (next p)).length^2)

theorem tables :
    [sizes 5 2 2,sizes 5 4 1,sizes 6 2 3,sizes 6 4 2] =
      [(50,10),(25,5),(210,15),(417,15)] ∧
    [totals 5 2,totals 6 2,totals 6 4] = [(200,2450),(450,5832),(450,22050)] ∧
    [(words 5 2 1).length,(words 5 2 2).length,(words 6 2 1).length,
     (words 6 2 2).length,(words 6 2 3).length,(words 6 4 1).length,
     (words 6 6 1).length] = [10,25,12,30,84,33,8] := by decide +kernel

theorem ratio {k L : Nat} (hk : 2 ≤ k)
    (h : Threshold 5 (k-1) (fun _ => True) L) : 5*L = 2*(2*5*k) := by
  have t := threshold_unique h (global_theorem (by decide : Width 5) hk)
  simp only [ite_true] at t
  omega

namespace Example

/-- Vertices 2i and 2i+1 in the first six positions are the black and
    white ring vertices in column i. Add 6 for a port and 12 for its leaf.
    Each undirected edge is stored with its smaller endpoint first. -/
def rimEdges : List (Nat × Nat) := [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5)]
def graphEdges := rimEdges ++ (List.range 12).map (fun i => (i,i+6))

def adj (i j : Nat) := (i,j) ∈ graphEdges ∨ (j,i) ∈ graphEdges

/-- On the six ring edges read the straight bank at even positions and
    the outgoing left bank of the next black vertex at odd positions. -/
def ringBit (t : Tile) (i : Nat) :=
  t.h.testBit (if i%2 = 0 then 6+i/2 else (i/2+1)%3)

def selectedEdge (w : Word) (e : Nat × Nat) : Bool :=
  match w with
  | [x,z,y] =>
    if e.2 < 6 then ringBit z (if e = (0,5) then 5 else e.1)
    else if e.2 < 12 then !(if e.1%2 = 0 then x.d else y.d).testBit (e.1/2)
    else (if e.1%2 = 0 then x.h else y.h).testBit ((e.1-6)/2)
  | _ => false

def degreeCheck (w : Word) :=
  (List.range 18).all fun i => (graphEdges.filter (fun e =>
    selectedEdge w e && (e.1 == i || e.2 == i))).length == 1

theorem simple : graphEdges.Nodup ∧ graphEdges.length = 18 ∧
    ∀ e ∈ graphEdges, e.1 < e.2 ∧ e.2 < 18 := by
  have h : graphEdges.Nodup ∧ graphEdges.length = 18 ∧
      graphEdges.all (fun e => e.1 < e.2 && e.2 < 18) = true := by decide +kernel
  simpa only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] using h

theorem connected {i j : Nat} (hi : i < 18) (hj : j < 18) :
    ∃ d, Belt.Route adj i j d := by
  have chain (u : Nat) (hu : u < 18) :
      (∃ d, Belt.Route adj u 0 d) ∧ (∀ v n, Belt.Route adj 0 v n → ∃ d, Belt.Route adj u v d) := by
    induction u using Nat.strongRecOn with
    | ind u ih =>
      by_cases z : u = 0
      · subst u
        exact ⟨⟨0,.stop _⟩,fun _ n r => ⟨n,r⟩⟩
      have check : (List.range 18).all (fun x => x == 0 ||
          (List.range x).any fun y => graphEdges.contains (y,x)) = true := by decide +kernel
      have a := List.all_eq_true.mp check u (List.mem_range.mpr hu)
      simp only [Bool.or_eq_true,beq_iff_eq,z,false_or,List.any_eq_true,
        List.contains_iff_mem,List.mem_range] at a
      obtain ⟨x,hx,he⟩ := a
      obtain ⟨⟨d,r⟩,f⟩ := ih x hx (by omega)
      refine ⟨⟨_,.step (.inr he) r⟩,?_⟩
      intro v n t
      obtain ⟨k,s⟩ := f v n t
      exact ⟨_,.step (.inr he) s⟩
  have rev {a b n} (r : Belt.Route adj a b n) :
      ∀ c k, Belt.Route adj a c k → ∃ t, Belt.Route adj b c t := by
    induction r with
    | stop => exact fun _ k h => ⟨k,h⟩
    | step f _ ih => exact fun c k h => ih c (k+1) (.step (Or.symm f) h)
  obtain ⟨n,t⟩ := (chain j hj).1
  obtain ⟨d,e⟩ := rev t j 0 (.stop _)
  exact (chain i hi).2 j d e

theorem incidence {u : Word} (h : P u) : degreeCheck u = true := by
  rcases two.mp h with rfl|rfl <;> decide +kernel

theorem changed_ring : (graphEdges.filter fun e => selectedEdge A e != selectedEdge B e)
    = rimEdges := by decide +kernel

/-- Conversely, every degree-one selection on the undirected edge list
    is the image of one of the two explicit incidence words. -/
def degreeAt (s : Nat × Nat → Bool) (i : Nat) :=
  ((graphEdges.filter (fun e => e.1 == i || e.2 == i)).map (fun e => (s e).toNat)).sum

theorem exhaustive (s : Nat × Nat → Bool) (h : ∀ i, i < 18 → degreeAt s i = 1) :
    ∃ w, P w ∧ ∀ e ∈ graphEdges, s e = selectedEdge w e := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h11 := h 11 (by decide)
  have h12 := h 12 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h15 := h 15 (by decide)
  have h16 := h 16 (by decide)
  have h17 := h 17 (by decide)
  have es : graphEdges = [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),(6,12),(7,13),(8,14),(9,15),(10,16),(11,17)] := by decide
  simp [degreeAt,es,List.sum_cons] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  simp only [h12,h13,h14,h15,h16,h17,Bool.toNat_true] at h6 h7 h8 h9 h10 h11
  have inj {a b : Bool} (g : a.toNat = b.toNat) : a = b := by
    cases a <;> cases b <;> simp_all only [Bool.toNat_true,Bool.toNat_false] <;> omega
  have lo (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have hi := lo (s (0,1))
  have c : (s (0,1)).toNat = 0 ∨ (s (0,1)).toNat = 1 := by omega
  rcases c with c | c
  ·
    refine ⟨A,two.mpr (.inl rfl),?_⟩
    rw [es]
    simp
    repeat' apply And.intro
    all_goals first
      | assumption
      | refine inj (show _ = 1 from ?_) <;> omega
      | refine inj (show _ = 0 from ?_) <;> omega
  ·
    refine ⟨B,two.mpr (.inr rfl),?_⟩
    rw [es]
    simp
    repeat' apply And.intro
    all_goals first
      | assumption
      | refine inj (show _ = 1 from ?_) <;> omega
      | refine inj (show _ = 0 from ?_) <;> omega

end Example

end Fullerene
