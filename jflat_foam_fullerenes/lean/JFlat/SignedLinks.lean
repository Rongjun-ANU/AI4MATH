/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Surface

/-! Proposition 6.1 and Remark 6.2. The finite input after excision is a matching
of indexed, cyclically ordered color triples. A seam transports the same three
facet colors along its length. The outward normal reverses the transverse
orientation at the initial end. We do not assume any signed totals.
Obtaining this incidence data from a compact tame topological foam, including
the standard local spherical tetrahedral charts, is a separate geometric step. -/

namespace JFlat.SignedLinks

def tetra : Web := [(1,2,3),(1,4,5),(2,5,6),(3,6,4)]

theorem tetra_rotation :
    tetra = fromAdj [(1,2,3),(0,3,2),(0,1,3),(0,2,1)] := by decide

theorem proper_facts {v : Vertex} (h : v ∈ permutations3) :
    v.1 < 3 ∧ v.2.1 < 3 ∧ v.2.2 < 3 ∧ v.1 ≠ v.2.1 ∧
    v.2.1 ≠ v.2.2 ∧ v.2.2 ≠ v.1 := by
  simp only [permutations3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem turn_rule {v : Vertex} (h : v ∈ permutations3) :
    turn v ∈ permutations3 ∧ sign (turn v) = sign v := by
  simp only [permutations3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem opposite (f : Nat → Nat) (h : tait tetra f) :
    f 4 = f 2 ∧ f 5 = f 3 ∧ f 6 = f 1 := by
  have a := proper_facts (h (1,2,3) (by decide))
  have b := proper_facts (h (1,4,5) (by decide))
  have c := proper_facts (h (2,5,6) (by decide))
  have d := proper_facts (h (3,6,4) (by decide))
  simp only [colored] at a b c d
  omega

theorem canonical (f : Nat → Nat) (h : tait tetra f) :
    ∀ v ∈ tetra, sign (colored f v) = sign (colored f (1,2,3)) := by
  obtain ⟨h4,h5,h6⟩ := opposite f h
  have hv := h (1,2,3) (by decide)
  have ht := turn_rule hv
  have htt := turn_rule ht.1
  simp only [tetra,List.forall_mem_cons,colored,h4,h5,h6]
  exact ⟨True.intro,True.intro,ht.2,htt.2.trans ht.2, by simp⟩

def spin : Nat → Vertex → Vertex
  | 0, v => v
  | n + 1, v => turn (spin n v)

def orient (b : Bool) (v : Vertex) := if b then rev v else v

theorem spin_iff (n : Nat) (v : Vertex) :
    spin n v ∈ permutations3 ↔ v ∈ permutations3 := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [spin,← ih]
    exact ⟨fun h => (turn_rule (turn_rule h).1).1, fun h => (turn_rule h).1⟩

theorem spin_sign (n : Nat) {v : Vertex} (h : v ∈ permutations3) :
    sign (spin n v) = sign v := by
  induction n with
  | zero => rfl
  | succ n ih => exact (turn_rule ((spin_iff n v).mpr h)).2.trans ih

theorem orient_iff (b : Bool) (v : Vertex) :
    orient b v ∈ permutations3 ↔ v ∈ permutations3 := by
  cases b
  · exact Iff.rfl
  · exact ⟨fun h => (rev_rule _ h).1, fun h => (rev_rule _ h).1⟩

theorem orient_sign (b : Bool) {v : Vertex} (h : v ∈ permutations3) :
    sign (orient b v) = if b then -sign v else sign v := by
  cases b
  · rfl
  · exact (rev_rule _ h).2

/-- Relabel edges, permute vertices, choose any starting corner at each
vertex and allow a simultaneous orientation reversal. Injectivity of the
edge names is unnecessary for the charge result. -/
structure Link where
  name : Nat → Nat
  order : Web
  perm : order.Perm tetra
  mirror : Bool
  turns : Vertex → Nat

def Link.chart (l : Link) (v : Vertex) : Vertex :=
  spin (l.turns v) (orient l.mirror (colored l.name v))

def Link.web (l : Link) := l.order.map l.chart

theorem chart_color (l : Link) (f : Nat → Nat) (v : Vertex) :
    colored f (l.chart v) =
      spin (l.turns v) (orient l.mirror (colored (f ∘ l.name) v)) := by
  unfold Link.chart
  generalize l.turns v = n
  induction n with
  | zero => cases l.mirror <;> rfl
  | succ n ih =>
    change turn (colored f (spin n _)) = turn (spin n _)
    exact congrArg turn ih

theorem pullback (l : Link) (f : Nat → Nat) (h : tait l.web f) :
    tait tetra (f ∘ l.name) := by
  intro v hv
  have hc := h (l.chart v) (List.mem_map_of_mem (l.perm.mem_iff.mpr hv))
  rwa [chart_color,spin_iff,orient_iff] at hc

theorem link_signs (l : Link) (f : Nat → Nat) (h : tait l.web f) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧ ∀ w ∈ l.web, sign (colored f w) = s := by
  have k := pullback l f h
  let z := sign (colored (f ∘ l.name) (1,2,3))
  refine ⟨if l.mirror then -z else z, ?_, ?_⟩
  · have hz : z = 1 ∨ z = -1 := by unfold z sign; split <;> simp
    split <;> omega
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    have hv' := l.perm.mem_iff.mp hv
    have p := k v hv'
    rw [chart_color,spin_sign _ ((orient_iff _ _).mpr p),orient_sign _ p,
      canonical _ k v hv']

theorem link_charge (l : Link) (f : Nat → Nat) (h : tait l.web f) :
    charge l.web f = 4 ∨ charge l.web f = -4 := by
  obtain ⟨s,hs,he⟩ := link_signs l f h
  have eq : (l.web.map fun v => sign (colored f v)) = l.web.map (fun _ => s) :=
    List.map_congr_left he
  have len : l.web.length = 4 := by rw [Link.web,List.length_map,l.perm.length_eq]; rfl
  unfold charge
  rw [eq,List.map_const',List.sum_replicate_int,len]
  rcases hs with rfl|rfl <;> decide


/-- An interval carries a common transverse cyclic frame. Local numbering of
the starting sectors at its two ends is independent. The first end looks
against the frame. A circle has no boundary. -/
inductive Seam
  | circle
  | interval (source target : Nat) (frame : Vertex)
      (proper : frame ∈ permutations3) (startTurn endTurn : Nat)

def Seam.ends : Seam → List (Vertex × Nat)
  | .circle => []
  | .interval i j v _ p q => [(spin p (rev v),i),(spin q v,j)]

def Seam.vertices (s : Seam) := s.ends.map Prod.fst

theorem ends_proper (s : Seam) : ∀ v ∈ s.vertices, v ∈ permutations3 := by
  cases s with
  | circle => simp [Seam.vertices,Seam.ends]
  | interval i j v h p q =>
    simp [Seam.vertices,Seam.ends,spin_iff,(rev_rule _ h).1,h]

theorem ends_cancel (s : Seam) : (s.vertices.map sign).sum = 0 := by
  cases s with
  | circle => rfl
  | interval i j v h p q =>
    have r := rev_rule _ h
    simp only [Seam.vertices,Seam.ends,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,spin_sign p r.1,spin_sign q h,r.2]
    omega

theorem perm_sum {x y : List Int} (p : x.Perm y) : x.sum = y.sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons,ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

theorem endpoint_sum (ss : List Seam) :
    (((ss.flatMap Seam.ends).map Prod.fst).map sign).sum = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons,List.map_append,List.map_append,List.sum_append_int,
      ih,Int.add_zero]
    exact ends_cancel s

def corners (g : Web) (f : Nat → Nat) := g.map (colored f)

def boundary (w : Web) (ls : List Link) (f : Nat → Nat) : Web :=
  corners w f ++ ls.flatMap fun l => corners l.web f

/-- Number all vertex occurrences, including repeated triples, by position.
Every labeled occurrence belongs to exactly one end of a seam. This is the
finite geometric input. It specifies actual cyclic orders, without signs. -/
def Incidence (w : Web) (ls : List Link) (f : Nat → Nat) (ss : List Seam) : Prop :=
  (boundary w ls f).zipIdx.Perm (ss.flatMap Seam.ends)

variable {w : Web} {ls : List Link} {f : Nat → Nat} {ss : List Seam}

theorem Incidence.frames (e : Incidence w ls f ss) :
    (boundary w ls f).Perm ((ss.flatMap Seam.ends).map Prod.fst) := by
  have h := List.Perm.map Prod.fst e
  rwa [List.zipIdx_map_fst] at h

theorem Incidence.proper (e : Incidence w ls f ss) :
    ∀ v ∈ boundary w ls f, v ∈ permutations3 := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (e.frames.mem_iff.mp hv)
  obtain ⟨s,_,he⟩ := List.mem_flatMap.mp ha
  exact ends_proper s _ (List.mem_map_of_mem he)

theorem Incidence.tait_boundary (e : Incidence w ls f ss) : tait w f := by
  intro v hv
  exact e.proper _ (List.mem_append_left _ (List.mem_map_of_mem hv))

theorem Incidence.tait_link (e : Incidence w ls f ss) (l : Link) (hl : l ∈ ls) :
    tait l.web f := by
  intro v hv
  exact e.proper _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨l,hl,List.mem_map_of_mem hv⟩))

def linkTotals (ls : List Link) (f : Nat → Nat) := ls.map fun l => charge l.web f

theorem sum_links (ls : List Link) (f : Nat → Nat) :
    ((ls.flatMap fun l => corners l.web f).map sign).sum = (linkTotals ls f).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append_int,ih]
    simp [linkTotals,corners,List.map_map,charge,Function.comp_def]

theorem Incidence.balance (e : Incidence w ls f ss) :
    charge w f + (linkTotals ls f).sum = 0 := by
  have h := (perm_sum (e.frames.map sign)).trans (endpoint_sum ss)
  rw [boundary,List.map_append,List.sum_append_int,sum_links] at h
  simpa [corners,List.map_map,charge,Function.comp_def] using h

/-- Proposition 6.1 from the excised incidence data, with neither the
boundary coloring law nor the arithmetic identities assumed. -/
theorem obstructions (e : Incidence w ls f ss) :
    tait w f ∧ charge w f % 4 = 0 ∧ (ls = [] → charge w f = 0) := by
  have four : ∀ x ∈ linkTotals ls f, x = 4 ∨ x = -4 := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    exact link_charge l f (e.tait_link l hl)
  have z := seam_balance [] (linkTotals ls f) (charge w f) (by simp) four e.balance
  exact ⟨e.tait_boundary,z.1,fun h => z.2 (by rw [h]; rfl)⟩

/-- Before coloring, record the three incident global facet names along
each seam. The transport of names comes from the local product chart
along an interval. Circles contribute no endpoints. -/
inductive Arc
  | circle (facets : Vertex)
  | interval (source target : Nat) (facets : Vertex) (startTurn endTurn : Nat)

def Arc.frame : Arc → Vertex
  | .circle v => v
  | .interval _ _ v _ _ => v

def Arc.ends : Arc → List (Vertex × Nat)
  | .circle _ => []
  | .interval i j v p q => [(spin p (rev v),i),(spin q v,j)]

/-- Map each boundary or link edge to the name of its incident facet.
Distinct edges may bound the same facet. The matching is independent of
the coloring, and keeps both the names and the endpoint positions. -/
def FacetIncidence (w : Web) (ls : List Link) (facet : Nat → Nat) (arcs : List Arc) :=
  (boundary w ls facet).zipIdx.Perm (arcs.flatMap Arc.ends)

def Admissible (arcs : List Arc) (F : Nat → Nat) :=
  ∀ a ∈ arcs, colored F a.frame ∈ permutations3

theorem spin_color (n : Nat) (F : Nat → Nat) (v : Vertex) :
    colored F (spin n v) = spin n (colored F v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg turn ih

theorem realize (arcs : List Arc) (F : Nat → Nat) (h : Admissible arcs F) :
    ∃ seams : List Seam, (arcs.flatMap Arc.ends).map (Prod.map (colored F) id) =
      seams.flatMap Seam.ends := by
  induction arcs with
  | nil => exact ⟨[],rfl⟩
  | cons a arcs ih =>
    obtain ⟨seams,he⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (by simp)
    rw [List.flatMap_cons,List.map_append,he]
    cases a with
    | circle v => exact ⟨.circle :: seams,rfl⟩
    | interval i j v p q =>
      refine ⟨.interval i j (colored F v) ha p q :: seams, ?_⟩
      simp only [Arc.ends,List.map_cons,List.map_nil,Prod.map,spin_color,
        List.flatMap_cons,Seam.ends]
      rfl

theorem apply_colors (w : Web) (ls : List Link) (facet F : Nat → Nat) :
    (boundary w ls facet).map (colored F) = boundary w ls (F ∘ facet) := by
  simp only [boundary,corners,List.map_append,List.map_flatMap,List.map_map]
  rfl

variable {facet F : Nat → Nat} {arcs : List Arc}

theorem FacetIncidence.color (g : FacetIncidence w ls facet arcs) (h : Admissible arcs F) :
    ∃ seams, Incidence w ls (F ∘ facet) seams := by
  obtain ⟨seams,he⟩ := realize arcs F h
  have hm := List.Perm.map (Prod.map (colored F) id) g
  rw [List.map_zipIdx,apply_colors,he] at hm
  exact ⟨seams,hm⟩

/-- The signed-seam conclusion for a global assignment on the facets.
The boundary coloring is its restriction to the boundary edges. -/
theorem proposition_6_1 (g : FacetIncidence w ls facet arcs) (h : Admissible arcs F) :
    tait w (F ∘ facet) ∧ charge w (F ∘ facet) % 4 = 0 ∧
    (ls = [] → charge w (F ∘ facet) = 0) := by
  obtain ⟨_,e⟩ := g.color h
  exact obstructions e

/-- A prescribed boundary coloring only has to agree with the global
assignment on the edges that actually occur in the web. -/
theorem extending {c : Nat → Nat}
    (g : FacetIncidence w ls facet arcs) (h : Admissible arcs F)
    (ext : ∀ e ∈ w.flatMap labels, c e = F (facet e)) :
    tait w c ∧ charge w c % 4 = 0 ∧ (ls = [] → charge w c = 0) := by
  have same : ∀ v ∈ w, colored c v = colored (F ∘ facet) v := by
    intro v hv
    have eq : ∀ e ∈ labels v, c e = F (facet e) :=
      fun e he => ext e (List.mem_flatMap.mpr ⟨v,hv,he⟩)
    unfold colored
    rw [eq v.1 (by simp [labels]),eq v.2.1 (by simp [labels]),
      eq v.2.2 (by simp [labels])]
    rfl
  have ch : charge w c = charge w (F ∘ facet) := by
    unfold charge
    exact congrArg List.sum (List.map_congr_left fun v hv => congrArg sign (same v hv))
  obtain ⟨proper,modfour,zero⟩ := proposition_6_1 g h
  rw [ch]
  exact ⟨fun v hv => by rw [same v hv]; exact proper v hv,modfour,zero⟩

/-! Remark 6.2. In k33 put a_i = 2i and b_i = 2i+1. The d-th entry at
b_i names the edge joining it to a_(i+d), with indices modulo three.
Number the nine bottom edges by adding 9 to the top names, so the product
boundary has independent edge variables on the two copies. -/

def edge (i d : Nat) : Nat := (labels k33[2*i+1]!)[d]!

def top (e : Nat) := [0,0,1,2,1,2,0,2,1,0][e]!
def bottom (e : Nat) := [0,0,2,1,1,2,2,0,0,1][e]!

def productColors (e : Nat) := if e ≤ 9 then top e else bottom (e - 9)

def productWeb (reverseAll : Bool) : Web :=
  k33.map (orient reverseAll) ++
  k33.map fun v => orient (!reverseAll) (colored (· + 9) v)

theorem formulas (i d : Nat) (hi : i < 3) (hd : d < 3) :
    1 ≤ edge i d ∧ edge i d ≤ 9 ∧
    (labels k33[2*((i+d)%3)]!)[d]! = edge i d ∧
    top (edge i d) = d ∧ bottom (edge i d) = (d + 3 - i) % 3 ∧
    productColors (edge i d) = d ∧
    productColors (edge i d + 9) = (d + 3 - i) % 3 := by
  have h : ((List.range 3).all fun j => (List.range 3).all fun k =>
      decide (1 ≤ edge j k ∧ edge j k ≤ 9 ∧
        (labels k33[2*((j+k)%3)]!)[k]! = edge j k ∧
        top (edge j k) = k ∧ bottom (edge j k) = (k + 3 - j) % 3 ∧
        productColors (edge j k) = k ∧
        productColors (edge j k + 9) = (k + 3 - j) % 3)) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  exact h i hi d hd

theorem side_signs :
    (k33.map fun v => sign (colored top v)) = [1,1,1,1,1,1] ∧
    (k33.map fun v => sign (colored bottom v)) = [-1,1,-1,1,-1,1] ∧
    charge k33 top = 6 ∧ charge k33 bottom = 0 := by decide +kernel

theorem checked {g : Web} {c : Nat → Nat}
    (h : (g.all fun v => decide (colored c v ∈ permutations3)) = true) :
    tait g c := by
  simpa only [List.all_eq_true,decide_eq_true_eq,tait] using h

theorem product_tait (b : Bool) : tait (productWeb b) productColors := by
  apply checked
  cases b <;> decide +kernel

theorem product_charge (b : Bool) :
    charge (productWeb b) productColors = (if b then -6 else 6) ∧
    charge (productWeb b) productColors % 4 ≠ 0 := by
  cases b <;> decide +kernel

/-- A rectangle over each edge has one facet color throughout its interior.
Its two horizontal sides must have that same color. -/
def RectangleExtension (c : Nat → Nat) : Prop :=
  ∃ F : Nat → Nat, ∀ i d : Nat, i < 3 → d < 3 →
    F (edge i d) = c (edge i d) ∧ F (edge i d) = c (edge i d + 9)

theorem no_extension : ¬ RectangleExtension productColors := by
  rintro ⟨F,h⟩
  obtain ⟨p,q⟩ := h 1 0 (by decide) (by decide)
  obtain ⟨_,_,_,_,_,a,b⟩ := formulas 1 0 (by decide) (by decide)
  rw [a] at p
  rw [b] at q
  exact (by decide : (0 : Nat) ≠ (0 + 3 - 1) % 3) (p.symm.trans q)

theorem no_incidence (b : Bool) (ls : List Link) (ss : List Seam) :
    ¬ Incidence (productWeb b) ls productColors ss :=
  fun e => (product_charge b).2 (obstructions e).2.1



def rectangle (e : Nat) := if e ≤ 9 then e else e - 9

/-- Six vertical seam intervals. Reversing the boundary orientation swaps
the roles of the two ends. Each frame names the three incident rectangles. -/
def productArcs (b : Bool) : List Arc :=
  k33.zipIdx.map fun (v,i) =>
    if b then Arc.interval i (i+6) v 0 0 else Arc.interval (i+6) i v 0 0

theorem product_chart (b : Bool) :
    FacetIncidence (productWeb b) [] rectangle (productArcs b) := by
  unfold FacetIncidence
  cases b <;> decide +kernel

theorem product_incident (b : Bool) (i d : Nat) (hi : i < 3) (hd : d < 3) :
    edge i d ∈ (productWeb b).flatMap labels ∧
    edge i d + 9 ∈ (productWeb b).flatMap labels := by
  have h : ((List.range 3).all fun j => (List.range 3).all fun k =>
      decide (edge j k ∈ (productWeb b).flatMap labels ∧
        edge j k + 9 ∈ (productWeb b).flatMap labels)) = true := by
    cases b <;> decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  exact h i hi d hd

/-- Even allowing arbitrary colors on the nine rectangles, the prescribed
boundary colors do not arise by restriction. -/
theorem no_global_assignment (b : Bool) :
    ¬ ∃ F : Nat → Nat, ∀ e ∈ (productWeb b).flatMap labels,
      F (rectangle e) = productColors e := by
  rintro ⟨G,h⟩
  apply no_extension
  refine ⟨G,?_⟩
  intro i d hi hd
  obtain ⟨ha,hb⟩ := product_incident b i d hi hd
  obtain ⟨lo,up,_⟩ := formulas i d hi hd
  have h₁ := h _ ha
  have h₂ := h _ hb
  rw [rectangle,ite_eq_left up] at h₁
  rw [rectangle,ite_eq_right (show ¬ edge i d + 9 ≤ 9 by omega),Nat.add_sub_cancel] at h₂
  exact ⟨h₁,h₂⟩


theorem product_admits_top (b : Bool) : Admissible (productArcs b) top := by
  have h : ((productArcs b).all fun a =>
      decide (colored top a.frame ∈ permutations3)) = true := by
    cases b <;> decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq,Admissible] using h

/-- The same product has a global coloring when both sides use d. -/
theorem product_consistent (b : Bool) :
    tait (productWeb b) (top ∘ rectangle) ∧
    charge (productWeb b) (top ∘ rectangle) = 0 := by
  have h := proposition_6_1 (product_chart b) (product_admits_top b)
  exact ⟨h.1,h.2.2 rfl⟩

end JFlat.SignedLinks
