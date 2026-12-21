/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import Init

/-! Remark 2.2. Counts and deficits are natural numbers. Every fraction
is expressed by an exact product identity, so no integer division can
round a hypothetical deficit down. Only a finite prefix of either law
is needed to contradict nonnegative specialized rank. -/

namespace JFlat.Join

inductive Kind where
  | edge | vertex
deriving DecidableEq

open Kind

def divisor : Kind → Nat
  | edge => 3
  | vertex => 6

def limit : Kind → Nat
  | edge => 31
  | vertex => 15

/-- Cross-multiplication of the two proposed deficit formulas. For the
vertex sum, clearing the second denominator contributes 3*d*e. -/
def proposed (s : Kind) (t d u e d' : Nat) : Prop :=
  divisor s * d' = t*e + u*d + (match s with
    | edge => 0
    | vertex => 3*d*e)

structure Prefix (s : Kind) (T D : Nat → Nat) (last : Nat) : Prop where
  count : T 1 = 60
  deficit : D 1 = 2
  counts : ∀ n, 0 < n → n < last → divisor s * T (n+1) = T n * 60
  deficits : ∀ n, 0 < n → n < last → proposed s (T n) (D n) 60 2 (D (n+1))

variable {T D : Nat → Nat} {last : Nat}

/-- Both step equations use one more copy of C20. -/
theorem vertex_step (h : Prefix vertex T D last) {n : Nat} (pos : 0 < n) (k : n < last) :
    T (n+1) = 10*T n ∧ 3*D (n+1) = 33*D n + T n := by
  have ht := h.counts n pos k
  have hd := h.deficits n pos k
  simp only [proposed,divisor] at ht hd
  omega

theorem edge_step (h : Prefix edge T D last) {n : Nat} (pos : 0 < n) (k : n < last) :
    T (n+1) = 20*T n ∧ 3*D (n+1) = 60*D n + 2*T n := by
  have ht := h.counts n pos k
  have hd := h.deficits n pos k
  simp only [proposed,divisor] at ht hd
  omega

theorem vertex_invariant (h : Prefix vertex T D last) (n : Nat)
    (pos : 0 < n) (k : n ≤ last) :
    T n = 6*10^n ∧ D n + 2*10^n = 2*11^n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      rw [h.count,h.deficit]
      decide
    · obtain ⟨u,v⟩ := ih (by omega) (by omega)
      obtain ⟨a,b⟩ := vertex_step h (n:=n) (by omega) (by omega)
      rw [Nat.pow_succ,Nat.pow_succ]
      omega

theorem vertex_formula (h : Prefix vertex T D last) (n : Nat)
    (pos : 0 < n) (k : n ≤ last) :
    T n = 6*10^n ∧ D n = 2*(11^n-10^n) := by
  obtain ⟨u,v⟩ := vertex_invariant h n pos k
  rw [Nat.mul_sub]
  omega

theorem vertex_recurrence (h : Prefix vertex T D last) (n : Nat)
    (pos : 0 < n) (k : n < last) : D (n+1) = 11*D n + 2*10^n := by
  have c := (vertex_formula h n pos (Nat.le_of_lt k)).1
  have v := (vertex_step h pos k).2
  omega

/-- The last two conjuncts express D(n)/T(n) = n/30 with positive
denominator. -/
theorem edge_formula (h : Prefix edge T D last) (n : Nat) (pos : 0 < n) (k : n ≤ last) :
    T n = 3*20^n ∧ 0 < T n ∧ 30*D n = n*T n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      rw [h.count,h.deficit]
      decide
    · obtain ⟨u,v,w⟩ := ih (by omega) (by omega)
      obtain ⟨a,b⟩ := edge_step h (n:=n) (by omega) (by omega)
      rw [a,Nat.pow_succ,Nat.add_mul n 1 (20*T n),Nat.mul_left_comm n 20 (T n)]
      omega

theorem vertex_fifteen (h : Prefix vertex T D 15) :
    T 15 = 6000000000000000 ∧ D 15 = 6354496338831302 ∧ T 15 < D 15 := by
  rw [(vertex_formula h 15 (by decide) (by decide)).1,
      (vertex_formula h 15 (by decide) (by decide)).2]
  decide

theorem edge_thirty_one (h : Prefix edge T D 31) :
    30*D 31 = 31*T 31 ∧ T 31 < D 31 := by
  obtain ⟨_,v,w⟩ := edge_formula h 31 (by decide) (by decide)
  omega

theorem impossible (s : Kind)
    (h : Prefix s T D (limit s))
    (valid : ∀ n, 0 < n → D n ≤ T n) : False := by
  cases s with
  | vertex => exact Nat.not_le_of_gt (vertex_fifteen h).2.2 (valid 15 (by decide))
  | edge => exact Nat.not_le_of_gt (edge_thirty_one h).2 (valid 31 (by decide))

/-- Section 2.4. Entries read in manuscript order. The first summand is
C20. The last three fields are the supplied rank after the second step,
the total basis degree and the measured deficit. -/
structure Row where
  kind : Kind
  rightVertices : Nat
  rightT : Nat
  rightD : Nat
  vertices : Nat
  t : Nat
  rank : Nat
  sum : Nat
  d : Nat

def joins : List Row :=
  [⟨vertex,20, 60,2,38, 600, 558,126, 42⟩,
   ⟨edge,  20, 60,2,40,1200,1120,240, 80⟩,
   ⟨vertex,24,120,0,42,1200,1160,120, 40⟩,
   ⟨edge,  24,120,0,44,2400,2320,240, 80⟩,
   ⟨vertex,26,192,4,44,1920,1812,324,108⟩,
   ⟨vertex,28,162,0,46,1620,1566,162, 54⟩,
   ⟨vertex,28,180,2,46,1800,1718,246, 82⟩,
   ⟨vertex,30, 96,2,48, 960, 906,162, 54⟩,
   ⟨edge,  30, 96,2,50,1920,1816,312,104⟩,
   ⟨vertex,34,384,2,52,3840,3690,450,150⟩]

def agrees (x : Row) : Prop :=
  x.vertices = x.rightVertices + (if x.kind = edge then 20 else 18) ∧
  divisor x.kind * x.t = 60*x.rightT ∧ proposed x.kind 60 2 x.rightT x.rightD x.d ∧
  x.rank + x.d = x.t ∧ x.sum = 3*x.d ∧ 0 < x.d

theorem ten_rows : joins.length = 10 ∧ ∀ x ∈ joins, agrees x := by
  refine ⟨rfl,?_⟩
  simp [joins,agrees,proposed,divisor]

/-- Cut the chosen edge into two ports, or remove the chosen vertex
and retain its three incident ports in gluing order. Each internal edge
occurs twice in the list of vertex flags. -/
def flags {α : Type} (v : α × α × α) := [v.1,v.2.1,v.2.2]

structure Fragment (α : Type) (s : Kind) where
  stars : List (α × α × α)
  ports : List α
  inside : List α
  size : ports.length = (match s with | edge => 2 | vertex => 3)
  balance : (stars.flatMap flags).Perm (ports ++ inside ++ inside)

inductive Hue where
  | red | green | blue
deriving DecidableEq

open Hue

def patterns : Kind → List (List Hue)
  | edge => [[red,red],[green,green],[blue,blue]]
  | vertex => [[red,green,blue],[red,blue,green],[green,red,blue],
               [green,blue,red],[blue,red,green],[blue,green,red]]

variable {α β : Type} {s : Kind}

def Fragment.valid (g : Fragment α s) (f : α → Hue) :=
  ∀ v ∈ g.stars, ((flags v).map f).Perm [red,green,blue]

def Fragment.trace (g : Fragment α s) (f : α → Hue) := g.ports.map f

theorem local_count (l : List (α × α × α)) (f : α → Hue)
    (k : ∀ v ∈ l, ((flags v).map f).Perm [red,green,blue]) (c : Hue) :
    ((l.flatMap flags).map f).count c = l.length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have e := (k v List.mem_cons_self).count_eq c
    have b : [red,green,blue].count c = 1 := by cases c <;> decide
    rw [List.flatMap_cons,List.map_append,List.count_append,e,b,
      ih (fun w hw => k w (List.mem_cons_of_mem _ hw)),List.length_cons,Nat.add_comm]

/-- Each boundary hue has the parity of the number of trivalent vertices. -/
theorem Fragment.parity (g : Fragment α s) (f : α → Hue) (h : g.valid f) (c : Hue) :
    (g.trace f).count c % 2 = g.stars.length % 2 := by
  have k := (g.balance.map f).count_eq c
  rw [local_count _ _ h,List.map_append,List.map_append,List.count_append,List.count_append] at k
  unfold trace
  omega

theorem only_patterns {l : List Hue}
    (n : l.length = (match s with | edge => 2 | vertex => 3))
    (ab : l.count red % 2 = l.count green % 2)
    (ac : l.count red % 2 = l.count blue % 2) : l ∈ patterns s := by
  cases l with
  | nil => cases s <;> contradiction
  | cons a l =>
    cases l with
    | nil => cases s <;> simp at n
    | cons b l =>
      cases s with
      | edge =>
        have eq : l = [] := by simpa using n
        subst l
        revert ab ac
        cases a <;> cases b <;> decide
      | vertex =>
        cases l with
        | nil => simp at n
        | cons c l =>
          have eq : l = [] := by simpa using n
          subst l
          revert ab ac
          cases a <;> cases b <;> cases c <;> decide

/-- Hence the cut always closes. In an edge sum the ends agree. In a
vertex sum the removed vertex automatically has three different hues. -/
theorem Fragment.closes (g : Fragment α s) (f : α → Hue) (h : g.valid f) :
    g.trace f ∈ patterns s :=
  only_patterns ((List.length_map f).trans g.size)
    ((g.parity f h red).trans (g.parity f h green).symm)
    ((g.parity f h red).trans (g.parity f h blue).symm)

def swap (a b x : Hue) := if x = a then b else if x = b then a else x

theorem twice (a b x : Hue) : swap a b (swap a b x) = x := by
  cases a <;> cases b <;> cases x <;> decide

theorem swap_permutation (a b : Hue) :
    ([red,green,blue].map (swap a b)).Perm [red,green,blue] := by
  have nd : [red,green,blue].Nodup := by decide
  have m : ([red,green,blue].map (swap a b)).Nodup := by
    cases a <;> cases b <;> decide
  apply (List.perm_ext_iff_of_nodup m nd).mpr
  intro c
  cases a <;> cases b <;> cases c <;> decide

theorem Fragment.recolor (g : Fragment α s) (f : α → Hue) (h : g.valid f) (a b : Hue) :
    g.valid (swap a b ∘ f) := by
  intro v hv
  rw [← List.map_map]
  exact ((h v hv).map _).trans (swap_permutation a b)

/-- A complete enumeration lists each coloring once. -/
structure Tally (g : Fragment α s) where
  items : List (α → Hue)
  distinct : items.Nodup
  exact_mem : ∀ f, f ∈ items ↔ g.valid f

variable {g : Fragment α s}

theorem Tally.relabel (z : Tally g) (a b : Hue) :
    (z.items.map fun f => swap a b ∘ f).Perm z.items := by
  have eq (f : α → Hue) : swap a b ∘ (swap a b ∘ f) = f := funext fun x => twice _ _ _
  have nd : (z.items.map fun f => swap a b ∘ f).Nodup := by
    apply List.Pairwise.map _ _ z.distinct
    intro f f' ne e
    apply ne
    rw [← eq f,← eq f',e]
  apply (List.perm_ext_iff_of_nodup nd z.distinct).mpr
  intro f
  constructor
  · intro k
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp k
    exact (z.exact_mem _).mpr (g.recolor u ((z.exact_mem _).mp hu) a b)
  · intro k
    exact List.mem_map.mpr ⟨_,(z.exact_mem _).mpr
      (g.recolor f ((z.exact_mem _).mp k) a b),eq f⟩

def Tally.traces (z : Tally g) := z.items.map g.trace

theorem Tally.pattern (z : Tally g) (p : List Hue) (h : p ∈ z.traces) :
    p ∈ patterns s := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  exact g.closes _ ((z.exact_mem _).mp hu)

theorem Tally.symmetry (z : Tally g) (a b : Hue) (p : List Hue) :
    z.traces.count (p.map (swap a b)) = z.traces.count p := by
  have perm : (z.traces.map (List.map (swap a b))).Perm z.traces := by
    simpa only [traces,List.map_map,Function.comp_def,Fragment.trace]
      using (z.relabel a b).map g.trace
  rw [← perm.count_eq (p.map (swap a b))]
  clear perm
  generalize z.traces = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : x = p
    · subst x
      rw [List.map_cons,List.count_cons_self,List.count_cons_self,ih]
    · have ne : x.map (swap a b) ≠ p.map (swap a b) := by
        intro e
        have r := congrArg (List.map (swap a b)) e
        simp only [List.map_map,Function.comp_def,twice,List.map_id_fun'] at r
        exact h r
      rw [List.map_cons,List.count_cons_of_ne ne,List.count_cons_of_ne h,ih]

def standard : Kind → List Hue
  | edge => [red,red]
  | vertex => [red,green,blue]

/-- Relabeling acts transitively on the allowed boundary patterns. -/
theorem Tally.uniform (z : Tally g) (p : List Hue) (hp : p ∈ patterns s) :
    z.traces.count p = z.traces.count (standard s) := by
  cases s with
  | edge =>
    simp [patterns] at hp
    rcases hp with rfl|rfl|rfl
    · rfl
    · exact z.symmetry red green [red,red]
    · exact z.symmetry red blue [red,red]
  | vertex =>
    simp [patterns] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact z.symmetry green blue [red,green,blue]
    · exact z.symmetry red green [red,green,blue]
    · exact (z.symmetry red blue [green,red,blue]).trans
        (z.symmetry red green [red,green,blue])
    · exact (z.symmetry red green [blue,green,red]).trans
        (z.symmetry red blue [red,green,blue])
    · exact z.symmetry red blue [red,green,blue]

def matched (xs ys : List (List Hue)) := (xs.map fun p => ys.count p).sum

theorem simplify_match (xs ys : List (List Hue)) (n : Nat) (h : ∀ p ∈ xs, ys.count p = n) :
    matched xs ys = xs.length*n := by
  unfold matched
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.map_cons,List.sum_cons,h _ List.mem_cons_self,
        ih (fun q hq => h _ (List.mem_cons_of_mem _ hq)),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem match_cons (xs ys : List (List Hue)) (p : List Hue) :
    matched xs (p::ys) = xs.count p + matched xs ys := by
  unfold matched
  induction xs with
  | nil => simp
  | cons q xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [List.count_cons,beq_iff_eq]
    by_cases h : p = q
    · subst q
      simp only [ite_true]
      omega
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
      omega

theorem invert_match (xs ys : List (List Hue)) : matched xs ys = matched ys xs := by
  induction xs with
  | nil =>
    have h := simplify_match ys [] 0 (fun _ _ => rfl)
    simpa [matched] using h.symm
  | cons p xs ih =>
    rw [match_cons,← ih]
    rfl

theorem Tally.split (z : Tally g) :
    z.items.length = divisor s * z.traces.count (standard s) := by
  have one : ∀ p ∈ z.traces, (patterns s).count p = 1 := fun p h =>
    List.Nodup.count_of_mem (by cases s <;> decide) (z.pattern p h)
  have a := simplify_match _ _ _ one
  rw [invert_match,simplify_match _ _ _ z.uniform,Nat.mul_one] at a
  have k : (patterns s).length = divisor s := by cases s <;> rfl
  rw [k] at a
  simpa only [traces,List.length_map] using a.symm

variable {b : Fragment β s}

/-- The glued graph identifies corresponding ports. Its colorings are
pairs of proper assignments agreeing on those edges. The order of
the ports can implement any chosen identification. -/
def splice (x : Tally g) (y : Tally b) :=
  x.items.flatMap fun f =>
    (y.items.filter fun h => b.trace h == g.trace f).map fun h => (f,h)

theorem splice_iff (x : Tally g) (y : Tally b) (f : α → Hue) (h : β → Hue) :
    (f,h) ∈ splice x y ↔ g.valid f ∧ b.valid h ∧ b.trace h = g.trace f := by
  simp [splice,x.exact_mem,y.exact_mem]

theorem splice_distinct (x : Tally g) (y : Tally b) : (splice x y).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro f _
    exact List.Pairwise.map _ (fun _ _ ne e => ne (Prod.mk.inj e).2)
      (List.Pairwise.filter _ y.distinct)
  · refine List.Pairwise.imp ?_ x.distinct
    intro a b ne u hu v hv e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact ne (Prod.mk.inj e).1

theorem splice_count (x : Tally g) (y : Tally b) :
    (splice x y).length = matched x.traces y.traces := by
  simp only [splice,List.length_flatMap,matched,Tally.traces,List.map_map,
    Function.comp_def,List.length_map,List.count_eq_countP,List.countP_map]
  simp only [List.countP_eq_length_filter]

/-- The denominator 3 or 6 follows from incidence parity and relabeling.
No recurrence for specialized ranks is used in this count. -/
theorem denominator (x : Tally g) (y : Tally b) :
    divisor s * (splice x y).length = x.items.length * y.items.length := by
  rw [splice_count,simplify_match _ _ (y.traces.count (standard s))
      (fun p hp => y.uniform p (x.pattern p hp)),Tally.traces,List.length_map,
      Nat.mul_left_comm,y.split]

/-- A step witnessed by two finite fragment enumerations. -/
def Spliced (s : Kind) (t u v : Nat) : Prop :=
  ∃ (X Y : Type) (G : Fragment X s) (H : Fragment Y s) (x : Tally G) (y : Tally H),
     x.items.length = t ∧ y.items.length = u ∧ (splice x y).length = v

theorem Spliced.count {t u v : Nat} (h : Spliced s t u v) : divisor s * v = t*u := by
  obtain ⟨_,_,_,_,x,y,rfl,rfl,rfl⟩ := h
  exact denominator x y

/-- Failure already on a finite initial segment of connected sums.
Here the only hypothetical transfer rule concerns the deficits. -/
theorem no_iteration (s : Kind) (T D : Nat → Nat)
    (ht : T 1 = 60) (hd : D 1 = 2)
    (joins : ∀ n, 0 < n → n < limit s →
      Spliced s (T n) 60 (T (n+1)))
    (rank : ∀ n, 0 < n → D n ≤ T n) :
    ¬ ∀ n, 0 < n → n < limit s →
      proposed s (T n) (D n) 60 2 (D (n+1)) := by
  intro law
  exact impossible s ⟨ht,hd,fun n p k => (joins n p k).count,law⟩ rank

end JFlat.Join
