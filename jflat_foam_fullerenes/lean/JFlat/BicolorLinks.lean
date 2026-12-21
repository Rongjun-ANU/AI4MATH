/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.LinkShapes

/-! Local two-color surfaces. An edge is a polygon corner, including
its multiplicity. The retained graph will be a subdivision of a single
loop, or empty. This requires more than just the vertex degrees. -/

namespace JFlat.Disk.Spherical.Germ.Bicolor

abbrev Net := Germ.Graph

def degree (g : Net) (v : Nat) := (ends g).count v
def Even (g : Net) := ∀ v, degree g v = 0 ∨ degree g v = 2
def Circle (g : Net) := Model g .regular
def Shape (g : Net) := g = [] ∨ Circle g
def Part (g r : Net) := ∃ s : Net, g.Perm (r ++ s)

variable {p x y : Nat} {g h r l : Net} {a b : Pair}

theorem degree_perm (ord : g.Perm h) (v : Nat) : degree g v = degree h v :=
  (ord.flatMap_right (fun e : Pair => [e.1,e.2])).count_eq v

theorem absent {v : Nat} : degree g v = 0 ↔ v ∉ ends g := List.count_eq_zero

theorem degree_cons (a : Pair) (r : Net) (v : Nat) :
    degree (a::r) v = degree r v + (if a.2 = v then 1 else 0) +
      (if a.1 = v then 1 else 0) := by
  rcases a with ⟨x,y⟩
  simp [degree,ends,List.count_cons]

theorem count_touched (p : Nat) (ok : proper g) :
    degree g p = g.countP (hasEnd p) := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    have ne := ok a (by simp)
    rw [degree_cons,ih (fun e he => ok _ (List.mem_cons_of_mem _ he)),List.countP_cons]
    by_cases h : a.1 = p
    · have h' : a.2 ≠ p := fun e => ne (h.trans e.symm)
      simp [hasEnd,h,h']
    · simp [hasEnd,h]

def Joins (a : Pair) (p x : Nat) := a = (p,x) ∨ a = (x,p)

theorem segment (e : Joins a p x) (r : Net) (v : Nat) :
    degree (a::r) v = degree r v + (if p = v then 1 else 0) + (if x = v then 1 else 0) := by
  rw [degree_cons]
  rcases e with rfl|rfl <;> simp only <;> omega

theorem expand (e : Joins a p x) (f : Joins b p y) (r : Net) (v : Nat) :
    degree (a::b::r) v = degree ((x,y)::r) v + (if p = v then 2 else 0) := by
  rw [segment e,segment f,degree_cons]
  simp only
  by_cases z : p = v <;> simp only [z,↓reduceIte] <;> omega

theorem even_shrink (e : Joins a p x) (f : Joins b p y)
    (ord : h.Perm (a::b::r)) (d : Even h) : Even ((x,y)::r) := by
  intro v
  specialize d v
  rw [degree_perm ord,expand e f] at d
  split at d <;> omega

theorem same_degree (e : Joins a p x) (f : Joins b p y)
    (ord : h.Perm (a::b::r)) (fresh : p ∉ ends ((x,y)::r)) (v : Nat) :
    degree h v = if p = v then 2 else degree ((x,y)::r) v := by
  rw [degree_perm ord,expand e f]
  by_cases z : p = v
  · subst v
    simp [absent.mpr fresh]
  · simp [z]

theorem insert (e : Joins a p x) (f : Joins b p y)
    (fresh : p ∉ ends ((x,y)::r)) (ord : h.Perm (a::b::r))
    (old : Shape ((x,y)::r)) : Shape h := by
  rcases old with bad|⟨c,term,sub⟩
  · contradiction
  · exact .inr ⟨c,term,.insert sub fresh e f ord⟩

theorem part_mem (s : Part g r) {e : Pair} (h : e ∈ r) : e ∈ g := by
  obtain ⟨_,ord⟩ := s
  exact ord.mem_iff.mpr (List.mem_append_left _ h)

theorem part_end (s : Part g r) {v : Nat} (h : v ∈ ends r) : v ∈ ends g := by
  obtain ⟨e,he,hv⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨e,part_mem s he,hv⟩

theorem part_proper (s : Part g r) (ok : proper g) : proper r :=
  fun e h => ok e (part_mem s h)

theorem part_simple (s : Part g r) (ok : (g.map edge).Nodup) : (r.map edge).Nodup := by
  obtain ⟨c,ord⟩ := s
  have nd := (ord.map edge).nodup ok
  rw [List.map_append] at nd
  exact (List.nodup_append.mp nd).1

/-- Removing two incidences at a degree-two vertex. In particular the
replacement edge is between old vertices. -/
theorem reduce (ok : proper g) (d : degree g p = 2) :
    ∃ a b x y r, g.Perm (a::b::r) ∧ Joins a p x ∧ Joins b p y ∧
      p ∉ ends ((x,y)::r) ∧ proper r := by
  let hit := g.filter (hasEnd p)
  let rest := g.filter fun e => !hasEnd p e
  have ord : (hit ++ rest).Perm g := List.filter_append_perm (hasEnd p) g
  have len : hit.length = 2 := by rw [count_touched p ok,List.countP_eq_length_filter] at d; exact d
  obtain ⟨a,b,he⟩ : ∃ a b, hit = [a,b] := by
    cases hs : hit with
    | nil => rw [hs] at len; contradiction
    | cons a tail =>
      rw [hs] at len
      cases tail with
      | nil => simp at len
      | cons b tail =>
        have z := List.length_eq_zero_iff.mp (show tail.length = 0 by simp only [List.length_cons] at len; omega)
        exact ⟨a,b,by rw [z]⟩
  have good (e : Pair) (m : e ∈ hit) : p ≠ far p e ∧ Joins e p (far p e) := by
    obtain ⟨hm,hp⟩ := List.mem_filter.mp m
    exact direction hp (ok e hm)
  obtain ⟨na,ja⟩ := good a (by simp [he])
  obtain ⟨nb,jb⟩ := good b (by simp [he])
  rw [he] at ord
  refine ⟨a,b,far p a,far p b,rest,ord.symm,ja,jb,?_,?_⟩
  · have fr : p ∉ ends rest := untouched
    change p ∉ far p a :: far p b :: ends rest
    simp only [List.mem_cons]
    exact fun h => h.elim na fun k => k.elim nb fr
  · exact fun e m => ok e (List.mem_filter.mp m).1


theorem edge_key (e : Joins a p x) : edge a = edge (p,x) := by
  rcases e with rfl|rfl
  · rfl
  · simp [edge,Nat.min_comm,Nat.max_comm]

theorem no_parallel (e : Joins a p x) (f : Joins b p x)
    (ord : g.Perm (a::b::r)) (ok : (g.map edge).Nodup) : False := by
  have nd := (ord.map edge).nodup ok
  rw [List.map_cons,List.map_cons,List.nodup_cons] at nd
  exact nd.1 (List.mem_cons.mpr (.inl ((edge_key e).trans (edge_key f).symm)))

theorem loop_rest {vs : List Nat} (limit : vs.length ≤ 2) (ok : proper r)
    (cover : ∀ v ∈ ends ((x,x)::r), v ∈ vs) (d : Even ((x,x)::r)) :
    r = [] := by
  have gone : x ∉ ends r := by
    apply absent.mp
    specialize d x
    rw [degree_cons] at d
    simp only [↓reduceIte] at d
    omega
  cases r with
  | nil => rfl
  | cons e r =>
    rcases e with ⟨y,z⟩
    change x ∉ y :: z :: ends r at gone
    have yz : y ≠ z := ok _ (List.mem_cons_self ..)
    have nd : [x,y,z].Nodup := by
      simp only [List.mem_cons,not_or] at gone
      simp [gone.1,gone.2.1,yz]
    have sub : [x,y,z] ⊆ vs := by
      intro v hv
      apply cover
      change v ∈ x :: x :: y :: z :: ends r
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl <;> simp
    have len : 3 ≤ vs.length := nd.length_le_of_subset sub
    omega

/-- Among two-regular loop-free graphs on at most four vertices the
only disconnected nonempty possibility is two disjoint bigons. Simplicity
at size four excludes this case. Contracting one vertex proves the
stronger conclusion of an explicit subdivision of a loop. -/
theorem small (vs : List Nat) (limit : vs.length ≤ 4)
    (cover : ∀ v ∈ ends g, v ∈ vs) (ok : proper g) (two : Even g)
    (simple : vs.length = 4 → (g.map edge).Nodup) : Shape g := by
  induction vs generalizing g with
  | nil =>
    cases g with
    | nil => exact .inl rfl
    | cons e r =>
      rcases e with ⟨x,y⟩
      exact False.elim (List.not_mem_nil (cover x (List.mem_cons_self ..)))
  | cons p vs ih =>
    rw [List.length_cons] at limit simple
    by_cases hp : p ∈ ends g
    · have d := (two p).resolve_left (fun e => absent.mp e hp)
      obtain ⟨a,b,x,y,r,ord,ja,jb,fresh,pr⟩ := reduce ok d
      have d' := even_shrink ja jb ord two
      have cv : ∀ v ∈ ends ((x,y)::r), v ∈ vs := by
        intro v hv
        have ne : p ≠ v := fun eq => fresh (eq.symm ▸ hv)
        have old : v ∈ ends g := by
          by_cases z : v ∈ ends g
          · exact z
          · have h := absent.mpr z
            rw [same_degree ja jb ord fresh,ite_eq_right ne] at h
            exact False.elim (absent.mp h hv)
        exact (List.mem_cons.mp (cover v old)).resolve_left ne.symm
      apply insert ja jb fresh ord
      by_cases eq : x = y
      · subst y
        have len : vs.length ≤ 2 := by
          have bad : vs.length+1 ≠ 4 := fun e => no_parallel ja jb ord (simple e)
          omega
        rw [loop_rest len pr cv d']
        exact .inr (loop _)
      · have proper' : proper ((x,y)::r) := by
          intro e he
          rcases List.mem_cons.mp he with rfl|k
          · exact eq
          · exact pr e k
        exact ih (by omega) cv proper' d' (by intro e; omega)
    · have cv : ∀ v ∈ ends g, v ∈ vs := by
        intro v hv
        exact (List.mem_cons.mp (cover v hv)).resolve_left (fun e => hp (e ▸ hv))
      exact ih (by omega) cv ok two (by intro e; omega)

theorem terminal {k : Link} (base : Terminal g k) (s : Part g r)
    (two : Even r) : Shape r := by
  have cv (v : Nat) (hv : v ∈ ends r) :
      v ∈ (ends g).eraseDups := List.mem_eraseDups.mpr (part_end s hv)
  cases k with
  | regular =>
    obtain ⟨x,rfl⟩ := base
    obtain ⟨u,h⟩ := s
    have eq := h.symm.eq_singleton
    cases r with
    | nil => exact .inl rfl
    | cons a r =>
      simp only [List.cons_append,List.cons.injEq,List.append_eq_nil_iff] at eq
      rw [eq.1,eq.2.1]
      exact .inr (loop _)
  | seam =>
    obtain ⟨ok,n,_⟩ := base
    exact small _ (by omega) cv (part_proper s ok) two (by intro e; omega)
  | tetra =>
    obtain ⟨ok,n,uniq,_⟩ := base
    exact small _ (by omega) cv (part_proper s ok) two (fun _ => part_simple s uniq)



/-- Pull out one particular occurrence from a multiset partition. No
injectivity of endpoint pairs is needed. -/
theorem select_first (ord : (a::g).Perm (r ++ l)) :
    (∃ t, r.Perm (a::t) ∧ g.Perm (t ++ l)) ∨
    (∃ t, l.Perm (a::t) ∧ g.Perm (r ++ t)) := by
  have mem := ord.mem_iff.mp (List.mem_cons_self ..)
  rcases List.mem_append.mp mem with yes|no
  · obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp yes
    have move : (u ++ a::v).Perm (a::(u ++ v)) := List.perm_middle
    exact .inl ⟨_,move,(ord.trans (move.append_right l)).cons_inv⟩
  · obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp no
    have move : (u ++ a::v).Perm (a::(u ++ v)) := List.perm_middle
    exact .inr ⟨_,move,((ord.trans (move.append_left r)).trans List.perm_middle).cons_inv⟩

theorem fresh_parts (fresh : p ∉ ends ((x,y)::g)) (s : Part g l) :
    p ≠ x ∧ p ≠ y ∧ p ∉ ends l := by
  change p ∉ x :: y :: ends g at fresh
  simp only [List.mem_cons,not_or] at fresh
  exact ⟨fresh.1,fresh.2.1,fun h => fresh.2.2 (part_end s h)⟩

theorem lonely (e : Joins a p x) (ord : h.Perm (a::r))
    (fresh : p ∉ ends r) (ne : p ≠ x) (two : Even h) : False := by
  specialize two p
  rw [degree_perm ord,segment e,absent.mpr fresh,ite_eq_left rfl,ite_eq_right ne.symm] at two
  omega

/-- At each inserted vertex, either both new segments survive, or neither
does. Descend to the terminal graph, then recover the subdivisions of the
surviving cycle in their original order. -/
theorem retained_shape {k : Link} (base : Terminal g k) (sub : Subdivision g h)
    (s : Part h r) (two : Even r) : Shape r := by
  induction sub generalizing r with
  | same => exact terminal base s two
  | @insert h rest p x y a b _ fresh first last order ih =>
    obtain ⟨l,ord⟩ := s
    have both := order.symm.trans ord
    rcases select_first both with ⟨u,h₁,e₁⟩|⟨u,h₁,e₁⟩
    · rcases select_first e₁ with ⟨v,h₂,e₂⟩|⟨v,_,e₂⟩
      · have reord := h₁.trans (h₂.cons a)
        have keep : Part ((x,y)::rest) ((x,y)::v) := ⟨l,e₂.cons (x,y)⟩
        have new : p ∉ ends ((x,y)::v) := fun m => fresh (part_end keep m)
        exact insert first last new reord (ih keep (even_shrink first last reord two))
      · have dis := fresh_parts fresh (show Part rest u from ⟨v,e₂⟩)
        exact False.elim (lonely first h₁ dis.2.2 dis.1 two)
    · clear h₁
      rcases select_first e₁ with ⟨v,h₂,e₂⟩|⟨v,_,e₂⟩
      · have dis := fresh_parts fresh (show Part rest v from ⟨u,e₂⟩)
        exact False.elim (lonely last h₂ dis.2.2 dis.2.1 two)
      · have keep : Part ((x,y)::rest) r :=
          ⟨(x,y)::v,(e₂.cons (x,y)).trans List.perm_middle.symm⟩
        exact ih keep two

def LocalDegree (g : Net) := ∀ v, degree g v = 0 ∨ degree g v = 2 ∨ degree g v = 3

theorem terminal_degree {k : Link} (base : Terminal g k) : LocalDegree g := by
  intro v
  by_cases m : v ∈ ends g
  · cases k with
    | regular =>
      obtain ⟨x,rfl⟩ := base
      change v ∈ [x,x] at m
      have eq : v = x := by simpa using m
      subst v
      exact .inr (.inl (by simp [degree,ends]))
    | seam => exact .inr (.inr (base.2.2 v m))
    | tetra => exact .inr (.inr (base.2.2.2 v m))
  · exact .inl (absent.mpr m)

theorem valences {k : Link} (m : Model g k) : LocalDegree g := by
  obtain ⟨u,base,sub⟩ := m
  induction sub with
  | same => exact terminal_degree base
  | insert _ fresh first last order ih =>
    intro v
    rw [same_degree first last order fresh]
    split
    · exact .inr (.inl rfl)
    · exact ih v

theorem three_persists {v : Nat} (sub : Subdivision g h) (d : degree g v = 3) :
    degree h v = 3 := by
  induction sub with
  | same => exact d
  | insert _ fresh first last order ih =>
    rw [same_degree first last order fresh]
    split
    · rename_i e
      subst v
      have bad := absent.mpr fresh
      exact False.elim (by omega)
    · exact ih

theorem has_three {k : Link} (m : Model g k) (singular : k ≠ .regular) :
    ∃ v, degree g v = 3 := by
  obtain ⟨u,base,sub⟩ := m
  have nonempty : ends u ≠ [] := by
    intro e
    cases k with
    | regular => contradiction
    | seam => have a := base.2.1; simp [e] at a
    | tetra => have a := base.2.1; simp [e] at a
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
  refine ⟨v,three_persists sub ?_⟩
  cases k with
  | regular => contradiction
  | seam => exact base.2.2 v hv
  | tetra => exact base.2.2.2 v hv



/-! Each occurrence is a link edge together with the ID of its incident
polygon. A single global assignment colors all uses of the same ID. -/

abbrev Corners := List (Pair × Nat)

def around (cs : Corners) (F : Nat → Nat) (v : Nat) :=
  (cs.filter fun e => hasEnd v e.1).map fun e => F e.2

/-- At an ordinary seam each color occurs once. At a bivalent subdivision
the two occurrences belong to a single color. -/
def Legal (cs : Corners) (F : Nat → Nat) :=
  ∀ v, (degree (cs.map Prod.fst) v = 2 → ∃ c : Nat, c < 3 ∧ around cs F v = [c,c]) ∧
    (degree (cs.map Prod.fst) v = 3 → (around cs F v).Perm [0,1,2])

def keep (i j : Fin 3) (c : Nat) := c == i.val || c == j.val

def selected (cs : Corners) (F : Nat → Nat) (i j : Fin 3) : Net :=
  (cs.filter fun e => keep i j (F e.2)).map Prod.fst

variable {cs : Corners} {F : Nat → Nat} {i j : Fin 3} {k : Link}

theorem selected_part (cs : Corners) (F : Nat → Nat) (i j : Fin 3) :
    Part (cs.map Prod.fst) (selected cs F i j) :=
  (List.filter_sublist.map Prod.fst).exists_perm_append

theorem local_count (ok : proper (cs.map Prod.fst)) (F : Nat → Nat)
    (i j : Fin 3) (v : Nat) :
    degree (selected cs F i j) v = (around cs F v).countP (keep i j) := by
  rw [count_touched v (part_proper (selected_part cs F i j) ok)]
  simp only [selected,around,List.countP_map,List.countP_filter,Function.comp_def,Bool.and_comm]

theorem keeps_two : ∀ i j : Fin 3, i ≠ j → [0,1,2].countP (keep i j) = 2 := by decide

theorem trivalent (ok : proper (cs.map Prod.fst)) (law : Legal cs F) (diff : i ≠ j)
    (v : Nat) (d : degree (cs.map Prod.fst) v = 3) :
    degree (selected cs F i j) v = 2 := by
  rw [local_count ok,((law v).2 d).countP_eq (keep i j)]
  exact keeps_two i j diff

theorem local_degrees (ok : proper (cs.map Prod.fst))
    (m : Model (cs.map Prod.fst) k) (law : Legal cs F) (diff : i ≠ j) :
    Even (selected cs F i j) := by
  intro v
  rcases valences m v with z|d|t
  · exact .inl (absent.mpr fun hv => absent.mp z (part_end (selected_part cs F i j) hv))
  · obtain ⟨c,_,e⟩ := (law v).1 d
    rw [local_count ok,e]
    cases b : keep i j c <;> simp [b]
  · exact .inr (trivalent ok law diff v t)

/-- The retained link is empty or a subdivision of one loop. In the seam
and tetrahedral cases it is always the latter. The proof applies to the
actual ordered list of corners, including repeated edge pairs. -/
theorem bicolored (ok : proper (cs.map Prod.fst))
    (m : Model (cs.map Prod.fst) k) (law : Legal cs F) (diff : i ≠ j) :
    proper (selected cs F i j) ∧
    (selected cs F i j = [] ∨ Model (selected cs F i j) .regular) ∧
    (k ≠ .regular → Model (selected cs F i j) .regular) := by
  have part := selected_part cs F i j
  have shape : Shape (selected cs F i j) := by
    obtain ⟨g,base,sub⟩ := m
    exact retained_shape base sub part (local_degrees ok ⟨g,base,sub⟩ law diff)
  refine ⟨part_proper part ok,shape,?_⟩
  intro singular
  rcases shape with e|circle
  · obtain ⟨v,d⟩ := has_three m singular
    have bad := trivalent ok law diff v d
    rw [e] at bad
    contradiction
  · exact circle

theorem from_link (ok : proper (cs.map Prod.fst))
    (test : link (cs.map Prod.fst) = some k) (law : Legal cs F) (diff : i ≠ j) :
    selected cs F i j = [] ∨ ∃ v, Subdivision [(v,v)] (selected cs F i j) := by
  rcases (bicolored ok (sound ok test) law diff).2.1 with e|⟨g,base,sub⟩
  · exact .inl e
  · obtain ⟨v,rfl⟩ := base
    exact .inr ⟨v,sub⟩


end JFlat.Disk.Spherical.Germ.Bicolor
