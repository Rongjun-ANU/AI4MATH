/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Walls

/-! Interpret the link recognizer as a sequence of actual subdivisions of
a circle, the theta graph or the complete graph on four vertices.
Edges are undirected and are counted with multiplicity. -/
namespace JFlat.Disk.Spherical.Germ

abbrev Graph := List Pair

def proper (g : Graph) := ∀ e ∈ g, e.1 ≠ e.2
def hasEnd (p : Nat) (e : Pair) := e.1 == p || e.2 == p
def far (p : Nat) (e : Pair) := if e.1 == p then e.2 else e.1
def ends (g : Graph) := g.flatMap fun (x,y) => [x,y]
def edge (e : Pair) := (min e.1 e.2, max e.1 e.2)

/-- Insert a fresh vertex on the selected edge. Either orientation
of each new segment is allowed and the old edge may be a loop. -/
inductive Subdivision : Graph → Graph → Prop
  | same (g : Graph) : Subdivision g g
  | insert {g h rest : Graph} {p x y : Nat} {a b : Pair}
      (earlier : Subdivision g ((x,y)::rest))
      (fresh : p ∉ ends ((x,y)::rest))
      (first : a = (p,x) ∨ a = (x,p)) (last : b = (p,y) ∨ b = (y,p))
      (order : h.Perm (a::b::rest)) : Subdivision g h

def Terminal (g : Graph) (l : Link) : Prop :=
  match l with
  | .regular => ∃ x, g = [(x,x)]
  | .seam => proper g ∧ (ends g).eraseDups.length = 2 ∧
      ∀ i ∈ ends g, (ends g).count i = 3
  | .tetra => proper g ∧ (ends g).eraseDups.length = 4 ∧
      (g.map edge).Nodup ∧ ∀ i ∈ ends g, (ends g).count i = 3

def Model (h : Graph) (l : Link) := ∃ g, Terminal g l ∧ Subdivision g h

theorem loop (x : Nat) : Model [(x,x)] .regular :=
  ⟨_,⟨x,rfl⟩,.same _⟩

theorem direction {p : Nat} {e : Pair} (touch : hasEnd p e) (ok : e.1 ≠ e.2) :
    p ≠ far p e ∧ (e = (p,far p e) ∨ e = (far p e,p)) := by
  rcases e with ⟨x,y⟩
  simp [hasEnd] at touch
  change x ≠ y at ok
  rcases touch with rfl | rfl
  · simp [far,ok]
  · simp [far,ok,Ne.symm ok]

theorem untouched {p : Nat} {g : Graph} :
    p ∉ ends (g.filter fun e => !hasEnd p e) := by
  simp [ends,hasEnd]
  grind

theorem pulled {g h : Graph} (p : Nat) (ok : proper g) (eq : contract p g = some h) :
    (proper h ∨ ∃ x, h = [(x,x)]) ∧
    ∀ {c}, Subdivision c h → Subdivision c g := by
  have stay (e : g = h) : (proper h ∨ ∃ x, h = [(x,x)]) ∧
      ∀ {c}, Subdivision c h → Subdivision c g := by
    subst h
    exact ⟨.inl ok,fun s => s⟩
  let rest := g.filter fun e => !hasEnd p e
  have ord := List.filter_append_perm (hasEnd p) g
  have good : proper rest := fun e he => ok e (List.mem_filter.mp he).1
  rw [contract,List.partition_eq_filter_filter] at eq
  unfold hasEnd at ord
  generalize he : g.filter (fun (x,y) => x == p || y == p) = hit at eq
  change g.filter (hasEnd p) = hit at he
  change (g.filter (hasEnd p) ++ rest).Perm g at ord
  rw [he] at ord
  have full (e : Pair) (v : e ∈ hit) :=
    List.mem_filter.mp (he.symm ▸ v : e ∈ g.filter (hasEnd p))
  match hit with
  | [] => exact stay (Option.some.inj eq)
  | [_] => contradiction
  | [a,b] =>
    obtain ⟨ca,ha⟩ := full a (by simp)
    obtain ⟨cb,hb⟩ := full b (by simp)
    obtain ⟨da,fa⟩ := direction ha (ok a ca)
    obtain ⟨db,fb⟩ := direction hb (ok b cb)
    have fresh : p ∉ ends ((far p a,far p b)::rest) := by
      have t : p ∉ ends rest := untouched
      simp only [ends,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_cons] at t ⊢
      exact fun v => v.elim da fun w => w.elim db t
    have splitAt : ∀ {c}, Subdivision c ((far p a,far p b)::rest) → Subdivision c g :=
      fun s => Subdivision.insert s fresh fa fb ord.symm
    change (if far p a == far p b then (do
                    guard rest.isEmpty
                    return [(far p a,far p a)])
      else some ((far p a,far p b)::rest)) = some h at eq
    by_cases same : far p a = far p b
    · simp only [same,beq_self_eq_true,↓reduceIte] at eq
      cases r : rest with
      | nil =>
        rw [r] at eq
        have t := Option.some.inj eq
        subst h
        rw [r,same] at splitAt
        exact ⟨.inr ⟨_,rfl⟩,splitAt⟩
      | cons _ _ => rw [r] at eq; contradiction
    · rw [ite_eq_right (by simpa using same)] at eq
      have t := Option.some.inj eq
      subst h
      refine ⟨.inl ?_,splitAt⟩
      intro e m
      rcases List.mem_cons.mp m with rfl | j
      · exact same
      · exact good e j
  | [_,_,_] => exact stay (Option.some.inj eq)
  | _::_::_::_::_ => contradiction

def scan (ps : List Nat) (ls : Graph) : Option Link := do
  let mut a := ls
  for p in ps do
    if let [(u,v)] := a then
      if u == v then return .regular
    a ← contract p a
  if let [(u,v)] := a then
    if u == v then return .regular
  let ns := a.flatMap (fun (x,y) => [x,y])
  guard (a.all fun (x,y) => x != y)
  let vs := ns.eraseDups
  guard (vs.all fun x => ns.count x == 3)
  if vs.length == 2 then return .seam
  guard (vs.length == 4 && (a.map fun (x,y) => (min x y,max x y)).Nodup)
  return .tetra

theorem recognize (g : Graph) : link g = scan [0,1,2,3,4] g := by
  rw [link,Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

def classify (a : Graph) : Option Link := do
  let ns := ends a
  guard (a.all fun (x,y) => x != y)
  let vs := ns.eraseDups
  guard (vs.all fun x => ns.count x == 3)
  if vs.length == 2 then return .seam
  guard (vs.length == 4 && (a.map edge).Nodup)
  return .tetra

theorem exit {g : Graph} {l : Link} (ok : proper g) (h : classify g = some l) :
    Model g l := by
  have first : (g.all fun (x,y) => x != y) = true :=
    List.all_eq_true.mpr fun e m => bne_iff_ne.mpr (ok e m)
  by_cases d : ((ends g).eraseDups.all fun x => (ends g).count x == 3) = true
  case neg =>
    simp [classify,guard,first,d] at h
    contradiction
  have c : ∀ i ∈ ends g, (ends g).count i = 3 :=
    fun i hi => eq_of_beq (List.all_eq_true.mp d i (List.mem_eraseDups.mpr hi))
  by_cases t : (ends g).eraseDups.length = 2
  · simp only [classify,first,d,t,beq_self_eq_true,guard,↓reduceIte,pure_bind] at h
    have v : l = .seam := (Option.some.inj (show some Link.seam = some l from h)).symm
    subst l
    exact ⟨g,⟨ok,t,c⟩,.same _⟩
  have n : ((ends g).eraseDups.length == 2) = false := beq_eq_false_iff_ne.mpr t
  by_cases a : ((ends g).eraseDups.length == 4 && decide (g.map edge).Nodup) = true
  case neg =>
    simp only [classify,first,d,n,a,guard,↓reduceIte,pure_bind] at h
    contradiction
  simp only [classify,first,d,n,a,guard,↓reduceIte,pure_bind] at h
  have v : l = .tetra := (Option.some.inj (show some Link.tetra = some l from h)).symm
  subst l
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  exact ⟨g,⟨ok,a.1,a.2,c⟩,.same _⟩

theorem root {g : Graph} {l : Link} (ok : proper g) (test : scan [] g = some l) :
    Model g l := by
  apply exit ok
  suffices r : scan [] g = classify g from r.symm.trans test
  match g with
  | [] => rfl
  | [(x,y)] =>
    have ne : (x == y) = false := beq_eq_false_iff_ne.mpr (ok (x,y) (by simp))
    simp only [scan,List.forIn_nil,pure_bind,ne]
    rfl
  | _::_::_ => rfl

theorem step (p : Nat) (ps : List Nat) (g : Graph) (ok : proper g) :
    scan (p::ps) g = (contract p g >>= scan ps) := by
  match g with
  | [] =>
    simp only [scan,List.forIn_cons]
    cases contract p [] <;> rfl
  | [(x,y)] =>
    have ne : (x == y) = false := beq_eq_false_iff_ne.mpr (ok (x,y) (by simp))
    rw [scan,List.forIn_cons]
    simp only [ne]
    cases contract p [(x,y)] <;> rfl
  | a::b::es =>
    simp only [scan,List.forIn_cons]
    cases contract p (a::b::es) <;> rfl

theorem sound {g : Graph} {l : Link} (ok : proper g) (test : link g = some l) :
    Model g l := by
  rw [recognize] at test
  generalize ([0,1,2,3,4] : List Nat) = ps at test
  have u : proper g ∨ ∃ x, g = [(x,x)] := .inl ok
  clear ok
  induction ps generalizing g with
  | nil =>
    rcases u with v | ⟨x,rfl⟩
    · exact root v test
    · simp only [scan,List.forIn_nil,pure_bind,beq_self_eq_true,↓reduceIte] at test
      exact (Option.some.inj test) ▸ loop x
  | cons p ps ih =>
    rcases u with v | ⟨x,rfl⟩
    · rw [step p ps g v] at test
      cases r : contract p g with
      | none => rw [r] at test; contradiction
      | some h =>
        rw [r] at test
        have k := pulled p v r
        obtain ⟨a,m,j⟩ := ih test k.1
        exact ⟨a,m,k.2 j⟩
    · rw [scan,List.forIn_cons] at test
      simp only [beq_self_eq_true,↓reduceIte,pure_bind] at test
      exact (Option.some.inj test) ▸ loop x

end JFlat.Disk.Spherical.Germ
