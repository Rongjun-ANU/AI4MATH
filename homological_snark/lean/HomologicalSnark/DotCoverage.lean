import HomologicalSnark.DotProducts

/-! Exact two-sided coverage of the Table 2 isomorphism classes.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Dots

def Cover {α : Type} (R : α → α → Prop) (xs ys : List α) :=
  (∀ x ∈ xs, ∃ y ∈ ys, R x y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, R x y)

abbrev Equivalent := Cover Iso

def Census (xs reps : List Graph) (n : Nat) :=
  Equivalent xs reps ∧ reps.length = n ∧ reps.Pairwise (fun g h => ¬ Iso g h)

theorem census_of_invariants {xs ys : List Graph} {n : Nat} (h : Equivalent xs ys)
    (size : ys.length = n) (d : (ys.map invariant).Nodup) : Census xs ys n :=
  ⟨h,size,(List.pairwise_map.mp d).imp (fun ne iso => ne iso.invariant_eq)⟩

theorem Equivalent.trans {xs ys zs : List Graph} (p : Equivalent xs ys) (q : Equivalent ys zs) :
    Equivalent xs zs := by
  constructor
  · intro x hx
    obtain ⟨y,hy,i⟩ := p.1 x hx
    obtain ⟨z,hz,j⟩ := q.1 y hy
    exact ⟨z,hz,i.trans j⟩
  · intro z hz
    obtain ⟨y,hy,j⟩ := q.2 z hz
    obtain ⟨x,hx,i⟩ := p.2 y hy
    exact ⟨x,hx,i.trans j⟩

theorem Equivalent.append {xs ys zs ws : List Graph} (p : Equivalent xs ys)
    (q : Equivalent zs ws) : Equivalent (xs ++ zs) (ys ++ ws) := by
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with a|b
    · obtain ⟨y,hy,i⟩ := p.1 x a
      exact ⟨y,List.mem_append_left _ hy,i⟩
    obtain ⟨w,hw,i⟩ := q.1 x b
    exact ⟨w,List.mem_append_right _ hw,i⟩
  · intro y hy
    rcases List.mem_append.mp hy with a|b
    · obtain ⟨x,hx,i⟩ := p.2 y a
      exact ⟨x,List.mem_append_left _ hx,i⟩
    obtain ⟨z,hz,i⟩ := q.2 y b
    exact ⟨z,List.mem_append_right _ hz,i⟩

theorem variants {as bs cs ds : List Part} (p : Cover SamePorts as bs)
    (q : Cover SamePorts cs ds) : Equivalent (products as cs) (products bs ds) := by
  simp only [Cover,Equivalent,products,List.mem_flatMap,List.mem_map]
  constructor
  · rintro _ ⟨c,hc,a,ha,rfl⟩
    obtain ⟨b,hb,u⟩ := p.1 a ha
    obtain ⟨d,hd,v⟩ := q.1 c hc
    exact ⟨glue b d,⟨d,hd,b,hb,rfl⟩,glue_iso u v⟩
  · rintro _ ⟨d,hd,b,hb,rfl⟩
    obtain ⟨a,ha,u⟩ := p.2 b hb
    obtain ⟨c,hc,v⟩ := q.2 d hd
    exact ⟨glue a c,⟨c,hc,a,ha,rfl⟩,glue_iso u v⟩

theorem fixed {xs : List Part} (ok : xs.all properTest = true) : Cover SamePorts xs xs := by
  have r (x) (h : x ∈ xs) := SamePorts.refl (proper_sound (List.all_eq_true.mp ok x h))
  exact ⟨fun x hx => ⟨x,hx,r x hx⟩,fun x hx => ⟨x,hx,r x hx⟩⟩

section
variable {α : Type} [Inhabited α] {R : α → α → Prop} {test : α → α → Nat → Bool}
  {xs ys : List α} {codes : List Nat}

/-- The low byte selects the target. The remaining five-bit digits give
the complete vertex permutation. -/
def scan (test : α → α → Nat → Bool) (ys : List α) : List α → List Nat → Bool
  | [],[] => true
  | x::xs,k::ks => decide (k%256 < ys.length) && test x ys[k%256]! (k/256) && scan test ys xs ks
  | _,_ => false

def full (codes : List Nat) (count : Nat) :=
  (List.range count).all (fun i => (codes.map (·%256)).contains i)

theorem scan_sound (sound : ∀ {x y c}, test x y c = true → R x y)
    (s : scan test ys xs codes = true) (f : full codes ys.length = true) : Cover R xs ys := by
  have h : (∀ x ∈ xs, ∃ y ∈ ys, R x y) ∧
      ∀ k ∈ codes, ∃ x ∈ xs, R x ys[k%256]! := by
    clear f
    induction xs generalizing codes with
    | nil =>
      cases codes with
      | nil => simp
      | cons => contradiction
    | cons x xs ih =>
      cases codes with
      | nil => contradiction
      | cons k ks =>
        simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at s
        obtain ⟨⟨b,t⟩,rest⟩ := s
        have cur := sound t
        obtain ⟨a,d⟩ := ih rest
        constructor
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|hv
          · exact ⟨_,List.mem_iff_getElem.mpr ⟨_,b,(getElem!_pos ys _ b).symm⟩,cur⟩
          exact a v hv
        intro c hc
        rcases List.mem_cons.mp hc with rfl|hc
        · exact ⟨_,List.mem_cons_self,cur⟩
        obtain ⟨v,hv,u⟩ := d c hc
        exact ⟨v,List.mem_cons_of_mem _ hv,u⟩
  refine ⟨h.1,?_⟩
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp f i (List.mem_range.mpr hi)))
  rw [← getElem!_pos ys _ hi]
  exact h.2 k hk

end

def checkPart (x y : Part) (c : Nat) :=
  properTest x && check x.graph y.graph c && x.ports.map (rename c) == y.ports

theorem part_cover {xs ys : List Part} (codes : List Nat)
    (s : scan checkPart ys xs codes = true) (f : full codes ys.length = true) :
    Cover SamePorts xs ys := by
  refine scan_sound ?_ s f
  intro x y c t
  simp only [checkPart,Bool.and_eq_true,beq_iff_eq] at t
  exact ⟨proper_sound t.1.1,_,check_sound t.1.2,t.2⟩

theorem exact_cover {xs ys : List Graph} (codes : List Nat)
    (s : scan check ys xs codes = true) (f : full codes ys.length = true) :
    Equivalent xs ys :=
  scan_sound (fun t => .relabel (check_sound t)) s f

def select {α : Type} [Inhabited α] (xs : List α) (ids : List Nat) := ids.map fun i => xs[i]!

theorem maps {xs : List Graph} {keys ids : List Nat} (k : xs.map invariant = keys)
    (b : (ids.all fun i => decide (i < xs.length)) = true) :
    (select xs ids).map invariant = select keys ids := by
  subst keys
  rw [select,select,List.map_map]
  apply List.map_congr_left
  intro i hi
  have lt := of_decide_eq_true (List.all_eq_true.mp b i hi)
  simp only [Function.comp_apply,getElem!_pos xs i lt,
    getElem!_pos (xs.map invariant) i (by simpa),List.getElem_map]

theorem select_append (xs : List Graph) (a b : List Nat) :
    select xs (a ++ b) = select xs a ++ select xs b := by simp [select]

theorem all_selected {xs : List Graph} {ids : List Nat}
    (b : (ids.all fun i => decide (i < xs.length)) = true)
    (f : ((List.range xs.length).all ids.contains) = true) : Equivalent (select xs ids) xs := by
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have lt := of_decide_eq_true (List.all_eq_true.mp b i hi)
    exact ⟨_,List.mem_iff_getElem.mpr ⟨i,lt,(getElem!_pos xs _ lt).symm⟩,.refl _⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have mem := List.contains_iff_mem.mp (List.all_eq_true.mp f i (List.mem_range.mpr hi))
    exact ⟨_,List.mem_map.mpr ⟨i,mem,getElem!_pos xs _ hi⟩,.refl _⟩

def testKeys : List Graph → List Nat → Bool
  | [],[] => true
  | g::gs,k::ks => (inside g && cubicTest g && fastInvariant g == k) && testKeys gs ks
  | _,_ => false

theorem keys_sound {xs : List Graph} {ks : List Nat} (ok : testKeys xs ks = true) :
    xs.map invariant = ks := by
  induction xs generalizing ks with
  | nil =>
    cases ks with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      simp only [testKeys,Bool.and_eq_true,inside,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
      obtain ⟨⟨⟨b,c⟩,eq⟩,s⟩ := ok
      rw [List.map_cons,ih s,← fast_eq (good_of_edges b) c,eq]

end HomologicalSnark.Dots
