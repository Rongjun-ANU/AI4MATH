/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import Init

/-! Section 6.3. Every perfect matching in a cubic bipartite graph
extends to a Tait coloring. Edges have distinct names even in the
presence of parallel edges. No bound on the number of components or
vertices is required. -/

namespace JFlat.MatchingExtension

variable {E V W : Type}

/-- An involution without fixed points. -/
structure Pairing (E : Type) where
  mate : E → E
  inv : ∀ x, mate (mate x) = x
  free : ∀ x, mate x ≠ x

namespace Pairing

variable (a b : Pairing E)

/-- A step crosses the pair at the first endpoint and then the pair at the
second. Each step represents two moves in the complement of the matching. -/
def step (x : E) := b.mate (a.mate x)

def walk : Nat → E → E
  | 0,x => x
  | n+1,x => step a b (walk n x)

theorem step_inj {x y : E} (h : step a b x = step a b y) : x = y := by
  have e := congrArg (fun z => a.mate (b.mate z)) h
  simpa only [step,b.inv,a.inv] using e

theorem walk_add (m n : Nat) (x : E) :
    walk a b (m+n) x = walk a b m (walk a b n x) := by
  induction m with
  | zero => simp [walk]
  | succ m ih => rw [Nat.succ_add,walk,ih,walk]

theorem walk_first (n : Nat) (x : E) :
    walk a b (n+1) x = walk a b n (step a b x) :=
  walk_add a b n 1 x

/-- No alternating closed walk of odd length. Removing the first and
last pair of moves would give a shorter one. The two base cases would
give a fixed point of one of the involutions. -/
theorem separate (n : Nat) (x : E) : walk a b n x ≠ a.mate x := by
  match n with
  | 0 => exact (a.free x).symm
  | 1 => exact b.free (a.mate x)
  | n+2 =>
    intro h
    apply separate n (step a b x)
    apply step_inj a b
    rw [← walk_first]
    change walk a b (n+2) x = _
    rw [h]
    simp only [step,a.inv,b.inv]

theorem disjoint (m n : Nat) (x : E) :
    walk a b m x ≠ walk a b n (a.mate x) := by
  induction m generalizing n with
  | zero =>
    have h := separate a b n (a.mate x)
    rw [a.inv] at h
    exact h.symm
  | succ m ih =>
    cases n with
    | zero => exact separate a b (m+1) x
    | succ n => exact fun h => ih n (step_inj a b h)

/-- Two forward walks that meet describe the same even class. -/
def Even (x y : E) := ∃ m n, walk a b m x = walk a b n y

theorem same (x : E) : Even a b x x := ⟨0,0,rfl⟩

theorem backwards {x y : E} (h : Even a b x y) : Even a b y x := by
  obtain ⟨m,n,e⟩ := h
  exact ⟨n,m,e.symm⟩

theorem join {x y z : E} (h : Even a b x y) (k : Even a b y z) :
    Even a b x z := by
  obtain ⟨m,n,e⟩ := h
  obtain ⟨p,q,d⟩ := k
  refine ⟨p+m,n+q,?_⟩
  rw [walk_add,walk_add,e,← walk_add,Nat.add_comm p n,walk_add,d]

theorem class_eq {x y : E} (h : Even a b x y) :
    Even a b x = Even a b y := by
  funext z
  exact propext ⟨join a b (backwards a b h),join a b h⟩

def component (x z : E) := Even a b x z ∨ Even a b (a.mate x) z

theorem inhabited (x : E) : ∃ z, component a b x z := ⟨x,.inl (same a b x)⟩

noncomputable def anchor (x : E) : E := Classical.choose (inhabited a b x)

theorem anchor_eq {x y : E} (h : component a b x = component a b y) :
    anchor a b x = anchor a b y := by
  have pick : ∀ P Q : E → Prop, P = Q → ∀ h : ∃ z, P z, ∀ k : ∃ z, Q z,
      Classical.choose h = Classical.choose k := by
    rintro P Q rfl h k
    rfl
  exact pick _ _ h (inhabited a b x) (inhabited a b y)

noncomputable def bit (x : E) : Bool := by
  classical
  exact decide (Even a b x (anchor a b x))

theorem opposite {x y : E} (h : Even a b y (a.mate x)) (k : Even a b (a.mate y) x) :
    bit a b y = !(bit a b x) := by
  have ec : component a b y = component a b x := by
    funext z
    unfold component
    rw [class_eq a b h,class_eq a b k,or_comm]
  have ha := anchor_eq a b ec
  have sp : component a b x (anchor a b x) := Classical.choose_spec (inhabited a b x)
  have notBoth : ¬ (Even a b x (anchor a b x) ∧ Even a b (a.mate x) (anchor a b x)) := by
    rintro ⟨l,r⟩
    obtain ⟨m,n,he⟩ := join a b l (backwards a b r)
    exact disjoint a b m n x he
  unfold bit
  rw [ha,class_eq a b h]
  rcases sp with l|r
  · have q : ¬ Even a b (a.mate x) (anchor a b x) := fun t => notBoth ⟨l,t⟩
    simp [l,q]
  · have q : ¬ Even a b x (anchor a b x) := fun t => notBoth ⟨t,r⟩
    simp [r,q]

theorem flip_first (x : E) : bit a b (a.mate x) = !(bit a b x) := by
  apply opposite a b (same a b _)
  rw [a.inv]
  exact same a b _

theorem flip_second (x : E) : bit a b (b.mate x) = !(bit a b x) := by
  apply opposite a b
  · exact ⟨0,1,by simp only [walk,step,a.inv]⟩
  · exact ⟨1,0,by simp only [walk,step,a.inv,b.inv]⟩

theorem two_color :
    ∃ c : E → Bool, (∀ x, c (a.mate x) = !(c x)) ∧ (∀ x, c (b.mate x) = !(c x)) :=
  ⟨bit a b,flip_first a b,flip_second a b⟩

end Pairing


/-- The three incidence slots at a vertex are occupied by distinct edges
and are exhaustive. Endpoints at the other side may coincide. -/
structure Triple (p : E → V) (v : V) (x y z : E) : Prop where
  xy : x ≠ y
  yz : y ≠ z
  zx : z ≠ x
  slot : ∀ d, p d = v ↔ d = x ∨ d = y ∨ d = z

variable {p : E → V} {q : E → W} {v : V} {x y z : E} {M : E → Prop}

theorem Triple.rotate (t : Triple p v x y z) : Triple p v y z x := by
  refine ⟨t.yz,t.zx,t.xy,fun d => ?_⟩
  rw [t.slot]
  simp only [or_comm,or_left_comm]

theorem Triple.swap (t : Triple p v x y z) : Triple p v x z y := by
  refine ⟨t.zx.symm,t.yz.symm,t.xy.symm,fun d => ?_⟩
  rw [t.slot]
  simp only [or_comm]

def Cubic (p : E → V) := ∀ v, ∃ x y z, Triple p v x y z

def Perfect (p : E → V) (M : E → Prop) :=
  ∀ v, ∃ m, p m = v ∧ M m ∧ ∀ d, p d = v → M d → d = m

abbrev Rest (M : E → Prop) := {e : E // ¬ M e}

def Cover (p : E → V) (M : E → Prop) :=
  ∀ v, ∃ m : E, ∃ x y : Rest M, Triple p v m x.val y.val ∧ M m

theorem split_triples (hc : Cubic p) (hm : Perfect p M) : Cover p M := by
  intro v
  obtain ⟨m,hv,mem,uniq⟩ := hm v
  obtain ⟨x,y,z,t⟩ := hc v
  have r : ∃ a b, Triple p v m a b := by
    rcases (t.slot m).mp hv with e|e|e
    · exact ⟨y,z,e.symm ▸ t⟩
    · exact ⟨z,x,e.symm ▸ t.rotate⟩
    · exact ⟨x,y,e.symm ▸ t.rotate.rotate⟩
  obtain ⟨a,b,u⟩ := r
  have ha : ¬ M a := fun h => u.xy.symm (uniq a ((u.slot a).mpr (.inr (.inl rfl))) h)
  have hb : ¬ M b := fun h => u.zx (uniq b ((u.slot b).mpr (.inr (.inr rfl))) h)
  exact ⟨m,⟨a,ha⟩,⟨b,hb⟩,u,mem⟩

/-- After deleting the matching every vertex has exactly two edges. -/
def Double (p : E → V) :=
  ∀ v, ∃ x y, x ≠ y ∧ ∀ d, p d = v ↔ d = x ∨ d = y

def restrict (p : E → V) (M : E → Prop) := fun e : Rest M => p e.val

theorem Cover.double (s : Cover p M) : Double (restrict p M) := by
  intro v
  obtain ⟨m,a,b,t,hm⟩ := s v
  refine ⟨a,b,fun h => t.yz (congrArg Subtype.val h),fun d => ?_⟩
  change p d.val = v ↔ _
  rw [t.slot]
  have h : d.val ≠ m := fun e => d.property (e.symm ▸ hm)
  simp only [h,false_or,Subtype.ext_iff]

theorem Double.unique (d : Double p) (e : E) :
    ∃ f, p f = p e ∧ f ≠ e ∧ ∀ z, p z = p e → z ≠ e → z = f := by
  obtain ⟨a,b,ne,s⟩ := d (p e)
  rcases (s e).mp rfl with rfl|rfl
  · refine ⟨b,(s b).mpr (.inr rfl),ne.symm,fun z hz hn => ?_⟩
    exact ((s z).mp hz).resolve_left hn
  · refine ⟨a,(s a).mpr (.inl rfl),ne,fun z hz hn => ?_⟩
    exact ((s z).mp hz).resolve_right hn

theorem Double.pairing (d : Double p) :
    ∃ a : Pairing E, ∀ e, p (a.mate e) = p e := by
  let f := fun e => Classical.choose (d.unique e)
  have spec : ∀ e, p (f e) = p e ∧ f e ≠ e ∧
      ∀ z, p z = p e → z ≠ e → z = f e := fun e => Classical.choose_spec (d.unique e)
  have inv : ∀ e, f (f e) = e := fun e =>
    ((spec (f e)).2.2 e (spec e).1.symm (spec e).2.1.symm).symm
  exact ⟨⟨f,inv,fun e => (spec e).2.1⟩,fun e => (spec e).1⟩

theorem complement_pairing (hc : Cubic p) (hm : Perfect p M) :
    ∃ a : Pairing (Rest M), ∀ e, p (a.mate e).val = p e.val :=
  (split_triples hc hm).double.pairing



/-- A Tait coloring on one side gives an exhaustive ordering of the three
incident edges by their colors. This includes both existence and uniqueness
of every color at every vertex. -/
def TaitAt (p : E → V) (c : E → Nat) :=
  ∀ v, ∃ x y z, Triple p v x y z ∧ c x = 0 ∧ c y = 1 ∧ c z = 2

def Tait (p : E → V) (q : E → W) (c : E → Nat) := TaitAt p c ∧ TaitAt q c

noncomputable def paint (M : E → Prop) (u : Rest M → Bool) (e : E) : Nat := by
  classical
  exact if h : M e then 0 else if u ⟨e,h⟩ then 2 else 1

theorem paint_zero (M : E → Prop) (u : Rest M → Bool) (e : E) :
    paint M u e = 0 ↔ M e := by
  unfold paint
  by_cases h : M e
  · simp [h]
  · simp [h]
    split <;> decide

theorem paint_rest (u : Rest M → Bool) (e : Rest M) :
    paint M u e.val = if u e then 2 else 1 := by
  simp [paint,e.property]

theorem paint_proper (s : Cover p M)
    (a : Pairing (Rest M)) (atEnd : ∀ e, p (a.mate e).val = p e.val)
    (u : Rest M → Bool) (opposite : ∀ e, u (a.mate e) = !(u e)) :
    TaitAt p (paint M u) := by
  intro v
  obtain ⟨m,x,y,t,hm⟩ := s v
  have mate : a.mate x = y := by
    have hx : p x.val = v := (t.slot x.val).mpr (.inr (.inl rfl))
    have he := (t.slot (a.mate x).val).mp ((atEnd x).trans hx)
    rcases he with e|e|e
    · exact False.elim ((a.mate x).property (e.symm ▸ hm))
    · exact False.elim (a.free x (Subtype.ext e))
    · exact Subtype.ext e
  have diff := opposite x
  rw [mate] at diff
  have zero := (paint_zero M u m).mpr hm
  cases hx : u x with
  | false =>
    refine ⟨m,x.val,y.val,t,zero,?_⟩
    simp only [paint_rest,diff,hx]
    decide
  | true =>
    refine ⟨m,y.val,x.val,t.swap,zero,?_⟩
    simp only [paint_rest,diff,hx]
    decide

/-- The matching-extension step of Theorem 6.3. The two maps send each
edge to its black and white endpoints. The prescribed matching becomes
exactly color 0. -/
theorem matching_extends (hp : Cubic p) (hq : Cubic q)
    (mp : Perfect p M) (mq : Perfect q M) :
    ∃ c : E → Nat, Tait p q c ∧ ∀ e, c e = 0 ↔ M e := by
  obtain ⟨a,ha⟩ := complement_pairing hp mp
  obtain ⟨b,hb⟩ := complement_pairing hq mq
  obtain ⟨u,ua,ub⟩ := Pairing.two_color a b
  exact ⟨paint M u,⟨paint_proper (split_triples hp mp) a ha u ua,
    paint_proper (split_triples hq mq) b hb u ub⟩,paint_zero M u⟩



variable {c : E → Nat}

theorem TaitAt.range (h : TaitAt p c) (e : E) : c e < 3 := by
  obtain ⟨x,y,z,t,hx,hy,hz⟩ := h (p e)
  rcases (t.slot e).mp rfl with d|d|d <;> rw [d] <;> omega

theorem TaitAt.perfect (h : TaitAt p c) (k : Nat) (hk : k < 3) :
    Perfect p (fun e => c e = k) := by
  intro v
  obtain ⟨x,y,z,t,hx,hy,hz⟩ := h v
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · refine ⟨x,(t.slot x).mpr (.inl rfl),hx,?_⟩
    intro e he ec
    rcases (t.slot e).mp he with d|d|d <;> rw [d] at ec ⊢ <;> first | rfl | omega
  · refine ⟨y,(t.slot y).mpr (.inr (.inl rfl)),hy,?_⟩
    intro e he ec
    rcases (t.slot e).mp he with d|d|d <;> rw [d] at ec ⊢ <;> first | rfl | omega
  · refine ⟨z,(t.slot z).mpr (.inr (.inr rfl)),hz,?_⟩
    intro e he ec
    rcases (t.slot e).mp he with d|d|d <;> rw [d] at ec ⊢ <;> first | rfl | omega

theorem TaitAt.distinct (h : TaitAt p c) (e : p x = p y) (d : x ≠ y) : c x ≠ c y := by
  obtain ⟨m,_,_,u⟩ := h.perfect _ (h.range x) (p y)
  intro eq
  exact d ((u x e rfl).trans (u y rfl eq.symm).symm)

/-- The same six ordered permutations as JFlat.permutations3. -/
def Ordered (r s t : Nat) := (r,s,t) ∈
  [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

theorem ordered_of_distinct (r s t : Nat) (hr : r < 3) (hs : s < 3) (ht : t < 3)
    (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r) : Ordered r s t := by
  have cases3 : ∀ i : Nat, i < 3 → i = 0 ∨ i = 1 ∨ i = 2 := by intro i hi; omega
  rcases cases3 r hr with rfl|rfl|rfl <;>
    rcases cases3 s hs with rfl|rfl|rfl <;>
    rcases cases3 t ht with rfl|rfl|rfl <;>
    revert rs st tr <;> unfold Ordered <;> decide

theorem TaitAt.ordered (h : TaitAt p c) (t : Triple p v x y z) :
    Ordered (c x) (c y) (c z) := by
  have hx := (t.slot x).mpr (.inl rfl)
  have hy := (t.slot y).mpr (.inr (.inl rfl))
  have hz := (t.slot z).mpr (.inr (.inr rfl))
  exact ordered_of_distinct _ _ _ (h.range x) (h.range y) (h.range z)
    (h.distinct (hx.trans hy.symm) t.xy) (h.distinct (hy.trans hz.symm) t.yz)
    (h.distinct (hz.trans hx.symm) t.zx)

theorem matching_iff (hp : Cubic p) (hq : Cubic q) :
    (Perfect p M ∧ Perfect q M) ↔
    ∃ c : E → Nat, Tait p q c ∧ ∀ e, c e = 0 ↔ M e := by
  constructor
  · exact fun h => matching_extends hp hq h.1 h.2
  · rintro ⟨c,h,e⟩
    have eq : M = fun d => c d = 0 := funext fun d => propext (e d).symm
    rw [eq]
    exact ⟨h.1.perfect 0 (by decide),h.2.perfect 0 (by decide)⟩



/-! Specialization to the translation model of H(p,q,t). The three
directions are the ordered edge ports at both ends, including when two
ports have the same neighbor. -/
namespace Grid

inductive Dir
  | stay | east | north

abbrev Cell (p q : Nat) := Fin p × Fin q
abbrev Edge (p q : Nat) := Cell p q × Dir

variable {p q : Nat} [NeZero p] [NeZero q]

theorem assoc {n : Nat} (x y z : Fin n) : x + y + z = x + (y + z) := by
  apply Fin.ext
  simp only [Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

theorem comm {n : Nat} (x y : Fin n) : x + y = y + x := by
  apply Fin.ext
  simp only [Fin.val_add,Nat.add_comm]

theorem plus_minus {n : Nat} [NeZero n] (x y : Fin n) : x + y - y = x := by
  rw [Fin.sub_eq_add_neg,assoc,← Fin.sub_eq_add_neg,Fin.sub_self,Fin.add_zero]

theorem minus_plus {n : Nat} [NeZero n] (x y : Fin n) : x - y + y = x := by
  rw [Fin.sub_eq_add_neg,assoc,comm (-y),← Fin.sub_eq_add_neg,Fin.sub_self,Fin.add_zero]

def jump (t : Fin p) (j : Fin q) : Fin p := if j = 0 then t else 0

def go (t : Fin p) (d : Dir) (x : Cell p q) : Cell p q :=
  match d with
  | .stay => x
  | .east => (x.1 + 1,x.2)
  | .north => (x.1 + jump t (x.2 + 1),x.2 + 1)

def back (t : Fin p) (d : Dir) (x : Cell p q) : Cell p q :=
  match d with
  | .stay => x
  | .east => (x.1 - 1,x.2)
  | .north => (x.1 - jump t x.2,x.2 - 1)

theorem inverse (t : Fin p) (d : Dir) (x : Cell p q) :
    back t d (go t d x) = x ∧ go t d (back t d x) = x := by
  cases d <;> simp [go,back,plus_minus,minus_plus]

theorem port_iff (t : Fin p) (d : Dir) (x y : Cell p q) :
    go t d x = y ↔ x = back t d y := by
  constructor
  · rintro rfl
    exact (inverse t d x).1.symm
  · rintro rfl
    exact (inverse t d y).2

def black (e : Edge p q) : Cell p q := e.1
def white (t : Fin p) (e : Edge p q) := go t e.2 e.1

omit [NeZero p] [NeZero q] in
theorem black_slots (x : Cell p q) :
    Triple black x (x,.stay) (x,.east) (x,.north) := by
  refine ⟨by simp,by simp,by simp,?_⟩
  rintro ⟨z,d⟩
  cases d <;> simp [black]

theorem white_slots (t : Fin p) (y : Cell p q) :
    Triple (white t) y (y,.stay) (back t .east y,.east) (back t .north y,.north) := by
  refine ⟨by simp,by simp,by simp,?_⟩
  rintro ⟨z,d⟩
  cases d <;> simp [white,port_iff]
  rfl

def select (d : Cell p q → Dir) (e : Edge p q) := e.2 = d e.1

def target (t : Fin p) (d : Cell p q → Dir) (x : Cell p q) := go t (d x) x

omit [NeZero p] [NeZero q] in
theorem black_perfect (d : Cell p q → Dir) : Perfect black (select d) := by
  intro x
  refine ⟨(x,d x),rfl,rfl,?_⟩
  rintro ⟨y,a⟩ e h
  change y = x at e
  change a = d y at h
  rw [e] at h ⊢
  rw [h]

theorem white_perfect (t : Fin p) (d : Cell p q → Dir)
    (inj : ∀ x y, target t d x = target t d y → x = y)
    (sur : ∀ y, ∃ x, target t d x = y) :
    Perfect (white t) (select d) := by
  intro y
  obtain ⟨x,hx⟩ := sur y
  refine ⟨(x,d x),hx,rfl,?_⟩
  rintro ⟨z,a⟩ he hs
  change a = d z at hs
  subst a
  have hz : target t d z = y := he
  rw [inj z x (hz.trans hx.symm)]

theorem white_iff (t : Fin p) (d : Cell p q → Dir) :
    Perfect (white t) (select d) ↔
      (∀ x y, target t d x = target t d y → x = y) ∧
      (∀ y, ∃ x, target t d x = y) := by
  constructor
  · intro h
    constructor
    · intro x y e
      obtain ⟨m,_,_,u⟩ := h (target t d y)
      have ha := u (x,d x) e rfl
      have hb := u (y,d y) rfl rfl
      exact congrArg Prod.fst (ha.trans hb.symm)
    · intro y
      obtain ⟨⟨x,a⟩,he,hs,_⟩ := h y
      change a = d x at hs
      subst a
      exact ⟨x,he⟩
  · exact fun h => white_perfect t d h.1 h.2

/-- Each of the three color matchings of a Tait coloring gives the
permutation of cells used in the matching-sign argument. -/
theorem color_permutation (t : Fin p) (c : Edge p q → Nat)
    (h : Tait black (white t) c) (k : Nat) (hk : k < 3) :
    ∃ d : Cell p q → Dir, (∀ e, c e = k ↔ select d e) ∧
      (∀ x y, target t d x = target t d y → x = y) ∧
      (∀ y, ∃ x, target t d x = y) := by
  have one : ∀ x, ∃ a, ∀ r, c (x,r) = k ↔ r = a := by
    intro x
    obtain ⟨⟨y,a⟩,he,hc,u⟩ := h.1.perfect k hk x
    change y = x at he
    subst y
    refine ⟨a,fun r => ⟨fun hr => congrArg Prod.snd (u (x,r) rfl hr),?_⟩⟩
    rintro rfl
    exact hc
  let d := fun x => Classical.choose (one x)
  have select_iff : ∀ e, c e = k ↔ select d e := by
    rintro ⟨x,r⟩
    exact Classical.choose_spec (one x) r
  have eq : (fun e => c e = k) = select d := funext fun e => propext (select_iff e)
  have wh := h.2.perfect k hk
  rw [eq] at wh
  exact ⟨d,select_iff,(white_iff t d).mp wh⟩

/-- A matching written as a permutation of cells choosing one of the
three allowed steps extends in the exact cyclic orders of the manuscript. -/
theorem torus_extension (t : Fin p) (d : Cell p q → Dir)
    (inj : ∀ x y, target t d x = target t d y → x = y)
    (sur : ∀ y, ∃ x, target t d x = y) :
    ∃ C : Cell p q → Dir → Nat,
      (∀ x, Ordered (C x .stay) (C x .east) (C x .north)) ∧
      (∀ y, Ordered (C y .stay) (C (back t .east y) .east)
        (C (back t .north y) .north)) ∧
      ∀ x k, C x k = 0 ↔ k = d x := by
  have b : Cubic (black (p := p) (q := q)) := fun x => ⟨_,_,_,black_slots x⟩
  have w : Cubic (white (q := q) t) := fun y => ⟨_,_,_,white_slots t y⟩
  obtain ⟨c,ok,z⟩ := matching_extends b w (black_perfect d) (white_perfect t d inj sur)
  exact ⟨fun x k => c (x,k),fun x => ok.1.ordered (black_slots x),
    fun y => ok.2.ordered (white_slots t y),fun x k => z (x,k)⟩

end Grid


end JFlat.MatchingExtension
