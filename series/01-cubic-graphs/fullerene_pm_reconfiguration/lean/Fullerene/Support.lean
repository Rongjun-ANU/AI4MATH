-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Edges

namespace Fullerene
variable {p n : Nat} {u w v : Word} {x z y : Tile} {a b c : Nat}

/-- At every vertex label the two different incidences by the same side
    of a cut. The middle triple represents selecting side 1 on a subset of
    the changed edges. No matching test is imposed on it. -/
def Lock (a b c l m r d e f : Nat) := ∀ i,
  (l.testBit i = a.testBit i ∧ m.testBit i = b.testBit i ∧ r.testBit i = c.testBit i) ∨
  (l.testBit i = d.testBit i ∧ m.testBit i = e.testBit i ∧ r.testBit i = f.testBit i)

theorem lock_iff {d e f l m r : Nat} (s : Degree a b c) (t : Degree d e f) :
    Lock a b c l m r d e f ↔ Degree l m r ∧ Bits a l d ∧ Bits b m e ∧ Bits c r f := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro i
      rcases h i with ⟨g,j,k⟩ | ⟨g,j,k⟩
      · rw [g,j,k]; exact s i
      · rw [g,j,k]; exact t i
    · intro i; exact (h i).imp And.left And.left
    · intro i; exact (h i).imp (·.2.1) (·.2.1)
    · intro i; exact (h i).imp (·.2.2) (·.2.2)
  · rintro ⟨h,i,j,k⟩ m
    exact vertex_choice _ _ _ _ _ _ _ _ _ (s m) (t m) (h m) (i m) (j m) (k m)

theorem shift_mix (hp : Width p) (ha : a < 2^p) (hb : b < 2^p) (hc : c < 2^p)
    (h : Bits a b c) : Bits (shift p a) (shift p b) (shift p c) := by
  have small : (masks p).all (fun x => shift p x < 2^p) = true := by
    rcases hp with rfl|rfl <;> decide +kernel
  have high (t : Nat) (ht : t < 2^p) (i : Nat) (hi : p ≤ i) :
      (shift p t).testBit i = false := by
    have t' : shift p t < 2^p := of_decide_eq_true
      (List.all_eq_true.mp small t (List.mem_range.mpr ht))
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le t' (Nat.pow_le_pow_right (by decide) hi))
  intro i
  by_cases hi : i < p
  · rw [rotate_incidence hp ha hi,rotate_incidence hp hb hi,rotate_incidence hp hc hi]
    exact h _
  · exact .inl ((high _ hb i (by omega)).trans (high _ ha i (by omega)).symm)

theorem bank_mix : Bits a b c ↔ Bits (a%64) (b%64) (c%64) ∧ Bits (a/64) (b/64) (c/64) := by
  change Bits a b c ↔ Bits (a%2^6) (b%2^6) (c%2^6) ∧ Bits (a/2^6) (b/2^6) (c/2^6)
  simp only [Bits,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  constructor
  · intro h
    refine ⟨?_,fun i => h _⟩
    intro i
    by_cases hi : i < 6
    · simpa [hi] using h i
    · simp [hi,Pick]
  · rintro ⟨l,r⟩ i
    by_cases hi : i < 6
    · simpa [hi] using l i
    · simpa [Nat.sub_add_cancel (by omega : 6 ≤ i)] using r (i-6)

def CapLock (p : Nat) (x z y : Tile) :=
  z.h < 2^p ∧ Lock x.d x.h (shift p x.h) z.d z.h (shift p z.h) y.d y.h (shift p y.h)

theorem cap_lock (hp : Width p) (hx : CapDegree p x) (hy : CapDegree p y) :
    CapLock p x z y ↔ CapDegree p z ∧ TileMix x z y := by
  rw [CapLock,lock_iff hx.2 hy.2]
  constructor
  · rintro ⟨l,h,d,t,_⟩
    exact ⟨⟨l,h⟩,d,t⟩
  · rintro ⟨⟨l,h⟩,d,t⟩
    exact ⟨l,h,d,t,shift_mix hp hx.1 l hy.1 t⟩

def RingLock (p a b c : Nat) (x z y : Tile) :=
  z.h%64 < 2^p ∧ z.h/64 < 2^p ∧
  Lock a (x.h%64) (x.h/64) b (z.h%64) (z.h/64) c (y.h%64) (y.h/64) ∧
  Lock x.d (x.h/64) (shift p (x.h%64)) z.d (z.h/64) (shift p (z.h%64))
    y.d (y.h/64) (shift p (y.h%64))

theorem ring_lock (hp : Width p) (hx : RingDegree p a x) (hy : RingDegree p c y) :
    RingLock p a b c x z y ↔ RingDegree p b z ∧ Bits a b c ∧ TileMix x z y := by
  rw [RingLock,lock_iff hx.2.2.1 hy.2.2.1,lock_iff hx.2.2.2 hy.2.2.2,TileMix,
    bank_mix (a := x.h) (b := z.h) (c := y.h)]
  constructor
  · rintro ⟨l,r,⟨s,g,i,j⟩,t,h,_,_⟩
    exact ⟨⟨l,r,s,t⟩,g,h,i,j⟩
  · rintro ⟨⟨l,r,s,t⟩,g,h,i,j⟩
    exact ⟨l,r,⟨s,g,i,j⟩,t,h,j,shift_mix hp hx.1 l hy.1 i⟩

theorem mix_node (h : Mix u w v) : Bits (node u) (node w) (node v) := by
  cases h with
  | empty => exact fun _ => .inl rfl
  | cons t _ => exact t.1

inductive Locked (p : Nat) : Nat → Word → Word → Word → Prop where
  | top {x z y : Tile} : CapLock p x z y → Locked p 0 [x] [z] [y]
  | add {n : Nat} {u w v : Word} {x z y : Tile} : Locked p n u w v → RingLock p (node u) (node w) (node v) x z y →
      Locked p (n+1) (x::u) (z::w) (y::v)

theorem locked_iff (hp : Width p) (hu : DegreePrefix p n u) (hv : DegreePrefix p n v) :
    Locked p n u w v ↔ DegreePrefix p n w ∧ Mix u w v := by
  constructor
  · intro l
    induction l with
    | top h =>
      cases hu with
      | top a =>
        cases hv with
        | top b =>
          have r := (cap_lock hp a b).mp h
          exact ⟨.top r.1,.cons r.2 .empty⟩
    | add _ h ih =>
      cases hu with
      | add a f =>
        cases hv with
        | add b g =>
          have r := (ring_lock hp f g).mp h
          have t := ih a b
          exact ⟨.add t.1 r.1,.cons r.2.2 t.2⟩
  · rintro ⟨hw,h⟩
    induction hu generalizing v w with
    | top a =>
      cases hv with
      | top b =>
        cases hw with
        | top c =>
          cases h with
          | cons g _ => exact .top ((cap_lock hp a b).mpr ⟨c,g⟩)
    | add _ a ih =>
      cases hv with
      | add d b =>
        cases hw with
        | add f c =>
          cases h with
          | cons g m =>
            exact .add (ih d f m) ((ring_lock hp a b).mpr ⟨c,mix_node m,g⟩)

/-- No nontrivial two-colouring of changed edges can be constant on
    incident changed edges at every vertex. This is connectivity by cuts. -/
def ClosedCut (p n : Nat) : Word → Word → Word → Prop
  | x::u,z::w,y::v => z.d = 0 ∧ Locked p n u w v ∧
      CapLock p ⟨node u,x.h⟩ ⟨node w,z.h⟩ ⟨node v,y.h⟩
  | _,_,_ => False

theorem closed_iff (hp : Width p) (hu : Perfect p n u) (hv : Perfect p n v) :
    ClosedCut p n u w v ↔ Perfect p n w ∧ Mix u w v := by
  obtain ⟨x,u,rfl,dx,a,f⟩ := hu
  obtain ⟨y,v,rfl,dy,b,g⟩ := hv
  cases w with
  | nil =>
    constructor
    · intro h; exact False.elim h
    · rintro ⟨_,m⟩; cases m
  | cons z w =>
    rw [ClosedCut,locked_iff hp a b,cap_lock hp f g]
    constructor
    · rintro ⟨dz,⟨c,m⟩,r,_,j⟩
      exact ⟨⟨z,w,rfl,dz,c,r⟩,.cons ⟨by rw [dz,dx,dy]; exact fun _ => .inl rfl,j⟩ m⟩
    · rintro ⟨⟨t,s,e,dz,c,r⟩,m⟩
      cases e
      cases m with
      | cons k h => exact ⟨dz,⟨c,h⟩,r,mix_node h,k.2⟩

def Cycle (p n : Nat) (u v : Word) :=
  u ≠ v ∧ ∀ w, ClosedCut p n u w v → w = u ∨ w = v

theorem cycle_connected (hp : Width p) (hu : Perfect p n u) (hv : Perfect p n v) :
    Cycle p n u v ↔ OneCycle p n u v := by
  simp only [Cycle,OneCycle,closed_iff hp hu hv, and_imp]

theorem single_iff (hp : Width p) (hu : PM p n u) (hv : PM p n v) :
    Cycle p n u v ↔ Single (PM p n) u v :=
  (cycle_connected hp ((perfect_iff hp).mpr hu) ((perfect_iff hp).mpr hv)).trans
    (cycle_iff hp hu hv)

end Fullerene
