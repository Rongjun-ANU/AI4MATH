-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Model

namespace Fullerene
variable {p n a b c l r : Nat} {x : Tile} {u : Word}

abbrev One (d l r : Bool) : Prop :=
  (!d).toNat + l.toNat + r.toNat = 1

/-- A vertex carries one of its three incident edges. Its vertical edge
    is present exactly when d is false. Outside the mask the test is trivial. -/
def Degree (d l r : Nat) := ∀ i, One (d.testBit i) (l.testBit i) (r.testBit i)

theorem degree_bits : Degree a b c ↔ a = b ||| c ∧ b &&& c = 0 := by
  have bit (x y z : Bool) : One x y z ↔ x = (y || z) ∧ (y && z) = false := by
    cases x <;> cases y <;> cases z <;> decide
  simp only [Degree,bit,Nat.eq_iff_testBit_eq (n := a) (m := b ||| c),
    Nat.eq_iff_testBit_eq (n := b &&& c) (m := 0),Nat.testBit_or,Nat.testBit_and,
    Nat.zero_testBit,forall_and]

theorem split_bits : Degree a l r ↔ l &&& a = l ∧ r = a ^^^ l := by
  have bit (d b c : Bool) : One d b c ↔ (b && d) = b ∧ c = (d ^^ b) := by
    cases d <;> cases b <;> cases c <;> decide
  simp only [Degree,bit,Nat.eq_iff_testBit_eq (n := l &&& a) (m := l),
    Nat.eq_iff_testBit_eq (n := r) (m := a ^^^ l),Nat.testBit_and,Nat.testBit_xor,forall_and]

/-- Rotation in the mask is precisely incidence with column i+1. -/
theorem rotate_incidence (hp : Width p) (ha : a < 2^p) (hi : b < p) :
    (shift p a).testBit b = a.testBit ((b+1)%p) := by
  have h : (masks p).all (fun x => (List.range p).all fun i =>
      (shift p x).testBit i == x.testBit ((i+1)%p)) = true := by
    rcases hp with rfl|rfl <;> decide +kernel
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr ha))
    b (List.mem_range.mpr hi))

def CapDegree (p : Nat) (x : Tile) :=
  x.h < 2^p ∧ Degree x.d x.h (shift p x.h)

def RingDegree (p a : Nat) (x : Tile) :=
  x.h%64 < 2^p ∧ x.h/64 < 2^p ∧
  Degree a (x.h%64) (x.h/64) ∧
  Degree x.d (x.h/64) (shift p (x.h%64))

theorem cap_iff : x ∈ caps p ↔ CapDegree p x := by
  rw [CapDegree,degree_bits]
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp h
    dsimp at he
    split at he
    · rename_i ok
      cases he
      exact ⟨List.mem_range.mp hi,rfl,eq_of_beq ok⟩
    · contradiction
  · rintro ⟨ha,hb,hc⟩
    apply List.mem_filterMap.mpr
    refine ⟨x.h,List.mem_range.mpr ha,?_⟩
    simp [hc,← hb]

theorem banks (hp : Width p) (ha : a < 2^p) :
    (a+64*b)%64 = a ∧ (a+64*b)/64 = b := by
  rcases hp with rfl|rfl
  · change a < 32 at ha; omega
  · change a < 64 at ha; omega

theorem ring_iff (hp : Width p) (ha : a < 2^p) :
    x ∈ next p a ↔ RingDegree p a x := by
  rw [RingDegree,split_bits,degree_bits]
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp h
    have il := List.mem_range.mp hi
    dsimp at he
    split at he
    · rename_i ok
      obtain ⟨m,n⟩ := (Bool.and_eq_true _ _).mp ok
      cases he
      dsimp
      rw [(banks (b:=a ^^^ i) hp il).1,(banks (b:=a ^^^ i) hp il).2]
      exact ⟨il,Nat.xor_lt_two_pow ha il,⟨eq_of_beq m,rfl⟩,rfl,eq_of_beq n⟩
    · contradiction
  · rintro ⟨hl,_,⟨hsub,hr⟩,hd,hout⟩
    apply List.mem_filterMap.mpr
    refine ⟨x.h%64,List.mem_range.mpr hl,?_⟩
    dsimp
    rw [← hr]
    have hh : x.h%64 + 64*(x.h/64) = x.h := by omega
    simp [hsub,hout,← hd,hh]

/-- The incidence-only model imposes the degree equation for every cap
    vertex and for each of the two colour classes in each ring. -/
inductive DegreePrefix (p : Nat) : Nat → Word → Prop where
  | top {e} : CapDegree p e → DegreePrefix p 0 [e]
  | add {n w e} : DegreePrefix p n w → RingDegree p (node w) e →
      DegreePrefix p (n+1) (e::w)

def Perfect (p n : Nat) (u : Word) :=
  ∃ t w, u = t::w ∧ t.d = 0 ∧ DegreePrefix p n w ∧ CapDegree p ⟨node w,t.h⟩

theorem degree_prefix (hp : Width p) : DegreePrefix p n u ↔ Pref p n u := by
  constructor
  · intro h
    induction h with
    | top he => exact .top (cap_iff.mpr he)
    | add _ he ih => exact .add ih ((ring_iff hp (ih.bound hp)).mpr he)
  · intro h
    induction h with
    | top he => exact .top (cap_iff.mp he)
    | add hw he ih => exact .add ih ((ring_iff hp (hw.bound hp)).mp he)

theorem perfect_iff (hp : Width p) : Perfect p n u ↔ PM p n u := by
  constructor
  · rintro ⟨⟨d,h⟩,w,rfl,hd,hw,he⟩
    change d = 0 at hd
    subst d
    exact ⟨⟨node w,h⟩,w,rfl,(degree_prefix hp).mp hw,cap_iff.mpr he,rfl⟩
  · rintro ⟨⟨d,h⟩,w,rfl,hw,he,hd⟩
    change d = node w at hd
    subst d
    exact ⟨_,_,rfl,rfl,(degree_prefix hp).mpr hw,cap_iff.mp he⟩

end Fullerene
