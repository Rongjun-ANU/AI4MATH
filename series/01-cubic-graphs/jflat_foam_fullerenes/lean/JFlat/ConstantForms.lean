/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.FaceDegree
import JFlat.TileTransfer
import JFlat.Marked

/-! Before specializing the closed evaluation, each dot contributes
one power of the common root scale. Each two-color surface contributes
minus half its Euler count. Track the unhalved weight on open pieces. -/
namespace JFlat.Disk
namespace Roots.Term

def mass (a : Term) := (a.dots.map Prod.snd).sum
def weight (a : Term) : Int := 2 * (a.mass : Int) - (a.c0+a.c1+a.c2)

theorem add_weight (a b : Term) : (a.attach b).weight = a.weight + b.weight := by
  simp only [weight,mass,attach,List.map_append,List.sum_append,Int.natCast_add]
  omega

theorem zipped {l d : List Nat} (h : l.length = d.length) :
    (l.zip d).map Prod.snd = d := by
  induction l generalizing d with
  | nil =>
    cases d with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x l ih =>
    cases d with
    | nil => simp at h
    | cons y d =>
      rw [List.zip_cons_cons,List.map_cons,ih (by simpa using h)]

theorem word {w : Web} {b : Bool} {u : Word} {c : Paint} {a : Term}
    (m : u.valid w b = true) (t : Exhaust.Tait w (hue c))
    (h : a ∈ record u.dots (sewn u.path c)) : a.weight = u.deg := by
  obtain ⟨v,d⟩ := FaceDegree.word m t
  unfold sewn at h
  split at h
  · simp only [record,List.mem_singleton] at h
    subst a
    change 2 * ((((((u.path.flatMap dotLabels).map (hue c)).toArray.toList.zip u.dots).map
      Prod.snd).sum) : Int) - (euler u.path c 0 + euler u.path c 1 + euler u.path c 2) = _
    rw [List.toList_toArray,zipped d]
    exact v
  · simp [record] at h

end Roots.Term

namespace Spherical.Fixed
noncomputable section
open Roots

def offset (e : Expression) : Nat := if e.divide then 1 else 0

variable {t : Frame} {j n m : Nat} {a : Term}

namespace Rows
variable (U : Rows t j n) (V : Rows t ((j+1)%4) m)

include U in
theorem word_weight (i : Fin n) {k : Nat} (hk : k < t.input.colors[j]!.size)
    (h : a ∈ lists t j i.val k) :
    a.weight = (t.v j i.val).degree + 6 * (offset (t.original j i.val) : Int) := by
  rw [lists,book,U.colors] at h
  rw [U.colors] at hk
  have hc : (enumerate t.input.web[j]!)[k]! ∈ (enumerate t.input.web[j]!).toList := by
    rw [getElem!_pos (enumerate t.input.web[j]!) k hk]
    exact Array.getElem_mem_toList hk
  obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp h
  have P := U.supported i
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp P.valid).2 u hu
  have hp := P.paths u hu
  rw [(Cells.cell_formula P.marked hp hc).2,← ((all_supports P.marked hp).2.2 _ hc).1] at ha
  have e := Term.word (Bool.and_eq_true_iff.mp good).2
    ((Exhaust.all_eight P.marked).sound _ hc) ha
  rw [e,(valid_terms P.valid hu).2.2,U.observe i]
  change (t.original j i.val).terms.head!.deg = (t.original j i.val).deg + _
  simp only [offset,Expression.deg]
  split <;> simp

theorem gram_weight (i k : Fin n) (h : a ∈ U.records i k) :
    a.weight = (t.v j k.val).degree + (t.v j i.val).degree +
      6 * ((offset (t.original j k.val) + offset (t.original j i.val) : Nat) : Int) := by
  obtain ⟨c,hc,g⟩ := List.mem_flatMap.mp ((U.permutation i k).mem_iff.mp h)
  obtain ⟨x,hx,r⟩ := List.mem_flatMap.mp g
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp r
  rw [Term.add_weight,U.word_weight k (List.mem_range.mp hc) hx,
    U.word_weight i (List.mem_range.mp hc) hy]
  omega

theorem image_weight (hj : j < 4) (ok : Interface.check t j = true)
    (i : Fin m) (k : Fin n) (h : a ∈ U.image V i k) :
    a.weight = (t.v j k.val).degree + JFlat.shift[j]! + (t.v ((j+1)%4) i.val).degree +
      6 * ((offset (t.original j k.val) + offset (t.original ((j+1)%4) i.val) : Nat) : Int) := by
  rw [U.image_eq V hj ok] at h
  obtain ⟨c,hc,g⟩ := List.mem_flatMap.mp h
  obtain ⟨x,hx,r⟩ := List.mem_flatMap.mp g
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp r
  obtain ⟨e,he,ex⟩ := List.mem_flatMap.mp hx
  split at ex
  case isFalse => contradiction
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ex
  have d := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 e he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at d
  obtain ⟨p,_,o,cost⟩ := Middle.one hj ok he
  have wt : (elbow e).weight = JFlat.shift[j]! := by
    rw [← o]
    change 2 * (0 : Int) - (Middle.change j p 0 + Middle.change j p 1 + Middle.change j p 2) = _
    rw [cost]
    omega
  rw [Term.add_weight,Term.add_weight,wt,U.word_weight k d.1.1.1 hu,
    V.word_weight i (List.mem_range.mp hc) hy]
  omega

end Rows
end
end Spherical.Fixed
end JFlat.Disk

/-! The one-variable specialization of the closed evaluation. The roots
are x, xω, x(ω+1). We extract a coefficient of a finite Laurent sum before
setting E to zero, so no evaluation at a vanishing denominator is used. -/
namespace JFlat.Disk.Roots
noncomputable section
variable {K : Type} [Field K] (r : Roots K)

theorem scaled_parameters (x : K) :
    x + x*r.w + x*(r.w+1) = 0 ∧
    x * (x*r.w) + (x*r.w)*(x*(r.w+1)) + (x*(r.w+1))*x = 0 ∧
    x * (x*r.w) * (x*(r.w+1)) = x^3 := by
  obtain ⟨a,b,c⟩ := r.parameters
  constructor
  · simpa only [mul_add,mul_one,mul_zero] using congrArg (x * ·) a
  constructor
  · calc
      _ = (x*x) * (1 * r.w + r.w * (r.w + 1) + (r.w + 1) * 1) := by
        rw [mul_add (x*x),mul_add (x*x) (1*r.w),one_mul,mul_one]
        simp only [mul_assoc,mul_left_comm,mul_comm]
      _ = 0 := by rw [b,mul_zero]
  · calc
      _ = x^3 * (1 * r.w * (r.w+1)) := by rw [one_mul,pow_succ,pow_two]; ac_rfl
      _ = _ := by rw [c,mul_one]

def dotAt (x : K) (ds : List (Nat × Nat)) :=
  (ds.map fun p => (x * r.w^p.1)^p.2).prod

theorem scaled_dots (x : K) (ds : List (Nat × Nat)) :
    r.dotAt x ds = x^(ds.map Prod.snd).sum * r.dotsValue ds := by
  induction ds with
  | nil => simp [dotAt,dotsValue]
  | cons a l ih =>
    change (x * r.w^a.1)^a.2 * r.dotAt x l = x^(a.2 + (l.map Prod.snd).sum) *
      ((r.w^a.1)^a.2 * r.dotsValue l)
    rw [ih,mul_pow,pow_add]
    exact mul_mul_mul_comm _ _ _ _

def Term.powerAt (a : Term) (q : Nat) : Int :=
  (a.mass : Int) - a.c0 / 2 - a.c1 / 2 - a.c2 / 2 - 3 * (q : Int)

theorem Term.twice_power {a : Term} (e : a.even) (q : Nat) :
    2 * a.powerAt q = a.weight - 6 * (q : Int) := by
  unfold Term.even at e
  unfold Term.powerAt Term.weight
  omega

/-- The denominator E^q accounts for the divided representatives.
The pairs of roots use the exact signs of the closed formula. -/
def fraction (x : K) (q : Nat) (a : Term) :=
  r.dotAt x a.dots / ((x*r.w + x*(r.w+1))^(a.c0 / 2) *
    (x + x*(r.w+1))^(a.c1 / 2) * (x + x*r.w)^(a.c2 / 2)) / (x^3)^q

theorem monomial {x : K} (hx : x ≠ 0) (q : Nat) (a : Term) :
    r.fraction x q a = x^(a.powerAt q) * r.closedTerm a := by
  have b : x + x*(r.w+1) = x * (1+(r.w+1)) := by rw [mul_add x 1,mul_one]
  have c : x + x*r.w = x * (1+r.w) := by rw [mul_add,mul_one]
  rw [fraction,scaled_dots,← mul_add,b,c,mul_zpow,mul_zpow,mul_zpow,
    Term.powerAt,zpow_sub₀ hx,zpow_sub₀ hx,zpow_sub₀ hx,zpow_sub₀ hx,
    zpow_mul,zpow_natCast,zpow_natCast,zpow_ofNat,closedTerm,Term.mass]
  simp only [div_eq_mul_inv,mul_inv,mul_assoc,mul_comm,mul_left_comm]

/-- Coefficient of x^k in the sum, with repeated colorings counted. -/
def coefficient (xs : List Term) (q : Nat) (k : Int) : K :=
  (xs.map fun a => if a.powerAt q = k then r.closedTerm a else 0).sum

theorem at_weight {xs : List Term} {d : Int} {q : Nat}
    (ok : ∀ a ∈ xs, a.even) (h : ∀ a ∈ xs, a.weight = d + 6 * (q : Int)) (k : Int) :
    r.coefficient xs q k = if d = 2*k then (xs.map r.closedTerm).sum else 0 := by
  induction xs with
  | nil => simp [coefficient]
  | cons a l ih =>
    have v := Term.twice_power (ok a (by simp)) q
    have u := h a (by simp)
    have m := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))
      (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (if a.powerAt q = k then r.closedTerm a else 0) + r.coefficient l q k = _
    have e : a.powerAt q = k ↔ d = 2*k := by omega
    rw [m,if_congr e rfl rfl]
    split <;> simp

end
end JFlat.Disk.Roots

/-! Read the constant coefficient directly from the unfiltered closed
coloring terms. The exponent is computed from each coloring, with a
correction of three per division by E. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Roots

variable {K : Type} [Field K] (r : Roots K) {t : Frame} {j n m : Nat}
  {a : Bits} {s : Square} {d : Quad}

def binary (k : F) : K := if k = 0 then 0 else 1

theorem binary_injective : Function.Injective (binary (K:=K)) := by
  intro x y
  have small : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rcases small x with rfl|rfl <;> rcases small y with rfl|rfl <;> simp [binary]

/-- This statement does not take a polynomial, its value at one,
or its homogeneity as input. -/
def Reads (xs : List Term) (q : Nat) (b : F) : Prop :=
  (∀ a ∈ xs, a.even) ∧ r.coefficient xs q 0 = binary b

theorem reads_of_weight {xs : List Term} {q : Nat} {d : Int} {v i : Nat}
    (h : measured r xs d (v.testBit i))
    (u : ∀ a ∈ xs, a.weight = d + 6 * (q : Int)) :
    Reads r xs q (digit v i) := by
  refine ⟨h.1,?_⟩
  rw [r.at_weight h.1 u,mul_zero,h.2.1]
  cases b : v.testBit i <;> simp [digit,b,binary]

namespace Rows

def delay (i : Nat) (t : Frame) (j : Nat) := offset (t.original j i)

def closedGram (U : Rows t j n) (G : Mat n n) : Prop :=
  ∀ i k, Reads r (U.records i k) (delay k.val t j + delay i.val t j) (G i k)

def closedImage (U : Rows t j n) (V : Rows t ((j+1)%4) m) (P : Mat m n) : Prop :=
  ∀ i k, Reads r (U.image V i k) (delay k.val t j + delay i.val t ((j+1)%4)) (P i k)

theorem gram (U : Rows t j n) (h : PhysicalGram r t j n a) :
    U.closedGram r (decode n n a) := by
  obtain ⟨u,x⟩ := h
  exact fun i k => reads_of_weight r (x i k) fun _ v => U.gram_weight i k v

theorem transfer (U : Rows t j n) (V : Rows t ((j+1)%4) m)
    (hj : j < 4) (ok : Interface.check t j = true) (h : TileImage r t j m n a) :
    U.closedImage r V (decode m n a) := by
  obtain ⟨u,v,x⟩ := h
  exact fun i k => reads_of_weight r (x i k) fun _ z => U.image_weight V hj ok i k z

end Rows

structure Pairings (t : Frame) (d : Quad) (s : Square) : Prop where
  a : Rows t 0 d.a
  b : Rows t 1 d.b
  c : Rows t 2 d.c
  e : Rows t 3 d.d
  g0 : a.closedGram r (decode d.a d.a s.g[0]!)
  g1 : b.closedGram r (decode d.b d.b s.g[1]!)
  g2 : c.closedGram r (decode d.c d.c s.g[2]!)
  g3 : e.closedGram r (decode d.d d.d s.g[3]!)
  ih : a.closedImage r b (decode d.b d.a s.p[0]!)
  unzip : b.closedImage r c (decode d.c d.b s.p[1]!)
  saddle : c.closedImage r e (decode d.d d.c s.p[2]!)
  zip : e.closedImage r a (decode d.a d.d s.p[3]!)

theorem pairings (h : Interface.allFour t = true) (g : PhysicalGrams r t d s)
    (f : TileImages r t d s) : Pairings r t d s := by
  simp only [Interface.allFour,Bool.and_eq_true] at h
  obtain ⟨⟨⟨x,y⟩,z⟩,w⟩ := h
  obtain ⟨a,_⟩ := g.l0
  obtain ⟨b,_⟩ := g.l1
  obtain ⟨c,_⟩ := g.k0
  obtain ⟨e,_⟩ := g.k1
  exact ⟨a,b,c,e,a.gram r g.l0,b.gram r g.l1,c.gram r g.k0,e.gram r g.k1,
    a.transfer r b (by decide) x f.ih,b.transfer r c (by decide) y f.unzip,
    c.transfer r e (by decide) z f.saddle,e.transfer r a (by decide) w f.zip⟩

theorem constants_c30 :
    ∃ t s, cFrame = some t ∧ c30FromRotation = some s ∧ Pairings r t cDims s := by
  obtain ⟨t,s,e,f,g⟩ := grams_c30 r
  obtain ⟨u,q,k,l,h⟩ := images_c30 r
  cases Option.some.inj (e.symm.trans k)
  cases Option.some.inj (f.symm.trans l)
  exact ⟨t,s,e,f,pairings r (Interface.c30 e) g h⟩

theorem constants_w4 :
    ∃ raw t u z, wFrames = some (raw,t,u) ∧ w4FromRotation = some z ∧
      (∃ A : Rows raw 0 180, A.closedGram r (decode 180 180 z.base[0]!)) ∧
        Pairings r t wSmall z.small ∧ Pairings r u wDims z.one := by
  obtain ⟨raw,t,u,z,e,f,g,x,y⟩ := grams_w4 r
  obtain ⟨a,b,c,q,k,l,m,n⟩ := images_w4 r
  have same := Option.some.inj (e.symm.trans k)
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  cases Option.some.inj (f.symm.trans l)
  obtain ⟨A,h⟩ := g
  exact ⟨raw,t,u,z,e,f,⟨A,A.gram r ⟨A,h⟩⟩,pairings r (Interface.w4 e).2.1 x m,
    pairings r (Interface.w4 e).2.2 y n⟩

end
end JFlat.Disk.Spherical.Fixed
