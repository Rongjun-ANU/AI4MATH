/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.SelectedDescent

/-! Realizing a polynomial combination by adding three dots at a time.
The operation acts on genuine generators. Its coloring correspondence
retains multiplicities, and the marked color can vary with the coloring. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Roots

variable {K : Type} [Field K] {r : Roots K} {A : Boundary} {n j : Nat}

namespace TripleDots

/-- One coloring, with a marked facet and the list after placing three
dots there. We can reorder the dot groups freely. -/
structure Card where
  plain : Term
  color : Fin 3
  dots : List (Nat × Nat)
  inserted : dots.Perm ((color.val,3) :: plain.dots)

def Card.extra (a : Card) : Term := {a.plain with dots := a.dots}

def Card.close (a : Card) (b : Term) : Card :=
  ⟨a.plain.attach b,a.color,a.dots ++ b.dots,a.inserted.append_right b.dots⟩

theorem cube (r : Roots K) (c : Nat) : (r.w^c)^3 = 1 := by
  have h : r.w^(3:Nat) = 1 := by
    rw [pow_succ,pow_two]
    exact r.exponent (Or.inr (Or.inl rfl))
  rw [← pow_mul,Nat.mul_comm,pow_mul,h,one_pow]

theorem Card.unit (a : Card) (r : Roots K) :
    r.dotsValue a.dots = r.dotsValue a.plain.dots := by
  have h := (a.inserted.map (fun p => (r.w^p.1)^p.2)).prod_eq
  simpa only [dotsValue,List.map_cons,List.prod_cons,cube,one_mul] using h

theorem Card.scaled (a : Card) (r : Roots K) (x : K) :
    r.dotAt x a.dots = x^3 * r.dotAt x a.plain.dots := by
  have h := (a.inserted.map (fun p => (x * r.w^p.1)^p.2)).prod_eq
  rw [List.map_cons,List.prod_cons,mul_pow,cube,mul_one] at h
  exact h

theorem Card.fraction (a : Card) (r : Roots K) (x : K) (q : Nat) :
    r.fraction x q a.extra = x^3 * r.fraction x q a.plain := by
  simp only [Roots.fraction,extra,a.scaled r x,mul_div_assoc]

theorem Card.value (a : Card) (r : Roots K) :
    r.closedTerm a.extra = r.closedTerm a.plain := by
  simp only [closedTerm,extra,a.unit r]

theorem Card.power (a : Card) :
    a.extra.powerAt 0 = a.plain.powerAt 0 + 3 := by
  have h := (a.inserted.map Prod.snd).sum_eq
  simp only [List.map_cons,List.sum_cons] at h
  simp only [Term.powerAt,Term.mass,extra,h,Int.natCast_add]
  omega

theorem Card.shift (a : Card) (r : Roots K) (k : Int) :
    (if a.extra.powerAt 0 = k then r.closedTerm a.extra else 0) =
      (if a.plain.powerAt 0 = k-3 then r.closedTerm a.plain else 0) := by
  rw [a.power,a.value]
  exact if_congr (by omega) rfl rfl

/-- A generator with three additional dots has the same colorings, Euler
counts and old dots. No identities of closed evaluations are required. -/
structure Marking (X : Form r A n) where
  add : A.Foam → A.Foam
  cards : ∀ a i, i < n → ∃ l : List Card,
    (X.cards a i).Perm (l.map Card.plain) ∧ (X.cards (add a) i).Perm (l.map Card.extra)

variable {X : Form r A n}

theorem Marking.shift (M : Marking X) (a b : A.Foam) (k : Int) :
    r.coefficient (Roots.cut n (X.cards (M.add a)) (X.cards b)) 0 k =
    r.coefficient (Roots.cut n (X.cards a) (X.cards b)) 0 (k-3) := by
  unfold coefficient Roots.cut
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  apply List.Perm.sum_eq
  apply List.Perm.flatMap_left
  intro i hi
  obtain ⟨l,u,v⟩ := M.cards a i (List.mem_range.mp hi)
  refine (v.flatMap_right _).trans (List.Perm.trans ?_ (u.flatMap_right _).symm)
  simp only [List.flatMap_map]
  apply List.Perm.flatMap_left
  intro p _
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro q _
  exact (p.close q).shift r k

/-- The sole negative Laurent coefficient used by a single dot step. -/
def Regular (X : Form r A n) : Prop :=
  ∀ a b, r.coefficient (Roots.cut n (X.cards a) (X.cards b)) 0 (-3) = 0

/-- At weight -6 the homogeneous polynomial has no monomials. The sum
over the colorings vanishes even if individual terms are nonzero. -/
theorem regular_fromClosed (D : r.CutData A n) (h : GradedCuts D) :
    Regular (fromClosed D h) := by
  intro a b
  change r.coefficient (Roots.cut n (D.colors a) (D.colors b)) 0 (-3) = 0
  have u := D.split a b
  have g : ∀ v ∈ D.closed.terms a b, v.weight = D.degree a + D.degree b + 6 * ((0:Nat):Int) :=
    fun v hv => by simpa using h a b v (u.mem_iff.mp hv)
  rw [← perm r u,r.at_weight (D.closed.even a b) g,D.closed.evaluate]
  split
  next hd =>
    have z : D.closed.poly a b = 0 := by
      ext k
      change D.closed.poly a b k = 0
      by_contra ne
      have e := D.degree_add a b k ne
      omega
    simp [z,unitValue]
  next => rfl

namespace Marking

theorem zero (M : Marking X) (h : Regular X) (a b : A.Foam) :
    X.Q 0 (A.gen (M.add a)) (A.gen b) = 0 := by
  apply binary_injective (K:=K)
  rw [X.closed,M.shift]
  simpa [binary] using h a b

theorem succ (M : Marking X) (a b : A.Foam) (k : Nat) :
    X.Q (k+1) (A.gen (M.add a)) (A.gen b) = X.Q k (A.gen a) (A.gen b) := by
  apply binary_injective (K:=K)
  rw [X.closed,X.closed,M.shift]
  rw [show 3 * ((k+1 : Nat) : Int) - 3 = 3 * (k : Int) by omega]

def power (M : Marking X) (a : A.Foam) : Nat → A.Foam
  | 0 => a
  | q+1 => M.add (M.power a q)

theorem monomial (M : Marking X) (h : Regular X) (a b : A.Foam) (q k : Nat) :
    X.Q k (A.gen (M.power a q)) (A.gen b) =
      if q ≤ k then X.Q (k-q) (A.gen a) (A.gen b) else 0 := by
  induction q generalizing k with
  | zero => simp [power]
  | succ q ih =>
    cases k with
    | zero => simp [power,M.zero h]
    | succ k =>
      rw [power,M.succ,ih]
      exact if_congr (by omega) (by rw [show k+1-(q+1) = k-q by omega]) rfl

end Marking

/-! Write a finite sum of E^q a as a finitely supported function on
pairs (q,a). Its class in the one-variable universal construction is
the family of its coefficient vectors against every generator. Equality
of these families imposes the full polynomial radical relation. -/

abbrev Poly (A : Boundary) := (Nat × A.Foam) →₀ F

def includeFree (A : Boundary) : A.Free →ₗ[F] Poly A :=
  Finsupp.linearCombination F (fun a => Finsupp.single (0,a) 1)

def timesE (A : Boundary) : Poly A →ₗ[F] Poly A :=
  Finsupp.linearCombination F (fun p => Finsupp.single (p.1+1,p.2) 1)

def coordinate (X : Form r A n) (b : A.Foam) (k : Nat) : Poly A →ₗ[F] F :=
  Finsupp.linearCombination F (fun p : Nat × A.Foam =>
    if p.1 ≤ k then X.Q (k-p.1) (A.gen p.2) (A.gen b) else 0)

def polyClass (X : Form r A n) (p : Poly A) (b : A.Foam) (k : Nat) : F :=
  coordinate X b k p

/-- Membership of the numerator in E times the polynomial state lattice.
The witness is a polynomial combination with unrestricted exponents. -/
def InELattice (X : Form r A n) (raw : A.Free) : Prop :=
  ∃ p : Poly A, polyClass X (includeFree A raw) = polyClass X (timesE A p)

theorem include_coord (X : Form r A n) (v : A.Free) (b : A.Foam) (k : Nat) :
    coordinate X b k (includeFree A v) = X.Q k v (A.gen b) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,LinearMap.add_apply]
  | single a c =>
    have e : Finsupp.single a c = c • A.gen a := by simp [Boundary.gen]
    rw [e,map_smul,map_smul,map_smul,LinearMap.smul_apply]
    simp [includeFree,coordinate,Boundary.gen,Finsupp.linearCombination_single]

theorem timesE_coord (X : Form r A n) (p : Poly A) (b : A.Foam) (k : Nat) :
    coordinate X b k (timesE A p) =
      if 1 ≤ k then coordinate X b (k-1) p else 0 := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add]
    split <;> simp
  | single a c =>
    cases k with
    | zero => simp [timesE,coordinate,Finsupp.linearCombination_single]
    | succ k =>
      simp [timesE,coordinate,Finsupp.linearCombination_single,Nat.succ_sub_succ_eq_sub]

namespace Marking

/-- Replace each monomial E^q a by a copy of a with q triples of dots. -/
def realize (M : Marking X) : Poly A →ₗ[F] A.Free :=
  Finsupp.linearCombination F (fun p : Nat × A.Foam => A.gen (M.power p.2 p.1))

theorem realize_coord (M : Marking X) (h : Regular X) (p : Poly A)
    (b : A.Foam) (k : Nat) :
    X.Q k (M.realize p) (A.gen b) = coordinate X b k p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,LinearMap.add_apply,hx,hy,map_add]
  | single a c =>
    rw [realize,Finsupp.linearCombination_single,map_smul,LinearMap.smul_apply,
      coordinate,Finsupp.linearCombination_single]
    exact congrArg (fun z : F => c • z) (M.monomial h a.2 b a.1 k)

theorem representative (M : Marking X) (h : Regular X) (p : Poly A) :
    polyClass X (includeFree A (M.realize p)) = polyClass X p := by
  funext b k
  exact (include_coord X _ b k).trans (M.realize_coord h p b k)

/-- An integral polynomial division yields a representative in the
binary free space and the shift relation against all binary tests. -/
theorem multiple (M : Marking X) (h : Regular X) {raw : A.Free}
    (mem : InELattice X raw) : ∃ v : A.Free, X.Multiple 1 raw v := by
  obtain ⟨p,e⟩ := mem
  have gen (b : A.Foam) (k : Nat) : X.Q k raw (A.gen b) =
      if 1 ≤ k then X.Q (k-1) (M.realize p) (A.gen b) else 0 := by
    have a := congrFun (congrFun e b) k
    unfold polyClass at a
    rw [include_coord,timesE_coord,← M.realize_coord h] at a
    exact a
  refine ⟨M.realize p,?_⟩
  intro y k
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add,map_add,hu,hv]
    split <;> simp
  | single b c =>
    have eq : Finsupp.single b c = c • A.gen b := by simp [Boundary.gen]
    rw [eq,map_smul,map_smul,gen]
    split <;> simp

end Marking
end TripleDots

namespace Placed
open TripleDots

variable {t : Frame}

theorem lifts_via_dots {X : Form r A (size t j)} {U : Rows t j n}
    (R : Placed X U) (M : Marking X) (h : Regular X)
    (mem : ∀ i : Fin n, (t.original j i.val).divide = true →
      InELattice X (Form.sum A (R.pieces i))) : R.Lifts :=
  fun i hi => M.multiple h (mem i hi)

/-- The selected enlarged L₀ frame only needs polynomial membership
for the numerator of column 127. -/
theorem lift127 {X : Form r A (size t 0)} {U : Rows t 0 180}
    (R : Placed X U) (ok : t.prepared 0 180 true = true)
    (M : Marking X) (h : Regular X)
    (mem : InELattice X (Form.sum A (R.pieces ⟨127,by decide⟩))) : R.Lifts := by
  apply R.lifts_via_dots M h
  intro i hi
  have g := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_finRange i)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at g
  have shape := g.1.1.2
  simp only [hi,ite_true,Bool.and_eq_true,beq_iff_eq] at shape
  have e : i = ⟨127,by decide⟩ := Fin.ext shape.1.2
  subst i
  exact mem

/-- Use the existing frame certificate and derive the Laurent vanishing
from the same homogeneous closed input as the ordinary form. -/
theorem w4_lifts {raw small : Frame} (trace : wFrames = some (raw,small,t))
    {D : r.CutData A (size t 0)} {hc : GradedCuts D} {U : Rows t 0 180}
    (R : Placed (fromClosed D hc) U) (M : Marking (fromClosed D hc))
    (mem : InELattice (fromClosed D hc) (Form.sum A (R.pieces ⟨127,by decide⟩))) :
    R.Lifts := by
  obtain ⟨z,e,_⟩ := w4_certificate
  have h := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,e] at h
  simp only [wPass,Bool.and_eq_true] at h
  have src := h.1.2
  simp only [Frame.source,Bool.and_eq_true] at src
  exact R.lift127 src.1.1.1.2 M (regular_fromClosed D hc) mem

end Placed
end
end JFlat.Disk.Spherical.Fixed.Ordinary

/-! Reduction of an S-spanning family in the universal construction.
Polynomial coordinates are taken before specialization. Only their
constant coefficients survive when passing to the ordinary quotient. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open TripleDots

variable {K : Type} [Field K] {r : Roots K} {A : Boundary} {m n : Nat}
  {X : Form r A m}

namespace RawCovers

/-- Coefficients of the finitely many monomials E^q eᵢ. -/
abbrev Coeffs (n : Nat) := (Nat × Fin n) →₀ F

def column (s : Fin n → A.Free) (i : Fin n) : Nat → Poly A
  | 0 => includeFree A (s i)
  | q+1 => timesE A (column s i q)

def expand (s : Fin n → A.Free) : Coeffs n →ₗ[F] Poly A :=
  Finsupp.linearCombination F (fun p : Nat × Fin n => column s p.2 p.1)

/-- Equality A = M inside the family of polynomial evaluations on all
generator tests. The columns need not be independent or unimodular. -/
def Spans (X : Form r A m) (s : Fin n → A.Free) : Prop :=
  Set.range (polyClass X) = Set.range (fun p : Coeffs n => polyClass X (expand s p))

/-- If the i-th numerator is E^(d i) times its chosen representative,
its constant coordinate also vanishes whenever d i is positive. -/
def reduce (d : Fin n → Nat) : Coeffs n →ₗ[F] Vec n :=
  Finsupp.linearCombination F (fun p : Nat × Fin n =>
    if p.1 = 0 ∧ d p.2 = 0 then (Pi.basisFun F (Fin n)) p.2 else 0)

theorem constant {s t : Fin n → A.Free} {d : Fin n → Nat}
    (h : ∀ i, X.Multiple (d i) (s i) (t i)) (p : Coeffs n) (b : A.Foam) :
    coordinate X b 0 (expand s p) = A.testing (A.gen b) (A.sample t (reduce d p)) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add,map_add,hu,hv,map_add,map_add,map_add]
  | single a c =>
    obtain ⟨q,i⟩ := a
    rw [expand,Finsupp.linearCombination_single,map_smul,reduce,
      Finsupp.linearCombination_single,map_smul,map_smul]
    cases q with
    | zero =>
      change c • coordinate X b 0 (column s i 0) = _
      rw [column,include_coord,h i (A.gen b) 0]
      by_cases hi : d i = 0
      · simp [hi,X.zero,A.sample_apply,-Pi.basisFun_apply]
      · simp [hi]
    | succ q =>
      change c • coordinate X b 0 (column s i (q+1)) = _
      rw [column,timesE_coord]
      simp

theorem testing_generator (A : Boundary) (b : A.Foam) (v : A.State) :
    A.testing (A.gen b) v = A.inspect v b := by
  simp only [Boundary.testing,Boundary.gen,Finsupp.linearCombination_single,one_smul,
    LinearMap.comp_apply]
  rfl

/-- Agreement of constants against every tester gives equality in the
ordinary quotient, including for a singular specialized Gram matrix. -/
theorem covers_of_lifts {s t : Fin n → A.Free} {d : Fin n → Nat}
    (sp : Spans X s) (h : ∀ i, X.Multiple (d i) (s i) (t i)) : A.Covers t := by
  intro a
  have mem : polyClass X (includeFree A (A.gen a)) ∈ Set.range (polyClass X) :=
    ⟨_,rfl⟩
  rw [sp] at mem
  obtain ⟨p,e⟩ := mem
  refine ⟨reduce d p,A.inspect_injective ?_⟩
  funext b
  have eq := congrFun (congrFun e b) 0
  change coordinate X b 0 (expand s p) = coordinate X b 0 (includeFree A (A.gen a)) at eq
  rw [constant h,include_coord,X.zero,testing_generator,testing_generator] at eq
  exact eq.symm

theorem covers {s : Fin n → A.Free} (sp : Spans X s) : A.Covers s :=
  covers_of_lifts (d := fun _ => 0) sp (fun i => X.no_division (s i))

end RawCovers

namespace Corner
open RawCovers
variable {t : Frame} {j : Nat}

/-- The original binary sums before choosing any representatives. -/
def numerators (R : Corner r t j n) (i : Fin n) : R.boundary.Free :=
  Form.sum R.boundary (R.placement.pieces i)

theorem covers_of_span (R : Corner r t j n) (sp : Spans R.form R.numerators) :
    R.boundary.Covers R.representatives :=
  covers_of_lifts (d := fun i => Rows.delay i.val t j) sp
    (fun i => (R.placement.available R.lift i).choose_spec)

end Corner

/-- In the raw W₄ branch the ordinary span hypothesis follows from
polynomial spanning before reduction. The quotient can lose rank. -/
theorem w4_of_raw_span {raw t u : Frame} (e : wFrames = some (raw,t,u))
    (P : Assembly r t wSmall) (R : Corner r raw 0 180)
    (same : R.boundary = P.x.boundary) (sp : RawCovers.Spans R.form R.numerators)
    (y : Reduced P.y.boundary 168) (z : Reduced P.z.boundary 72) (w : Reduced P.w.boundary 84) :
    (P.diagram (Interface.w4 e).2.1).Ordinary wSmall wRanks wHom :=
  (w4 (r:=r) e).1 P R same (R.covers_of_span sp) y z w

end
end JFlat.Disk.Spherical.Fixed.Ordinary
