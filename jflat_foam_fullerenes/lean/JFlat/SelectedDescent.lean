/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.SaddleReflection
import JFlat.ConstantForms
import JFlat.Span

/-! Transfer a coefficient calculation to the quotient by all tests.
The closed formula applies to generators. Include arbitrary other
incoming foams, and use the full polynomial pairing to define division. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Roots

variable {K : Type} [Field K] {r : Roots K} {A B : Boundary}
  {n m j : Nat} {t : Frame}

theorem perm {xs ys : List Term} (r : Roots K) (e : xs.Perm ys) (q : Nat) (k : Int) :
    r.coefficient xs q k = r.coefficient ys q k := (e.map _).sum_eq

theorem shift_coeff (r : Roots K) (xs : List Term) (q : Nat) :
    r.coefficient xs q 0 = r.coefficient xs 0 (3 * (q : Int)) := by
  unfold coefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have eq : a.powerAt q = 0 ↔ a.powerAt 0 = 3 * (q : Int) := by
    unfold Term.powerAt
    omega
  exact if_congr eq rfl rfl

theorem reorder {f g u v : Fibers}
    (left : ∀ i < n, (f i).Perm (u i)) (right : ∀ i < n, (g i).Perm (v i)) :
    (Roots.cut n f g).Perm (Roots.cut n u v) := by
  apply List.Perm.flatMap_left
  intro i hi
  have a := left i (List.mem_range.mp hi)
  have b := right i (List.mem_range.mp hi)
  exact (a.flatMap_right _).trans (List.Perm.flatMap_left _ fun x _ => b.map x.attach)

/-- Coefficient k of the one-variable form on the whole free span.
The last condition concerns a single pair of generators. -/
structure Form (r : Roots K) (A : Boundary) (n : Nat) where
  cards : A.Foam → Fibers
  Q : Nat → A.Free →ₗ[F] A.Free →ₗ[F] F
  zero : ∀ x y, Q 0 x y = A.testing y (A.classOf x)
  closed : ∀ x y k,
    binary (K:=K) (Q k (A.gen x) (A.gen y)) =
      r.coefficient (Roots.cut n (cards x) (cards y)) 0 (3 * (k : Int))

namespace Form
variable (X : Form r A n) (Y : Form r B m)

/-- A change of E-degree is required to hold against all testers.
The equality is for all coefficients of the product by E^q. -/
def Multiple (q : Nat) (raw x : A.Free) : Prop :=
  ∀ y k, X.Q k raw y = if q ≤ k then X.Q (k-q) x y else 0

theorem no_division (x : A.Free) : X.Multiple 0 x x := by
  intro y k
  simp

theorem move {D : Saddle A B} (back : B.Free → A.Free) (slide : ∀ k a b,
    Y.Q k (D.onFree a) b = X.Q k a (back b))
    {q : Nat} {raw x : A.Free} (d : X.Multiple q raw x) :
    Y.Multiple q (D.onFree raw) (D.onFree x) := by
  intro y k
  rw [slide,slide,d]

def sum (A : Boundary) (l : List A.Foam) := (l.map A.gen).sum
def packet (l : List A.Foam) := combined l X.cards

theorem combine (a b : List A.Foam) (k : Nat) :
    binary (K:=K) (X.Q k (sum A a) (sum A b)) =
    r.coefficient (Roots.cut n (X.packet a) (X.packet b)) 0 (3 * (k : Int)) := by
  unfold packet
  rw [← perm r (distribute_cut n a b X.cards X.cards)]
  have plus (x y : F) : binary (K:=K) (x+y) = binary x + binary y :=
    (r.bit_sum x y).symm
  have nil : binary (K:=K) 0 = 0 := by simp [binary]
  have one (x : A.Foam) :
      binary (K:=K) (X.Q k (A.gen x) (sum A b)) =
        r.coefficient (b.flatMap fun y => Roots.cut n (X.cards x) (X.cards y)) 0
          (3 * (k : Int)) := by
    induction b with
    | nil => simp [sum,nil,coefficient]
    | cons y l ih =>
      have e : sum A (y::l) = A.gen y + sum A l := by simp [sum]
      rw [e,map_add,plus,X.closed,ih]
      simp only [coefficient,List.flatMap_cons,List.map_append,List.sum_append]
  induction a with
  | nil => simp [sum,nil,coefficient]
  | cons x l ih =>
    have e : sum A (x::l) = A.gen x + sum A l := by simp [sum]
    rw [e,map_add,LinearMap.add_apply,plus,one,ih]
    simp only [coefficient,List.flatMap_cons,List.map_append,List.sum_append]

theorem pair {a b : List A.Foam} {x y : A.Free} {u v : Nat} {f g : Fibers}
    (aa : X.Multiple u (sum A a) x) (bb : X.Multiple v (sum A b) y)
    (symm : ∀ k l h, X.Q k l h = X.Q k h l)
    (l : ∀ i < n, (X.packet a i).Perm (f i))
    (h : ∀ i < n, (X.packet b i).Perm (g i)) :
    binary (K:=K) (A.testing y (A.classOf x)) =
      r.coefficient (Roots.cut n f g) (u+v) 0 := by
  rw [← perm r (reorder l h),shift_coeff,← X.combine a b,aa,ite_eq_left (by omega),
    Nat.add_sub_cancel_left,symm,bb,ite_eq_left le_rfl,Nat.sub_self,symm,X.zero]

end Form
end
end JFlat.Disk.Spherical.Fixed.Ordinary

namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Roots
variable {K : Type} [Field K] {r : Roots K} {A B : Boundary}
  {n m j : Nat} {t : Frame}

/-- Every coefficient of a graded one-variable polynomial is recovered
from its value at one and its degree, including the zero polynomial. -/
theorem graded_entry {q : ℕ →₀ F} {d : Int} (h : Homogeneous q d) (k : Nat) :
    q k = if d = 6 * (k : Int) then unitValue q else 0 := by
  split
  next hd =>
    have e : q = Finsupp.single k (q k) := by
      ext a
      by_cases ha : a = k
      · simp [ha]
      · have zero : q a = 0 := by
          by_contra c
          have := h a c
          omega
        simp [zero,Ne.symm ha]
    unfold unitValue
    conv => rhs; rw [e,Finsupp.linearCombination_single]
    simp
  next hd =>
    by_contra c
    exact hd (h k c)

variable (X : r.CutData A n)

def coeffForm (k : Nat) : A.Free →ₗ[F] A.Free →ₗ[F] F :=
  Finsupp.linearCombination F (fun a : A.Foam =>
    Finsupp.linearCombination F (fun b : A.Foam => X.closed.poly a b k))

theorem coeff_gen (a b : A.Foam) (k : Nat) :
    coeffForm X k (A.gen a) (A.gen b) = X.closed.poly a b k := by
  simp [coeffForm,Boundary.gen,Finsupp.linearCombination_single]

theorem coeff_zero (x y : A.Free) :
    coeffForm X 0 x y = A.testing y (A.classOf x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,LinearMap.add_apply,ha,hb,map_add,map_add]
  | single a c =>
    have e : Finsupp.single a c = c • A.gen a := by simp [Boundary.gen]
    rw [e,map_smul,LinearMap.smul_apply,map_smul,map_smul]
    congr 1
    induction y using Finsupp.induction_linear with
    | zero => simp [Boundary.testing]
    | add a b ha hb => rw [map_add,ha,hb,testing_add]
    | single b v =>
      have u : Finsupp.single b v = v • A.gen b := by simp [Boundary.gen]
      have m : ∀ y : A.Free, A.testing (v • y) (A.classOf (A.gen a)) =
          v • A.testing y (A.classOf (A.gen a)) := by
        intro y
        simp [Boundary.testing,LinearMap.comp_apply]
      rw [u,map_smul,m,coeff_gen,A.testing_single,X.closed.constant]

def GradedCuts : Prop :=
  ∀ x y, ∀ a ∈ Roots.cut n (X.colors x) (X.colors y), a.weight = X.degree x + X.degree y

theorem recovered (h : GradedCuts X) (x y : A.Foam) (k : Nat) :
    binary (K:=K) (coeffForm X k (A.gen x) (A.gen y)) =
      r.coefficient (Roots.cut n (X.colors x) (X.colors y)) 0 (3 * (k : Int)) := by
  have u := X.split x y
  have m : ∀ a ∈ X.closed.terms x y, a.weight = X.degree x + X.degree y + 6 * ((0:Nat):Int) :=
    fun a ha => by simpa using h x y a (u.mem_iff.mp ha)
  rw [coeff_gen,graded_entry (X.degree_add x y),← perm r u,
    r.at_weight (X.closed.even x y) m,X.closed.evaluate]
  have e : 2 * (3 * (k : Int)) = 6 * (k : Int) := by omega
  rw [e]
  split <;> simp [binary]

def fromClosed (h : GradedCuts X) : Form r A n :=
  ⟨X.colors,coeffForm X,coeff_zero X,recovered X h⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary

namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Roots
variable {K : Type} [Field K] {r : Roots K} {A B : Boundary}
  {n m j : Nat} {t : Frame}

theorem swap_dots (r : Roots K) (a b : Term) :
    r.closedTerm (a.attach b) = r.closedTerm (b.attach a) := by
  simp only [closedTerm,dotsValue,Term.attach,List.map_append,List.prod_append]
  rw [add_comm a.c0,add_comm a.c1,add_comm a.c2,mul_comm ((List.map _ a.dots).prod)]

theorem swap_map {α : Type} (u v : Fibers) (val : Term → α)
    (eq : ∀ a b : Term, val (a.attach b) = val (b.attach a)) :
    ((Roots.cut n u v).map val).Perm ((Roots.cut n v u).map val) := by
  unfold Roots.cut
  simp only [List.map_flatMap,List.map_map]
  apply List.Perm.flatMap_left
  intro i _
  let f := fun a b : Term => [val (a.attach b)]
  have g := swap_lists (u i) (v i) f
  have map_one (a : Term) (l : List Term) :
      (l.flatMap fun b => [val (a.attach b)]) = l.map (fun b => val (a.attach b)) := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [ih]
  change ((u i).flatMap fun a => (v i).map fun b => val (a.attach b)).Perm
    ((v i).flatMap fun b => (u i).map fun a => val (b.attach a))
  refine (List.Perm.of_eq ?_).trans (g.trans (List.Perm.of_eq ?_))
  · exact List.flatMap_congr fun a _ => (map_one a (v i)).symm
  · apply List.flatMap_congr
    intro b _
    refine Eq.trans ?_ (map_one b (u i))
    exact List.flatMap_congr fun a _ => congrArg (fun k => [k]) (eq a b)

theorem swap_coefficient (r : Roots K) (u v : Fibers) (k : Int) :
    r.coefficient (Roots.cut n u v) 0 k = r.coefficient (Roots.cut n v u) 0 k := by
  let val := fun a : Term => if a.powerAt 0 = k then r.closedTerm a else 0
  suffices eq : ∀ a b : Term, val (a.attach b) = val (b.attach a) from
    (swap_map (n:=n) u v val eq).sum_eq
  intro a b
  have e : (a.attach b).powerAt 0 = (b.attach a).powerAt 0 := by
    simp only [Term.powerAt,Term.mass,Term.attach,List.map_append,List.sum_append]
    omega
  simp only [val,e,swap_dots r a b]

namespace Form
variable (X : Form r A n)

theorem symmetric (k : Nat) (x y : A.Free) : X.Q k x y = X.Q k y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,LinearMap.add_apply,ha,hb,map_add]
  | single a c =>
    have e : Finsupp.single a c = c • A.gen a := by simp [Boundary.gen]
    rw [e,map_smul,LinearMap.smul_apply,map_smul]
    congr 1
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,ha,hb,map_add,LinearMap.add_apply]
    | single b v =>
      have u : Finsupp.single b v = v • A.gen b := by simp [Boundary.gen]
      rw [u,map_smul,map_smul,LinearMap.smul_apply]
      congr 1
      apply binary_injective (K:=K)
      rw [X.closed,X.closed,swap_coefficient]

end Form

abbrev size (t : Frame) (j : Nat) := t.input.colors[j]!.size

/-- Only unweighted coloring restrictions, in both directions.
There is no assumption that the two saddles have equal evaluations. -/
structure Sewing (X : Form r A (size t j)) (Y : Form r B (size t ((j+1)%4))) where
  glue : A.Foam → B.Foam
  reflect : B.Foam → A.Foam
  out : ∀ x i, i < size t ((j+1)%4) →
    (Y.cards (glue x) i).Perm (Middle.advance t.input j (X.cards x) i)
  back : ∀ y i, i < size t j →
    (X.cards (reflect y) i).Perm (Slide.backward (Interface.interfaces t.input j) (Y.cards y) i)

namespace Sewing
variable {X : Form r A (size t j)} {Y : Form r B (size t ((j+1)%4))}
  (S : Sewing X Y) (hj : j < 4) (ok : Interface.check t j = true)

include hj ok in
theorem slide (a : A.Foam) (b : B.Foam) (k : Nat) :
    Y.Q k (B.gen (S.glue a)) (B.gen b) = X.Q k (A.gen a) (A.gen (S.reflect b)) := by
  apply binary_injective (K:=K)
  rw [Y.closed,X.closed]
  apply perm
  exact (reorder (S.out a) (fun _ _ => List.Perm.refl _)).trans
    ((Slide.reflection hj ok _ _).trans
      (reorder (fun _ _ => List.Perm.refl _) (S.back b)).symm)

def saddle (S : Sewing X Y) (hj : j < 4) (ok : Interface.check t j = true) : Saddle A B where
  glue := S.glue
  reflect := S.reflect
  slide := by
    intro x y
    have h := S.slide hj ok x y 0
    rw [Y.zero,X.zero,B.testing_single,A.testing_single] at h
    exact h

def reverse : B.Free →ₗ[F] A.Free := Finsupp.linearCombination F (A.gen ∘ S.reflect)

theorem adjoint (k : Nat) (a : A.Free) (b : B.Free) :
    Y.Q k ((S.saddle hj ok).onFree a) b = X.Q k a (S.reverse b) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,LinearMap.add_apply,ha,hb,map_add,LinearMap.add_apply]
  | single a c =>
    have e : Finsupp.single a c = c • A.gen a := by simp [Boundary.gen]
    rw [e,map_smul,map_smul,LinearMap.smul_apply,map_smul,LinearMap.smul_apply]
    congr 1
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add,hu,hv,map_add,map_add]
    | single b v =>
      have u : Finsupp.single b v = v • B.gen b := by simp [Boundary.gen]
      rw [u,map_smul,map_smul,map_smul]
      have w : (S.saddle hj ok).onFree (A.gen a) = B.gen (S.glue a) := by
        simp [Saddle.onFree,saddle,Boundary.gen,Finsupp.linearCombination_single]
      have z : S.reverse (B.gen b) = A.gen (S.reflect b) := by
        simp [reverse,Boundary.gen,Finsupp.linearCombination_single]
      rw [w,z,S.slide hj ok]

end Sewing
end
end JFlat.Disk.Spherical.Fixed.Ordinary

/-! Place just the individual summands of the selected geometric words.
No spanning, Gram or saddle matrix is assumed. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Roots

variable {K : Type} [Field K] {r : Roots K} {A B : Boundary} {n m j : Nat} {t : Frame}
  {X : Form r A (size t j)} {Y : Form r B (size t ((j+1)%4))}
  {U : Rows t j n} {V : Rows t ((j+1)%4) m}

structure Placed (X : Form r A (size t j)) (U : Rows t j n) where
  part : ∀ i : Fin n, Supported.Index (t.original j i.val) → A.Foam
  fibers : ∀ i u k, k < size t j →
    (X.cards (part i u) k).Perm ((U.supported i).summand false u k)

namespace Placed
variable (R : Placed X U)
def pieces (i : Fin n) := (t.original j i.val).terms.attach.map (R.part i)

theorem inventory (i : Fin n) (k : Nat) (hk : k < size t j) :
    (X.packet (R.pieces i) k).Perm (lists t j i.val k) := by
  rw [lists,← (U.supported i).fromComponents_eq false U.colors k hk]
  unfold Form.packet pieces combined Supported.fromComponents
  rw [List.flatMap_map]
  exact List.Perm.flatMap_left _ fun a _ => R.fibers i a k hk

/-- Only a divided column calls for an additional representative. -/
def Lifts := ∀ i : Fin n, (t.original j i.val).divide = true →
  ∃ x, X.Multiple 1 (Form.sum A (R.pieces i)) x

theorem available (h : R.Lifts) (i : Fin n) :
    ∃ x, X.Multiple (Rows.delay i.val t j) (Form.sum A (R.pieces i)) x := by
  unfold Rows.delay offset
  split
  next v => exact h i v
  next => exact ⟨_,X.no_division _⟩

def reps (h : R.Lifts) (i : Fin n) := (R.available h i).choose

theorem gram (h : R.Lifts) {G : Mat n n} (k : U.closedGram r G) :
    A.Gram (R.reps h) G := by
  intro i a
  apply binary_injective (K:=K)
  have x := X.pair (R.available h a).choose_spec (R.available h i).choose_spec
    X.symmetric (R.inventory a) (R.inventory i)
  exact x.trans ((perm r (U.permutation i a).symm _ _).trans (k i a).2)
end Placed

namespace Sewing
variable (S : Sewing X Y) (hj : j < 4) (ok : Interface.check t j = true)

include hj ok in
theorem forward_list (l : List A.Foam) (k : Nat) (hk : k < size t ((j+1)%4)) :
    (Y.packet (l.map S.glue) k).Perm (across t.input j (X.packet l) k) := by
  let es := Interface.interfaces t.input j
  let f := fun (x : A.Foam) (e : Interface.Link) =>
    if e.dst = k then (X.cards x e.src).map (elbow e).attach else []
  have a := swap_lists l es f
  refine List.Perm.trans ?_ (a.trans (List.Perm.of_eq ?_))
  · unfold Form.packet combined
    rw [List.flatMap_map]
    apply List.Perm.flatMap_left
    intro x _
    have h := S.out x k hk
    rw [Middle.advance_eq (Y:=X.cards x) hj ok (fun _ _ => rfl)] at h
    exact h
  · apply List.flatMap_congr
    intro e _
    by_cases u : e.dst = k <;> simp [f,u,Form.packet,combined,List.map_flatMap]

include ok in
theorem carry {a b : Fibers} (h : ∀ i < size t j, (a i).Perm (b i)) (k : Nat) :
    (across t.input j a k).Perm (across t.input j b k) := by
  apply List.Perm.flatMap_left
  intro e he
  have d := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 e he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at d
  split
  · exact (h e.src d.1.1.1).map _
  · exact .refl _

theorem sum_glue (l : List A.Foam) :
    (S.saddle hj ok).onFree (Form.sum A l) = Form.sum B (l.map S.glue) := by
  induction l with
  | nil => simp [Form.sum]
  | cons a l ih =>
    have e : (S.saddle hj ok).onFree (A.gen a) = B.gen (S.glue a) := by
      simp [Saddle.onFree,saddle,Boundary.gen,Finsupp.linearCombination_single]
    unfold Form.sum at ih ⊢
    rw [List.map_cons,List.sum_cons,map_add,e,ih,List.map_cons,List.map_cons,List.sum_cons]

theorem images (R : Placed X U) (T : Placed Y V) (u : R.Lifts) (v : T.Lifts)
    {P : Mat m n} (k : U.closedImage r V P) :
    (S.saddle hj ok).Images (R.reps u) (T.reps v) P := by
  intro i a
  apply binary_injective (K:=K)
  have w := X.move Y (D:=S.saddle hj ok) S.reverse (S.adjoint hj ok)
    (R.available u a).choose_spec
  rw [S.sum_glue] at w
  have h := Y.pair w (T.available v i).choose_spec Y.symmetric
    (fun c hc => (S.forward_list hj ok _ c hc).trans (carry ok (R.inventory a) c)) (T.inventory i)
  have e := (k i a).2
  rw [U.image_eq V hj ok] at e
  exact h.trans e

end Sewing
end
end JFlat.Disk.Spherical.Fixed.Ordinary

/-! A local route from the marked embedded pieces to the full quotient.
Boundary.Foam is unrestricted. Rows only index the selected summands.
All polynomial and color inputs precede any comparison with a bit matrix. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Roots
variable {K : Type} [Field K] {r : Roots K} {t raw u : Frame}
  {j n : Nat} {d : Quad} {s : Square}

structure Corner (r : Roots K) (t : Frame) (j n : Nat) where
  boundary : Boundary
  form : Form r boundary (size t j)
  rows : Rows t j n
  placement : Placed form rows
  lift : placement.Lifts

def Corner.representatives (X : Corner r t j n) := X.placement.reps X.lift

theorem Corner.symmetry (X : Corner r t j n) : X.boundary.Symmetric := by
  intro a b
  have h := X.form.symmetric 0 (X.boundary.gen a) (X.boundary.gen b)
  rw [X.form.zero,X.form.zero,X.boundary.testing_single,X.boundary.testing_single] at h
  exact h

structure Assembly (r : Roots K) (t : Frame) (d : Quad) where
  x : Corner r t 0 d.a
  y : Corner r t 1 d.b
  z : Corner r t 2 d.c
  w : Corner r t 3 d.d
  a : Sewing x.form y.form
  b : Sewing y.form z.form
  c : Sewing z.form w.form
  e : Sewing w.form x.form

namespace Assembly
variable (P : Assembly r t d) (ok : Interface.allFour t = true)

def diagram (P : Assembly r t d) (ok : Interface.allFour t = true) : Diagram :=
  ⟨P.x.boundary,P.y.boundary,P.z.boundary,P.w.boundary,
    P.a.saddle (by decide) (cert_at ok (by decide : 0 < 4)),
    P.b.saddle (by decide) (cert_at ok (by decide : 1 < 4)),
    P.c.saddle (by decide) (cert_at ok (by decide : 2 < 4)),
    P.e.saddle (by decide) (cert_at ok (by decide : 3 < 4))⟩

theorem evidence (q : Pairings r t d s) : (P.diagram ok).Evidence s d := by
  refine ⟨P.x.representatives,P.y.representatives,P.z.representatives,P.w.representatives,
    P.x.placement.gram P.x.lift q.g0,P.y.placement.gram P.y.lift q.g1,
    P.z.placement.gram P.z.lift q.g2,P.w.placement.gram P.w.lift q.g3,?_,?_,?_,?_⟩
  · exact P.a.images (by decide) (cert_at ok (by decide : 0 < 4))
      P.x.placement P.y.placement P.x.lift P.y.lift q.ih
  · exact P.b.images (by decide) (cert_at ok (by decide : 1 < 4))
      P.y.placement P.z.placement P.y.lift P.z.lift q.unzip
  · exact P.c.images (by decide) (cert_at ok (by decide : 2 < 4))
      P.z.placement P.w.placement P.z.lift P.w.lift q.saddle
  · exact P.e.images (by decide) (cert_at ok (by decide : 3 < 4))
      P.w.placement P.x.placement P.w.lift P.x.lift q.zip

end Assembly

theorem c30 (e : cFrame = some t) (P : Assembly r t cDims)
    (bound : Reductions (P.diagram (Interface.c30 e)) cDims) :
    (P.diagram (Interface.c30 e)).Ordinary cDims cRanks cHom := by
  obtain ⟨v,s,g,f,h⟩ := constants_c30 r
  cases Option.some.inj (e.symm.trans g)
  obtain ⟨z,l,u⟩ := c30_certificate
  cases Option.some.inj (f.symm.trans l)
  exact (P.diagram (Interface.c30 e)).descend_chain bound.capacity
    (P.evidence (Interface.c30 e) h) u.1 u.2

theorem w4 (e : wFrames = some (raw,t,u)) :
    (∀ (P : Assembly r t wSmall) (R : Corner r raw 0 180)
       (_ : R.boundary = P.x.boundary), R.boundary.Covers R.representatives →
       Reduced P.y.boundary 168 → Reduced P.z.boundary 72 → Reduced P.w.boundary 84 →
       (P.diagram (Interface.w4 e).2.1).Ordinary wSmall wRanks wHom) ∧
    (∀ P : Assembly r u wDims, Reductions (P.diagram (Interface.w4 e).2.2) wDims →
       (P.diagram (Interface.w4 e).2.2).Ordinary wDims wGeneric acyclic) := by
  obtain ⟨a,b,c,z,g,f,⟨_,G⟩,h,k⟩ := constants_w4 r
  have same := Option.some.inj (e.symm.trans g)
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  obtain ⟨q,l,v⟩ := w4_certificate
  cases Option.some.inj (f.symm.trans l)
  constructor
  · intro P R equal cover y z w
    have form := R.placement.gram R.lift G
    have cap := R.boundary.pullback_bound (Boundary.gram_pullback R.symmetry cover form)
    rw [v.reducedGram,equal] at cap
    exact (P.diagram (Interface.w4 e).2.1).descend_chain
      ⟨cap,reduced_bound y,reduced_bound z,reduced_bound w⟩
      (P.evidence (Interface.w4 e).2.1 h) v.pairedForm v.paired
  · intro P cap
    exact (P.diagram (Interface.w4 e).2.2).descend_chain cap.capacity
      (P.evidence (Interface.w4 e).2.2 k) v.liftOneForm v.liftOne

end
end JFlat.Disk.Spherical.Fixed.Ordinary
