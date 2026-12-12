import HomologicalSnark.LabelledIncidence
import HomologicalSnark.FactorHyperplane
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

/-! Edge paths as actual mod-two singular homology classes.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. The singular functor and the
alternating-face complex are from Mathlib. -/

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace HomologicalSnark.Singular
open Presentation

abbrev F₂ := ZMod 2
abbrev coeff := ModuleCat.of F₂ F₂
noncomputable abbrev Sing (X : TopCat.{0}) := TopCat.toSSet.obj X
noncomputable abbrev chains (X : TopCat.{0}) := (Sing X).chainComplex coeff
noncomputable abbrev H₁ (X : TopCat.{0}) :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F₂) 1).obj coeff).obj X

abbrev Incidence (G : Presentation m) := EdgeIncidence G

/-- The restrictions to the one-cells of a continuous graph map. Both face
maps in this definition are those of the singular simplicial set. -/
structure Drawing {G : Presentation m} (I : Incidence G) (X : TopCat.{0}) where
  vertex : Fin G.stars.length → (Sing X) _⦋0⦌
  edge : Fin m → (Sing X) _⦋1⦌
  endpoint : ∀ e i, (Sing X).δ i (edge e) = vertex (I.ends e i)

noncomputable def Drawing.map {G : Presentation m} {I : Incidence G} {X Y : TopCat.{0}}
    (P : Drawing I X) (f : X ⟶ Y) : Drawing I Y where
  vertex v := (TopCat.toSSet.map f).app _ (P.vertex v)
  edge e := (TopCat.toSSet.map f).app _ (P.edge e)
  endpoint e i := by
    rw [← P.endpoint]
    exact (SSet.δ_naturality_apply _ _ _).symm

private theorem double_zero {A : Type*} [AddCommGroup A] [Module F₂ A] (a : A) :
    a + a = 0 := by
  calc a + a = (1 + 1 : F₂) • a := by rw [add_smul,one_smul]
       _ = 0 := by rw [show (1+1 : F₂) = 0 from rfl,zero_smul]

theorem add_self_mod_two {A : Type*} [AddCommGroup A] [Module F₂ A] (a : A) : a + a = 0 :=
  double_zero a

private theorem negative_eq {A : Type*} [AddCommGroup A] [Module F₂ A] (a : A) :
    -a = a := neg_eq_of_add_eq_zero_left (double_zero a)

private def select [Zero A] (b : Bool) (a : A) : A := if b then a else 0

private theorem select_xor {A : Type*} [AddCommGroup A] [Module F₂ A] (b c : Bool) (a : A) :
    select (b ^^ c) a = select b a + select c a := by
  cases b <;> cases c <;> simp [select,double_zero]

private theorem even_star {s : Star m} (x : BitVec m)
    (hd : s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2)
    (h : x &&& s.mask ∈ 0 :: s.pairs) :
    (x.getLsbD s.1.val ^^ x.getLsbD s.2.1.val ^^ x.getLsbD s.2.2.val) = false := by
  rcases List.mem_cons.mp h with h | h
  · obtain ⟨a,b,c⟩ := s
    have bit (i : Fin m) := congrArg (fun z : BitVec m => z.getLsbD i.val) h
    have A := bit a
    have B := bit b
    have C := bit c
    simp only [Star.mask,BitVec.getLsbD_and,BitVec.getLsbD_or,bitAt,
      decide_true,Bool.true_or,Bool.or_true,Bool.and_true] at A B C
    rw [show (0 : BitVec m) = 0#m from rfl,BitVec.getLsbD_zero] at A B C
    exact (show (x.getLsbD a.val ^^ x.getLsbD b.val ^^ x.getLsbD c.val) = false by rw [A,B,C]; rfl)
  · have hc : (~~~(~~~x)) &&& s.mask ∈ s.pairs := by simpa using h
    have deg := (matching_at_star_iff hd).mp hc
    simp only [degreeAt,BitVec.getLsbD_not,Fin.isLt,decide_true,Bool.true_and] at deg
    cases ha : x.getLsbD s.1.val <;> cases hb : x.getLsbD s.2.1.val <;>
      cases hc : x.getLsbD s.2.2.val <;> simp_all

section
variable {G : Presentation m} {I : Incidence G} {X : TopCat.{0}}

noncomputable def edgeChain (P : Drawing I X) (x : BitVec m) : coeff ⟶ (chains X).X 1 :=
  ((List.finRange m).map fun e => select (x.getLsbD e.val) ((Sing X).ιChainComplex (P.edge e))).sum

theorem edgeChain_eq_sum (P : Drawing I X) (x : BitVec m) : edgeChain P x =
    ∑ e : Fin m, if x.getLsbD e.val then (Sing X).ιChainComplex (P.edge e) else 0 :=
  (Fin.sum_univ_def _).symm

private theorem sum_comp_list {A B C : ModuleCat F₂} (xs : List α) (k : α → (A ⟶ B)) (f : B ⟶ C) :
    (xs.map k).sum ≫ f = (xs.map fun x => k x ≫ f).sum := by
  induction xs <;> simp_all [Preadditive.add_comp]

private theorem sum_flat_list {A : Type*} [AddCommMonoid A] (xs : List α)
    (row : α → List β) (p : β → A) :
    ((xs.flatMap row).map p).sum = (xs.map fun x => ((row x).map p).sum).sum := by
  induction xs <;> simp_all

private theorem sum_add_list {A : Type*} [AddCommMonoid A] (xs : List α) (p q : α → A) :
    (xs.map fun x => p x + q x).sum = (xs.map p).sum + (xs.map q).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; ac_rfl

theorem edgeChain_add (P : Drawing I X) (a b : BitVec m) :
    edgeChain P (a ^^^ b) = edgeChain P a + edgeChain P b := by
  simp only [edgeChain,BitVec.getLsbD_xor,select_xor,sum_add_list]

theorem edgeChain_cycle (P : Drawing I X) (x : G.Cycle) : edgeChain P x.val ≫ (chains X).d 1 0 = 0 := by
  classical
  let term (ev : Fin m × Fin G.stars.length) : coeff ⟶ (chains X).X 0 :=
    select (x.val.getLsbD ev.1.val) ((Sing X).ιChainComplex (P.vertex ev.2))
  have side (e : Fin m) :
      select (x.val.getLsbD e.val) ((Sing X).ιChainComplex (P.edge e)) ≫ (chains X).d 1 0 =
        term (e,I.ends e 0) + term (e,I.ends e 1) := by
    cases h : x.val.getLsbD e.val
    · simp only [term,h,select,Bool.false_eq_true,ite_false,zero_comp,zero_add]
    · simp only [term,select,h,ite_true]
      rw [SSet.ιChainComplex_d]
      simp [Fin.sum_univ_two,P.endpoint,negative_eq]
  have row (v : Fin G.stars.length) :
      (((starList G.stars[v.val]).map fun e => (e,v)).map term).sum = 0 := by
    let s := G.stars[v.val]
    have ev := even_star x.val (I.distinct s (List.getElem_mem ..)) (x.property s (List.getElem_mem ..))
    change select (x.val.getLsbD s.1.val) _ +
      (select (x.val.getLsbD s.2.1.val) _ + (select (x.val.getLsbD s.2.2.val) _ + 0)) = 0
    cases ha : x.val.getLsbD s.1.val <;> cases hb : x.val.getLsbD s.2.1.val <;>
      cases hc : x.val.getLsbD s.2.2.val <;> simp_all [select,double_zero]
  have reindex := (I.flags.map term).sum_eq
  simp only [sum_flat_list,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,row] at reindex
  rw [edgeChain,sum_comp_list]
  simp only [side]
  simpa using reindex

noncomputable def singularClass (X : TopCat.{0}) (c : coeff ⟶ (chains X).X 1)
    (hc : c ≫ (chains X).d 1 0 = 0) : H₁ X :=
  ((chains X).liftCycles c 0 (ChainComplex.next_nat_succ 0) hc ≫
    (chains X).homologyπ 1) (1 : F₂)

theorem singularClass_add {a b c : coeff ⟶ (chains X).X 1} (h : c = a+b)
    (ha : a ≫ (chains X).d 1 0 = 0) (hb : b ≫ (chains X).d 1 0 = 0) (hc : c ≫ (chains X).d 1 0 = 0) :
    singularClass X c hc = singularClass X a ha + singularClass X b hb := by
  have eq : (chains X).liftCycles c 0 (ChainComplex.next_nat_succ 0) hc =
      (chains X).liftCycles a 0 (ChainComplex.next_nat_succ 0) ha +
      (chains X).liftCycles b 0 (ChainComplex.next_nat_succ 0) hb := by
    apply (cancel_mono ((chains X).iCycles 1)).mp
    simpa only [HomologicalComplex.liftCycles_i,Preadditive.add_comp] using h
  unfold singularClass
  rw [eq,Preadditive.add_comp]
  rfl

noncomputable def factorClass (P : Drawing I X) (x : G.Cycle) : H₁ X :=
  singularClass X (edgeChain P x.val) (edgeChain_cycle P x)

theorem factorClass_add (P : Drawing I X) (a b : G.Cycle) :
    factorClass P (cycleSum a b) = factorClass P a + factorClass P b :=
  singularClass_add (edgeChain_add P a.val b.val) _ _ _

theorem factorClass_zero_of_boundary (P : Drawing I X) (x : G.Cycle) (z : coeff ⟶ (chains X).X 2)
    (hz : edgeChain P x.val = z ≫ (chains X).d 2 1) : factorClass P x = 0 := by
  have h := (chains X).liftCycles_homologyπ_eq_zero_of_boundary (edgeChain P x.val) 0
    (ChainComplex.next_nat_succ 0) z hz
  exact congrArg (fun k : coeff ⟶ H₁ X => k (1 : F₂)) h

theorem singularClass_natural {Y : TopCat.{0}} (f : X ⟶ Y) {c : coeff ⟶ (chains X).X 1}
    {d : coeff ⟶ (chains Y).X 1} (hc : c ≫ (chains X).d 1 0 = 0) (hd : d ≫ (chains Y).d 1 0 = 0)
    (eq : c ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) coeff).f 1 = d) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F₂) 1).obj coeff).map f)
      (singularClass X c hc) = singularClass Y d hd := by
  let g := SSet.chainComplexMap (TopCat.toSSet.map f) coeff
  have natural :
      ((chains X).liftCycles c 0 (ChainComplex.next_nat_succ 0) hc ≫ (chains X).homologyπ 1) ≫
        HomologicalComplex.homologyMap g 1 =
      (chains Y).liftCycles d 0 (ChainComplex.next_nat_succ 0) hd ≫ (chains Y).homologyπ 1 := by
    rw [Category.assoc,HomologicalComplex.homologyπ_naturality,← Category.assoc,
      HomologicalComplex.liftCycles_comp_cyclesMap]
    simp only [g,eq]
  exact congrArg (fun k : coeff ⟶ H₁ Y => k (1 : F₂)) natural

theorem factorClass_natural {Y : TopCat.{0}} (P : Drawing I X) (f : X ⟶ Y) (x : G.Cycle) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F₂) 1).obj coeff).map f)
      (factorClass P x) = factorClass (P.map f) x := by
  apply singularClass_natural
  unfold edgeChain
  rw [sum_comp_list]
  congr 1
  apply List.map_congr_left
  intro e _
  cases h : x.val.getLsbD e.val <;> simp [select,Drawing.map]

end

noncomputable def coord {A : Type} [AddCommGroup A] [Module F₂ A] [Module.Finite F₂ A]
    (a : A) : BitVec (Module.finrank F₂ A) :=
  (BitVec.ofBoolListLE (List.ofFn fun i => decide (((Module.finBasis F₂ A).equivFun a) i = 1))).cast
    (by simp)

private theorem coord_bit {A : Type} [AddCommGroup A] [Module F₂ A] [Module.Finite F₂ A]
    (a : A) (i : Fin (Module.finrank F₂ A)) : (coord a).getLsbD i.val =
      decide (((Module.finBasis F₂ A).equivFun a) i = 1) := by
  simp only [coord,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

theorem coord_inj {A : Type} [AddCommGroup A] [Module F₂ A] [Module.Finite F₂ A] :
    Function.Injective (coord (A := A)) := by
  intro a b h
  apply (Module.finBasis F₂ A).equivFun.injective
  funext i
  have bit := congrArg (fun z => z.getLsbD i.val) h
  simp only [coord_bit] at bit
  exact (show ∀ a b : F₂, decide (a = 1) = decide (b = 1) → a = b by decide) _ _ bit

theorem coord_add {A : Type} [AddCommGroup A] [Module F₂ A] [Module.Finite F₂ A] (a b : A) :
    coord (a+b) = coord a ^^^ coord b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin (Module.finrank F₂ A) := ⟨j,hj⟩
  change (coord (a+b)).getLsbD i.val = (coord a ^^^ coord b).getLsbD i.val
  simp only [BitVec.getLsbD_xor,coord_bit,map_add,Pi.add_apply]
  exact (show ∀ a b : F₂, decide (a+b = 1) = (decide (a = 1) ^^ decide (b = 1)) by decide) _ _

/-- The actual edge classes of every continuous map satisfy a three-factor
relation. The target has finite-dimensional singular H1 of dimension at most three. -/
theorem odd_cover_singular_relation {G : Presentation m} (cover : OddMatchingCover G)
    {I : Incidence G} {X Y : TopCat.{0}} (P : Drawing I X) (f : X ⟶ Y)
    [Module.Finite F₂ (H₁ Y)] (small : Module.finrank F₂ (H₁ Y) ≤ 3) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧ G.Factor c.val ∧
      factorClass (P.map f) a + factorClass (P.map f) b = factorClass (P.map f) c := by
  let Q := P.map f
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := odd_cover_class_relation cover small (factorClass Q) coord
    (fun _ _ eq => coord_inj eq) (fun a b => by rw [factorClass_add,coord_add])
  exact ⟨a,b,c,ha,hb,hc,(factorClass_add Q a b).symm.trans h⟩

/-- A rank obstruction applies directly to singular classes, including when
the graph map identifies edges or vertices. -/
theorem singular_relation_of_rank {G : Presentation m} {I : Incidence G} {Y : TopCat.{0}}
    (P : Drawing I Y) [Module.Finite F₂ (H₁ Y)]
    (blocked : ∀ L : G.CycleMap (Module.finrank F₂ (H₁ Y)), ¬ L.SumFreeImage) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧ G.Factor c.val ∧
      factorClass P a + factorClass P b = factorClass P c := by
  classical
  let L : G.CycleMap (Module.finrank F₂ (H₁ Y)) :=
    ⟨fun a => coord (factorClass P a),fun a b => by rw [factorClass_add,coord_add]⟩
  by_contra no
  apply blocked L
  intro x y z hx hy hz zero
  let a : G.Cycle := ⟨x,hx.isCycle⟩
  let b : G.Cycle := ⟨y,hy.isCycle⟩
  let c : G.Cycle := ⟨z,hz.isCycle⟩
  apply no
  refine ⟨a,b,c,hx,hy,hz,coord_inj ?_⟩
  rw [coord_add]
  apply BitVec.xor_eq_zero_iff.mp
  rw [show 0#(Module.finrank F₂ (H₁ Y)) = (0 : BitVec (Module.finrank F₂ (H₁ Y))) from
    BitVec.eq_of_toNat_eq (by simp)]
  simpa only [a,b,c,CycleMap.read,dite_eq_left hx.isCycle,dite_eq_left hy.isCycle,
    dite_eq_left hz.isCycle,L] using zero

end HomologicalSnark.Singular
