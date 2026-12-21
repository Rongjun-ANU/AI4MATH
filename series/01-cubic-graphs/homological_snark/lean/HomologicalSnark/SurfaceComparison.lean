import HomologicalSnark.FaceDisks
import HomologicalSnark.BlanusaCycleCounts
import Mathlib.SetTheory.Cardinal.Finite

/-! Comparison of the finite facial quotient with mod-two singular homology.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory

namespace HomologicalSnark.Singular
open Presentation BlanusaFaces

private def faceWeight (u : Fin n → Bool) : Fin (n+1) → Bool := Fin.cases false u

private theorem normalized (M : FaceMap G (Fin (n+1))) (u : Fin (n+1) → Bool) :
    M.boundary (faceWeight (fun i => u i.succ ^^ u 0)) = M.boundary u := by
  have h (i : Fin (n+1)) : faceWeight (fun j => u j.succ ^^ u 0) i = (u i ^^ u 0) := by
    refine Fin.cases ?_ (fun _ => rfl) i
    simp [faceWeight]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let e : Fin _ := ⟨j,hj⟩
  rw [show j = e.val from rfl,boundary_bit,boundary_bit]
  simp only [FlowerCells.Cellular.cut,h]
  cases u (M.side e).1 <;> cases u (M.side e).2 <;> cases u 0 <;> rfl

private theorem independent (M : FaceMap G (Fin (n+1))) {u v : Fin n → Bool}
    (h : M.boundary (faceWeight u) = M.boundary (faceWeight v)) : u = v := by
  have zero : M.boundary (fun i => faceWeight u i ^^ faceWeight v i) = 0 := by
    rw [boundary_add,h,BitVec.xor_self]
    rfl
  have const := (boundary_zero_iff M _).mp zero
  funext i
  have eq := const i.succ 0
  change (u i ^^ v i) = false at eq
  cases a : u i <;> cases b : v i <;> simp_all

/-- With one face coefficient fixed to zero, each cellular class has
exactly one graph cycle for each choice of the other face coefficients. -/
theorem cellular_card {G : Presentation m} (I : Incidence G) (M : FaceMap G (Fin (n+1))) :
    Nat.card (Quotient (faceSetoid M)) * 2^n = Nat.card G.Cycle := by
  classical
  let Q := Quotient (faceSetoid M)
  let edge (v : Fin n → Bool) : G.Cycle := ⟨M.boundary (faceWeight v),
    boundary_cycle_of_distinct M I.distinct _⟩
  let add (x : Q × (Fin n → Bool)) := cycleSum x.1.out (edge x.2)
  have project (q : Q) (v : Fin n → Bool) : faceClass M (add (q,v)) = q := by
    apply Eq.trans _ (Quotient.out_eq q)
    apply Quotient.sound (s := faceSetoid M)
    refine ⟨faceWeight v,?_⟩
    change (q.out.val ^^^ M.boundary (faceWeight v)) ^^^ q.out.val = _
    rw [BitVec.xor_comm q.out.val,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  have injective : Function.Injective add := by
    rintro ⟨q,u⟩ ⟨r,v⟩ h
    have eq := congrArg (faceClass M) h
    rw [project,project] at eq
    subst r
    have bits := congrArg Subtype.val h
    change q.out.val ^^^ M.boundary (faceWeight u) = q.out.val ^^^ M.boundary (faceWeight v) at bits
    exact Prod.ext rfl (independent M ((BitVec.xor_right_inj _).mp bits))
  have onto : Function.Surjective add := by
    intro x
    let q := faceClass M x
    have eq : faceClass M q.out = faceClass M x := Quotient.out_eq q
    obtain ⟨u,h⟩ := Quotient.exact (s := faceSetoid M) eq
    let v (i : Fin n) := u i.succ ^^ u 0
    refine ⟨(q,v),Subtype.ext ?_⟩
    change q.out.val ^^^ M.boundary (faceWeight v) = x.val
    rw [normalized M u,← h,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  have card := Nat.card_congr (Equiv.ofBijective add ⟨injective,onto⟩)
  simpa [Q,Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card] using card

noncomputable def comparison {G : Presentation m} {I : Incidence G} {X : TopCat.{0}}
    (P : Drawing I X) (M : FaceMap G F) (filled : FillsFaces P.edge (sideFace M)) :
    Quotient (faceSetoid M) → H₁ X :=
  Quotient.lift (factorClass P) fun a b h =>
    FaceTriangles.class_eq_of_fills filled a b (Quotient.sound (s := faceSetoid M) h)

theorem comparison_surjective {G : Presentation m} {I : Incidence G} {X : TopCat.{0}}
    (P : Drawing I X) (M : FaceMap G F) (filled : FillsFaces P.edge (sideFace M))
    (gen : Function.Surjective (factorClass P)) : Function.Surjective (comparison P M filled) := by
  intro h
  obtain ⟨x,rfl⟩ := gen h
  exact ⟨faceClass M x,rfl⟩

/-- With n+1 faces on either Blanusa graph the full cellular quotient has
exactly 2^(10-n) elements, independently of singular homology. -/
theorem blanusa_cellular_card {G : Presentation 27} (which : G = blanusaOne ∨ G = blanusaTwo)
    (I : Incidence G) (M : FaceMap G (Fin (n+1))) :
    n ≤ 10 ∧ Nat.card (Quotient (faceSetoid M)) = 2^(10-n) := by
  have total : Nat.card G.Cycle = 2^10 := by
    rcases which with rfl | rfl
    · exact blanusaOne_cycle_card
    · exact blanusaTwo_cycle_card
  have h := (cellular_card I M).trans total
  by_cases zero : Nat.card (Quotient (faceSetoid M)) = 0
  · simp [zero] at h
  · have pos := Nat.pos_of_ne_zero zero
    have le : 2^n ≤ (2:Nat)^10 := by
      rw [← h]
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^n) pos
    have bound := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
    refine ⟨bound,Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos n) ?_⟩
    rw [h,← pow_add,Nat.sub_add_cancel bound]

/-- If graph cycles generate singular H₁, the Euler cardinality gives
injectivity of the actual comparison map, hence equality of both kernels. -/
theorem comparison_injective {G : Presentation m} {I : Incidence G} {X : TopCat.{0}}
    [Module.Finite F₂ (H₁ X)] (P : Drawing I X) (M : FaceMap G (Fin (n+1)))
    (filled : FillsFaces P.edge (sideFace M)) (gen : Function.Surjective (factorClass P))
    (euler : Nat.card G.Cycle = 2^(Module.finrank F₂ (H₁ X)+n)) :
    Function.Injective (comparison P M filled) := by
  classical
  have onto := comparison_surjective P M filled gen
  let _ : Finite G.Cycle := Finite.of_injective (fun x : G.Cycle => x.val.toFin)
    (fun _ _ h => Subtype.ext (BitVec.eq_of_toNat_eq (congrArg Fin.val h)))
  let _ : Finite (Quotient (faceSetoid M)) := Finite.of_surjective (faceClass M)
    (fun q => ⟨q.out,Quotient.out_eq q⟩)
  let _ : Finite (H₁ X) := Finite.of_surjective _ onto
  let _ : Fintype (H₁ X) := Fintype.ofFinite _
  let _ : Fintype (Quotient (faceSetoid M)) := Fintype.ofFinite _
  have hcard := Nat.card_congr (Module.finBasis F₂ (H₁ X)).equivFun.toEquiv
  have target : Nat.card (H₁ X) = 2^(Module.finrank F₂ (H₁ X)) := by
    simpa only [Nat.card_fun,Nat.card_fin,Nat.card_zmod] using hcard
  have card := cellular_card I M
  rw [euler,pow_add,← target] at card
  have same := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos n) card
  have eq : Fintype.card (Quotient (faceSetoid M)) = Fintype.card (H₁ X) := by
    simpa only [Nat.card_eq_fintype_card] using same
  exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq eq)).mpr onto

/-- The actual edge-class map identifies the facial quotient with singular H₁. -/
theorem comparison_bijective {G : Presentation m} {I : Incidence G} {X : TopCat.{0}}
    [Module.Finite F₂ (H₁ X)] (P : Drawing I X) (M : FaceMap G (Fin (n+1)))
    (filled : FillsFaces P.edge (sideFace M)) (gen : Function.Surjective (factorClass P))
    (euler : Nat.card G.Cycle = 2^(Module.finrank F₂ (H₁ X)+n)) :
    Function.Bijective (comparison P M filled) :=
  ⟨comparison_injective P M filled gen euler,comparison_surjective P M filled gen⟩

theorem sum_free_iff_singular {G : Presentation m} {I : Incidence G} {X : TopCat.{0}}
    [Module.Finite F₂ (H₁ X)] (P : Drawing I X) (M : FaceMap G (Fin (n+1)))
    (filled : FillsFaces P.edge (sideFace M)) (gen : Function.Surjective (factorClass P))
    (euler : Nat.card G.Cycle = 2^(Module.finrank F₂ (H₁ X)+n)) :
    BlanusaFaces.SumFree M ↔ ∀ a b c : G.Cycle, G.Factor a.val → G.Factor b.val → G.Factor c.val →
      factorClass P a + factorClass P b ≠ factorClass P c := by
  have inj := comparison_injective P M filled gen euler
  constructor
  · intro sf a b c ha hb hc eq
    apply sf a b c ha hb hc
    apply inj
    exact (factorClass_add P a b).trans eq
  · intro sf a b c ha hb hc eq
    exact sf a b c ha hb hc ((factorClass_add P a b).symm.trans (congrArg (comparison P M filled) eq))

/-- For either Blanusa graph with n+1 faces, the remaining topological
inputs are generation by graph cycles and the surface Euler count. -/
theorem blanusa_sum_free_iff_singular {G : Presentation 27} (which : G = blanusaOne ∨ G = blanusaTwo)
    {I : Incidence G} {X : TopCat.{0}} [Module.Finite F₂ (H₁ X)]
    (P : Drawing I X) (M : FaceMap G (Fin (n+1))) (filled : FillsFaces P.edge (sideFace M))
    (gen : Function.Surjective (factorClass P)) (euler : Module.finrank F₂ (H₁ X)+n = 10) :
    BlanusaFaces.SumFree M ↔ ∀ a b c : G.Cycle, G.Factor a.val → G.Factor b.val → G.Factor c.val →
      factorClass P a + factorClass P b ≠ factorClass P c := by
  apply sum_free_iff_singular P M filled gen
  rw [euler]
  rcases which with rfl | rfl
  · exact blanusaOne_cycle_card
  · exact blanusaTwo_cycle_card

/-- In either orientation type, the surface Euler equation and Betti number four
give the required seven face disks for the first Blanusa graph. -/
theorem blanusaOne_four_betti_disks {D X : TopCat.{0}} [ContractibleSpace D] [Module.Finite F₂ (H₁ X)]
    {I : Incidence blanusaOne} {P : Drawing I X} (M : FaceMap blanusaOne (Fin faces))
    (T : FaceDisks D P.edge (sideFace M)) (four : Module.finrank F₂ (H₁ X) = 4)
    (euler : Module.finrank F₂ (H₁ X) + faces = 11) :
    ∃ a b c : blanusaOne.Cycle, blanusaOne.Factor a.val ∧ blanusaOne.Factor b.val ∧
      blanusaOne.Factor c.val ∧ factorClass P a + factorClass P b = factorClass P c :=
  blanusaOne_disk_faces M T (by omega)

open FlowerSingular FlowerCells in
/-- The surface Euler equation alone turns the continuous-map rank obstruction
into the face bound. No face parametrizations are needed for this implication. -/
theorem flower_faces_of_euler {k : Nat} [NeZero k] (large : 5 ≤ k) (odd : k % 2 = 1)
    {X : TopCat.{0}} [Module.Finite F₂ (H₁ X)] (f : FlowerSingular.realization k ⟶ X)
    (sf : ∀ a b c : Space k, Factor a.val → Factor b.val → Factor c.val →
      flowerClass f a + flowerClass f b ≠ flowerClass f c)
    (euler : Module.finrank F₂ (H₁ X) + faces = 2*k+2) : faces ≤ 2 := by
  by_contra! many
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := flower_map_low_betti f large odd (by omega)
  exact sf a b c ha hb hc h

open FlowerSingular FlowerCells in
theorem flower_orientable_of_euler {k g faces : Nat} [NeZero k] (large : 5 ≤ k) (odd : k % 2 = 1)
    {X : TopCat.{0}} [Module.Finite F₂ (H₁ X)] (f : FlowerSingular.realization k ⟶ X)
    (sf : ∀ a b c : Space k, Factor a.val → Factor b.val → Factor c.val →
      flowerClass f a + flowerClass f b ≠ flowerClass f c)
    (nonemptyFaces : 0 < faces) (betti : Module.finrank F₂ (H₁ X) = 2*g)
    (euler : 2*g+faces = 2*k+2) : faces = 2 ∧ g = k := by
  have small := flower_faces_of_euler (faces := faces) large odd f sf (by rw [betti]; exact euler)
  omega

end HomologicalSnark.Singular
