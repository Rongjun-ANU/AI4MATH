import HomologicalSnark.OrientedPolygons
import HomologicalSnark.SurfaceComparison

/-! The size of the graph-cycle image in singular homology of an oriented
polygon gluing. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Singular.OrientedPolygons
open Presentation BlanusaFaces DualWalks

variable {F : Type}
variable {G : Presentation m} (I : Incidence G) (S : Scheme m F) (M : FaceMap G F)
variable (sides : ∀ e, M.side e = (label S (e,0),label S (e,1)))

include sides in
theorem singular_eq_iff_face_rel [Fintype F] [DecidableEq F] (a b : G.Cycle) :
    factorClass (drawing I S) a = factorClass (drawing I S) b ↔ (faceSetoid M).r a b := by
  let c := factorClass (drawing I S)
  have add : c a = c b ↔ c (cycleSum a b) = 0 := by
    rw [show c (cycleSum a b) = c a + c b from factorClass_add ..]
    constructor
    · intro h; rw [h,add_self_mod_two]
    · intro h
      calc c a = c a + (c b + c b) := by rw [add_self_mod_two,add_zero]
           _ = c b := by rw [← add_assoc,h,zero_add]
  rw [add,kernel_iff_cut]
  change (∃ u : F → Bool, ∀ e : Fin m, (a.val ^^^ b.val).getLsbD e.val =
      (u (label S (e,0)) ^^ u (label S (e,1)))) ↔ ∃ u : F → Bool, a.val ^^^ b.val = M.boundary u
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,BitVec.eq_of_getLsbD_eq fun j hj => ?_⟩
    let e : Fin m := ⟨j,hj⟩
    change _ = (M.boundary u).getLsbD e.val
    rw [boundary_bit,FlowerCells.Cellular.cut,sides]
    exact hu e
  · rintro ⟨u,hu⟩
    exact ⟨u,fun e => by rw [hu,boundary_bit,FlowerCells.Cellular.cut,sides]⟩

include sides in
/-- Quotienting graph cycles by the faces gives exactly their image in
singular homology. Equality of classes is witnessed by a set of faces. -/
noncomputable def faceQuotientEquivImage [Fintype F] [DecidableEq F] :
    Quotient (faceSetoid M) ≃ Set.range (factorClass (drawing I S)) := by
  let value := factorClass (drawing I S)
  let lift : Quotient (faceSetoid M) → Set.range value :=
    Quotient.lift (fun x => ⟨value x,x,rfl⟩) (fun a b h =>
      Subtype.ext ((singular_eq_iff_face_rel I S M sides a b).mpr h))
  apply Equiv.ofBijective lift
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
        intro eq
        exact Quotient.sound ((singular_eq_iff_face_rel I S M sides a b).mp (congrArg Subtype.val eq))
  · rintro ⟨_,a,rfl⟩
    exact ⟨Quotient.mk _ a,rfl⟩

/-- With n+1 faces, the graph cycles of either Blanuša graph represent
exactly 2^(10-n) distinct singular classes in the oriented gluing. -/
theorem blanusa_singular_image_card {G : Presentation 27} (which : G = blanusaOne ∨ G = blanusaTwo)
    (I : Incidence G) (S : Scheme 27 (Fin (n+1))) (M : FaceMap G (Fin (n+1)))
    (sides : ∀ e, M.side e = (label S (e,0),label S (e,1))) :
    n ≤ 10 ∧ Nat.card (Set.range (factorClass (drawing I S))) = 2^(10-n) :=
  ⟨(blanusa_cellular_card which I M).1,(Nat.card_congr (faceQuotientEquivImage I S M sides)).symm.trans
    (blanusa_cellular_card which I M).2⟩

end HomologicalSnark.Singular.OrientedPolygons
