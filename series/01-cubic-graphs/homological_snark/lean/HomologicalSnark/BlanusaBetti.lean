import HomologicalSnark.BlanusaFaces
import HomologicalSnark.BlanusaCoordinates

/-! Face counts forced by a four-bit cellular homology target.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.BlanusaFaces
open Presentation SevenFaces
open FlowerCells.Cellular (cut Triangle SameSide)

/-- Identifying face labels preserves both corners and the dual paths.
An obstruction after identification is therefore already an obstruction before it. -/
def FaceMap.relabel {G : Presentation m} (M : FaceMap G F) (p : F → F')
    (onto : ∀ y, ∃ x, p x = y) : FaceMap G F' where
  side e := (p (M.side e).1,p (M.side e).2)
  corner s hs := by
    obtain ⟨a,b,c,h,j,k⟩ := M.corner s hs
    have send {e : F × F} {u v} (h : SameSide e (u,v)) :
        SameSide (p e.1,p e.2) (p u,p v) := by rcases h with rfl|rfl <;> simp [SameSide]
    exact ⟨p a,p b,p c,send h,send j,send k⟩
  connected a b := by
    obtain ⟨i,rfl⟩ := onto a
    obtain ⟨j,rfl⟩ := onto b
    have path := M.connected i j
    induction path with
    | refl => exact .refl _
    | step e => exact .step e
    | symm _ ih => exact .symm ih
    | trans _ _ ih jh => exact .trans ih jh

private theorem relabel_boundary {G : Presentation m} (M : FaceMap G F) (p : F → F')
    (onto : ∀ y, ∃ x, p x = y) (u : F' → Bool) :
    (M.relabel p onto).boundary u = M.boundary (u ∘ p) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin m := ⟨j,hj⟩
  simp only [show j = i.val from rfl,boundary_bit]; rfl

theorem first_many_faces_not_sum_free (M : FaceMap blanusaOne (Fin f)) (many : 7 ≤ f) :
    ¬ SumFree M := by
  let p (i : Fin f) : Fin 7 := Fin.ofNat 7 i.val
  have onto (j : Fin 7) : ∃ i, p i = j := ⟨⟨j.val,by have := j.isLt; omega⟩,
    Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
  obtain ⟨u,bad⟩ := seven_face_obstruction (M.relabel p onto)
  rw [relabel_boundary] at bad
  exact boundary_obstructs M bad

private def bitsFive (v : Fin 5 → Bool) : BitVec 5 :=
  (BitVec.ofBoolListLE (List.ofFn v)).cast (by simp)

private theorem bit_five (v : Fin 5 → Bool) (i : Fin 5) : (bitsFive v).getLsbD i.val = v i := by
  simp only [bitsFive,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

private def coefficient (w : BitVec 5) (i : Fin f) := if i.val = 0 then false else w.getLsbD (i.val-1)

/-- For at most six faces, fix the coefficient of face zero to zero. Complementary
choices define the same boundary, leaving at most five independent coefficients. -/
private theorem five_coefficients (M : FaceMap blanusaOne (Fin f)) (small : f ≤ 6) (u : Fin f → Bool) :
    ∃ w : BitVec 5, M.boundary (coefficient w) = M.boundary u := by
  have pos : 0 < f := Nat.lt_of_le_of_lt (Nat.zero_le _) (M.side 0).1.isLt
  let root : Fin f := ⟨0,pos⟩
  let v (j : Fin 5) := if h : j.val+1 < f then u ⟨j.val+1,h⟩ ^^ u root else false
  refine ⟨bitsFive v,?_⟩
  have coeff (i : Fin f) : coefficient (bitsFive v) i = (u i ^^ u root) := by
    by_cases eq : i.val = 0
    · have same : i = root := Fin.ext eq
      rw [same]
      simp [coefficient,root]
    · let j : Fin 5 := ⟨i.val-1,by have := i.isLt; omega⟩
      have succ : j.val+1 = i.val := by dsimp [j]; omega
      have within : j.val+1 < f := succ ▸ i.isLt
      simp only [coefficient,ite_eq_right eq,show i.val-1 = j.val from rfl,bit_five,v,dite_eq_left within]
      rw [show (⟨j.val+1,within⟩ : Fin f) = i from Fin.ext succ]
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  let i : Fin 27 := ⟨n,hn⟩
  simp only [show n = i.val from rfl,boundary_bit,cut,coeff]
  cases u (M.side i).1 <;> cases u (M.side i).2 <;> cases u root <;> rfl

private def sample := (0x98c : Mask) :: (vectors 9).map BlanusaCensus.first.embed

private theorem vectors_nodup (n : Nat) : (vectors n).Nodup := by
  have enum : vectors n = (List.finRange (2^n)).map BitVec.ofFin := by
    simp [vectors,List.finRange,List.map_ofFn,Function.comp_def]
  rw [enum]
  exact List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne eq => ne (congrArg BitVec.toFin eq))

private theorem sample_checked : sample.Nodup ∧ sample.length = 513 ∧ ∀ x ∈ sample, blanusaOne.IsCycle x := by
  have coords := BlanusaCensus.first_coordinates
  have oddOutside : ((vectors 9).all fun v => BlanusaCensus.first.embed v != 0x98c) = true := by decide +kernel
  refine ⟨List.nodup_cons.mpr ⟨?_,List.pairwise_map.mpr ((vectors_nodup 9).imp (fun ne eq => ne (coords.injective eq)))⟩,
    by simp only [sample,List.length_cons,List.length_map,vectors,List.length_ofFn],?_⟩
  · intro h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
    exact (bne_iff_ne.mp (List.all_eq_true.mp oddOutside v hv)) eq
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · unfold IsCycle; decide
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      have lift {z} (sp : FactorSpan blanusaOne z) : blanusaOne.IsCycle z := by
        induction sp with
        | zero => exact blanusaOne.zero_isCycle
        | factor h => exact h.isCycle
        | add _ _ ih jh => exact xor_isCycle ih jh
      exact lift ((coords.span_eq _).mpr ⟨v,rfl⟩)

/-- With a four-bit homology target, six faces would give at most 16 times 32 graph
cycles. The factor span and one odd cycle already give 513 distinct cycles. -/
theorem first_betti_four_faces (M : FaceMap blanusaOne (Fin f)) (basis : HomologyBasis M 4) :
    7 ≤ f := by
  classical
  apply Nat.le_of_not_gt
  intro small
  let value (x : blanusaOne.Cycle) := basis.coordinates (faceClass M x)
  let rep (h : BitVec 4) : blanusaOne.Cycle :=
    if ex : ∃ x, value x = h then ex.choose else ⟨0,blanusaOne.zero_isCycle⟩
  have same (x : blanusaOne.Cycle) : value (rep (value x)) = value x := by
    have ex : ∃ y, value y = value x := ⟨x,rfl⟩
    simpa only [rep,dite_eq_left ex] using ex.choose_spec
  let row (h : BitVec 4) := (vectors 5).map fun w => (rep h).val ^^^ M.boundary (coefficient w)
  let all := (vectors 4).flatMap row
  have sub : sample ⊆ all := by
    intro t ht
    let x : blanusaOne.Cycle := ⟨t,sample_checked.2.2 t ht⟩
    have eq := basis.injective _ _ (same x)
    obtain ⟨u,hu⟩ := (Quotient.exact (s := faceSetoid M) eq)
    obtain ⟨w,hw⟩ := five_coefficients M (by omega) u
    refine List.mem_flatMap.mpr ⟨value x,mem_vectors _,List.mem_map.mpr ⟨w,mem_vectors _,?_⟩⟩
    rw [hw,← hu,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  have count (l : List (BitVec 4)) : (l.flatMap row).length = l.length*32 := by
    induction l with
    | nil => rfl
    | cons h hs ih =>
      simp only [List.flatMap_cons,List.length_append,row,List.length_map,ih,List.length_cons]
      have len : (vectors 5).length = 32 := by decide
      omega
  have large := sample_checked.1.length_le_of_subset sub
  have total : all.length = 512 := by
    change ((vectors 4).flatMap row).length = 512
    rw [count]; decide
  rw [sample_checked.2.1,total] at large
  omega

private theorem numbered_four_bits (M : FaceMap blanusaOne (Fin f)) (basis : HomologyBasis M 4) :
    ¬ SumFree M := first_many_faces_not_sum_free M (first_betti_four_faces M basis)

private theorem distinct_enumeration (xs : List F) :
    ∃ ys : List F, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp,fun _ => Iff.rfl⟩
  | cons a xs ih =>
    obtain ⟨ys,nd,mem⟩ := ih
    by_cases h : a ∈ ys
    · refine ⟨ys,nd,fun x => ⟨fun hx => List.mem_cons_of_mem _ ((mem x).mp hx),?_⟩⟩
      intro hx
      rcases List.mem_cons.mp hx with rfl|tail
      · exact h
      · exact (mem x).mpr tail
    · exact ⟨a::ys,List.nodup_cons.mpr ⟨h,nd⟩,fun x => by simp only [List.mem_cons,mem]⟩

/-- The two edge sides and dual connectedness enumerate every face, even when the
face type was supplied without a cardinality or a numbering. -/
private theorem face_numbers (M : FaceMap blanusaOne F) :
    ∃ n, ∃ p : F → Fin n, ∃ q : Fin n → F, (∀ x, q (p x) = x) ∧ ∀ i, p (q i) = i := by
  classical
  let sides := (List.finRange 27).flatMap fun e => [(M.side e).1,(M.side e).2]
  have ends (e : Fin 27) : (M.side e).1 ∈ sides ∧ (M.side e).2 ∈ sides :=
    ⟨List.mem_flatMap.mpr ⟨e,List.mem_finRange _,by simp⟩,List.mem_flatMap.mpr ⟨e,List.mem_finRange _,by simp⟩⟩
  have along {a b} (path : DualPath M.side a b) : a ∈ sides ↔ b ∈ sides := by
    induction path with
    | refl => rfl
    | step e => exact ⟨fun _ => (ends e).2,fun _ => (ends e).1⟩
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  obtain ⟨ys,nd,mem⟩ := distinct_enumeration sides
  have bound (x : F) : ys.idxOf x < ys.length :=
    List.idxOf_lt_length_of_mem ((mem x).mpr ((along (M.connected (M.side 0).1 x)).mp (ends 0).1))
  exact ⟨ys.length,fun x => ⟨ys.idxOf x,bound x⟩,fun j => ys[j.val],fun x => List.getElem_idxOf (bound x),
    fun i => Fin.ext (nd.idxOf_getElem i.val i.isLt)⟩

theorem first_betti_four_not_sum_free (M : FaceMap blanusaOne F) (basis : HomologyBasis M 4) :
    ¬ SumFree M := by
  obtain ⟨n,p,q,left,right⟩ := face_numbers M
  let onto (j : Fin n) : ∃ x, p x = j := ⟨q j,right j⟩
  let N := M.relabel p onto
  have rel (a b : blanusaOne.Cycle) : (faceSetoid N).r a b ↔ (faceSetoid M).r a b := by
    constructor
    · rintro ⟨u,h⟩; exact ⟨u ∘ p,h.trans (relabel_boundary M p onto u)⟩
    · rintro ⟨u,h⟩
      refine ⟨u ∘ q,?_⟩
      rw [show N = M.relabel p onto from rfl,relabel_boundary M]
      simpa only [Function.comp_def,left] using h
  let transfer : Quotient (faceSetoid N) → Quotient (faceSetoid M) :=
    Quotient.lift (faceClass M) (fun a b h => Quotient.sound (s := faceSetoid M) ((rel a b).mp h))
  let numbered : HomologyBasis N 4 := {
    coordinates := fun x => basis.coordinates (transfer x)
    injective := fun a b => Quotient.inductionOn₂ a b fun x y eq =>
      Quotient.sound (s := faceSetoid N) ((rel x y).mpr
        (Quotient.exact (s := faceSetoid M) (basis.injective _ _ eq)))
    add := basis.add }
  intro sf
  exact numbered_four_bits N numbered (fun a b c ha hb hc eq => sf a b c ha hb hc (congrArg transfer eq))

end HomologicalSnark.BlanusaFaces
