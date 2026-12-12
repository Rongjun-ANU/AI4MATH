import HomologicalSnark.OrientedPolygons
import HomologicalSnark.DartBoundaries
import HomologicalSnark.RotationTable

/-! The orientable rotation census interpreted in the singular first homology
of the spaces obtained by gluing the recorded face polygons.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Singular.Rotation
open Presentation Rotations BinarySubspaces OrientedPolygons RotationCensus

noncomputable def scheme (w : Rotations.Rotation) {es} (len : es.length = 27) (h : w.Traces es) :
    Scheme 27 (Fin w.faces.length) := ⟨fun f => w.faces[f.val].length,positionEquiv w len h⟩

private theorem step_at {es bits} (ds : List Nat) (closed : closedFace es bits ds = true)
    (i : Fin ds.length) : nextDart es bits ds[i.val] = some ds[(finRotate ds.length i).val] := by
  cases ds with
  | nil => exact i.elim0
  | cons a ds =>
    simp only [closedFace,List.all_eq_true,beq_iff_eq] at closed
    have bound : i.val < ((a::ds).zip (ds++[a])).length := by simpa using i.isLt
    have pair := closed _ (List.getElem_mem bound)
    rw [List.getElem_zip] at pair
    apply pair.trans
    apply congrArg some
    obtain ⟨j,hj⟩ := i
    by_cases lt : j < ds.length
    · exact (List.getElem_append_left lt).trans
        (congrArg (fun t : Fin (ds.length+1) => (a::ds).get t) (finRotate_of_lt lt)).symm
    · have eq : j = ds.length := by simp only [List.length_cons] at hj; omega
      subst j
      have last : (ds++[a])[ds.length] = a := by simp
      exact last.trans (congrArg (fun t : Fin (ds.length+1) => (a::ds).get t) finRotate_last').symm

/-- Each polygon corner follows the checked vertex rotation, including the
corner that returns to the first dart in the face word. -/
theorem successor_follows_trace (w : Rotations.Rotation) {es} (len : es.length = 27)
    (h : w.Traces es) (s : Dart) :
    nextDart es w.bits (dartCode s) = some (dartCode (successor (scheme w len h) s)) := by
  let e := positionEquiv w len h
  obtain ⟨⟨f,j⟩,rfl⟩ := e.surjective s
  have step : successor (scheme w len h) (e ⟨f,j⟩) = e ⟨f,finRotate _ j⟩ := by
    simp [scheme,successor,e]
  rw [step]
  dsimp only [e]
  rw [code_at_position,code_at_position]
  exact step_at _ (h.2.2.2 _ (List.getElem_mem f.isLt)) j

private def endCheck {G : Presentation 27} (I : Incidence G) (es : Edges) (s : Dart) (b : Bits) :=
  (nextDart es b (dartCode s)).map (fun d => I.ends (dartOfCode d).1 (dartOfCode d).2) =
    some (I.ends s.1 (1 - s.2))

private theorem endCheck_all {G : Presentation 27} (I : Incidence G) (es : Edges)
    (len : es.length = 27) (s : Dart) (b : Bits)
    (pos : endCheck I es s 0) (neg : endCheck I es s (BitVec.allOnes 17)) : endCheck I es s b := by
  let d := dartCode s
  have hd : d < 2*es.length := by
    rw [len]; dsimp [d,dartCode]; have := s.1.isLt; have := s.2.isLt; omega
  have he : d/2 < es.length := by omega
  let e := es[d/2]
  have me : (moves es)[d]? =
      some ⟨target e d,nextDart es 0 d,nextDart es (BitVec.allOnes 17) d⟩ := by simp [moves,hd,e,he]
  have step := (advance_correct es b hd).symm
  simp only [advance,me,bind,Option.bind] at step
  unfold endCheck at *
  change (nextDart es b d).map _ = _
  rw [step]
  split <;> assumption

private theorem consecutive {G : Presentation 27} (I : Incidence G) (es : Edges)
    (len : es.length = 27)
    (ends : ∀ s, endCheck I es s 0 ∧ endCheck I es s (BitVec.allOnes 17))
    (w : Rotations.Rotation) (h : w.Traces es) (s : Dart) :
    I.ends (successor (scheme w len h) s).1 (successor (scheme w len h) s).2 =
      I.ends s.1 (1 - s.2) := by
  have eq := endCheck_all I es len s w.bits (ends s).1 (ends s).2
  unfold endCheck at eq
  simpa only [successor_follows_trace w len h s,Option.map_some,decode_code,Option.some.injEq] using eq

/-- Consecutive sides meet at the prescribed vertex of the labelled graph. -/
theorem first_corners (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 7 9)) (s : Dart) :
    firstIncidence.ends (successor (scheme w rfl h) s).1 (successor (scheme w rfl h) s).2 =
      firstIncidence.ends s.1 (1 - s.2) :=
  consecutive _ _ rfl (by unfold endCheck; decide +kernel) w h s

theorem second_corners (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 2 3)) (s : Dart) :
    secondIncidence.ends (successor (scheme w rfl h) s).1 (successor (scheme w rfl h) s).2 =
      secondIncidence.ends s.1 (1 - s.2) :=
  consecutive _ _ rfl (by unfold endCheck; decide +kernel) w h s

def SumFree {G : Presentation 27} (I : Incidence G) (w : Rotations.Rotation) {es}
    (len : es.length = 27) (h : w.Traces es) : Prop :=
  let P := drawing I (scheme w len h)
  ∀ a b c : G.Cycle, G.Factor a.val → G.Factor b.val → G.Factor c.val →
    factorClass P a + factorClass P b ≠ factorClass P c

/-- This equivalence uses the actual singular graph-class map for every
verified trace. It requires no assumption about the homology of the target. -/
theorem sum_free_iff {G : Presentation 27} (I : Incidence G) (w : Rotations.Rotation)
    {es} (len : es.length = 27) (h : w.Traces es) :
    SumFree I w len h ↔ SumFreeClasses G w.boundaries := by
  let P := drawing I (scheme w len h)
  have trivial (z : G.Cycle) : factorClass P z = 0 ↔ z.val ∈ sums w.boundaries :=
    (kernel_iff_cut I (scheme w len h) z).trans (boundary_span_iff_cut w len h z.val).symm
  have eq (a b c : G.Cycle) : factorClass P a + factorClass P b = factorClass P c ↔
      boundaryClass w.boundaries (cycleSum a b) = boundaryClass w.boundaries c := by
    have t := trivial (cycleSum (cycleSum a b) c)
    rw [factorClass_add,factorClass_add] at t
    constructor
    · intro same
      exact Quotient.sound (s := boundarySetoid G w.boundaries) (t.mp (same ▸ add_self_mod_two _))
    · intro same
      have zero := t.mpr (Quotient.exact (s := boundarySetoid G w.boundaries) same)
      exact (eq_neg_of_add_eq_zero_left zero).trans (neg_eq_of_add_eq_zero_left (add_self_mod_two _))
  exact ⟨fun sf a b c ha hb hc eqc => sf a b c ha hb hc ((eq a b c).mpr eqc),
    fun sf a b c ha hb hc eqc => sf a b c ha hb hc ((eq a b c).mp eqc)⟩

/-- The two explicit drawings are witnesses even without the native census. -/
theorem first_sum_free : SumFree firstIncidence first rfl first_rotation.1 :=
  (sum_free_iff firstIncidence first rfl first_rotation.1).mpr
    ((rotation_sum_free_iff _ _).mpr first_rotation.2.2)

theorem second_sum_free : SumFree secondIncidence second rfl second_rotation.1 :=
  (sum_free_iff secondIncidence second rfl second_rotation.1).mpr
    ((rotation_sum_free_iff _ _).mpr second_rotation.2.2)

/-- Existence at a prescribed face count tests the graph classes in singular homology. -/
def SupportsFaces {G : Presentation 27} (I : Incidence G) (es : Edges) (len : es.length = 27)
    (valid : ∀ b : Bits, (trace (moves es) b).Traces es) (f : Nat) : Prop :=
  ∃ b : Bits, (trace (moves es) b).faces.length = f ∧ SumFree I _ len (valid b)

theorem supports_faces_iff {G : Presentation 27} (I : Incidence G) (es : Edges) (len : es.length = 27)
    (valid : ∀ b : Bits, (trace (moves es) b).Traces es) (f : Nat) :
    SupportsFaces I es len valid f ↔ Supports es G f := by
  simp only [SupportsFaces,Supports,sum_free_iff]

noncomputable def successAt {G : Presentation 27} (I : Incidence G) (es : Edges) (len : es.length = 27)
    (valid : ∀ b : Bits, (trace (moves es) b).Traces es) (faces i : Nat) : Bool := by
  classical
  let b := BitVec.ofNat 17 i
  let w := trace (moves es) b
  exact decide (w.faces.length = faces ∧ SumFree I w len (valid b))

theorem singular_census_row {G : Presentation 27} (I : Incidence G) (es : Edges) (len : es.length = 27)
    (valid : ∀ b : Bits, (trace (moves es) b).Traces es) (fs : List (BitVec 27))
    (exactFs : ∀ z, z ∈ fs ↔ G.Factor z) (f : Nat) (lt : f < 10) :
    (census es fs).rows[f]? = some ((assignments 17).countP (atFaces (moves es) f),
      (assignments 17).countP (successAt I es len valid f)) := by
  have check : favourable (moves es) (forbidden fs) f = successAt I es len valid f := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [favourable,atFaces,successAt,Bool.and_eq_true,decide_eq_true_eq,
      good_exact exactFs,sum_free_iff,rotation_sum_free_iff]
  rw [← check]
  exact census_row es fs f lt

end HomologicalSnark.Singular.Rotation
