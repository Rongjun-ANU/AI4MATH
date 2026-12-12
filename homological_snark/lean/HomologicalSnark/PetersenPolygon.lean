import HomologicalSnark.PetersenCensus
import HomologicalSnark.TraceBoundaries
import HomologicalSnark.RotationAmbient

/-! The actual Petersen polygon quotient for each of the 512 normalized
rotations. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory Set
noncomputable section
namespace HomologicalSnark.PetersenCensus
open Rotations (closedFace nextDart)
open TraceBoundaries (Dart dartCode dartOfCode decode_code positionEquiv code_at_position
  boundary_span_iff_cut)
open Presentation BinarySubspaces Singular Singular.OrientedPolygons
open RotationCensus (moves target advance reversed advance_correct)

abbrev Flag := Dart 15
abbrev Vertex := Fin 10

private def endPoint (e : Fin 15) (i : Fin 2) : Vertex :=
  let p := petersenEdges[e.val]!
  Fin.ofNat 10 (if i = 0 then p.1 else p.2)

set_option maxRecDepth 12000 in
def graph : EdgeIncidence petersen where
  ends := endPoint
  distinct := by decide +kernel
  flags := by decide +kernel

def scheme (w : Rotations.Rotation) {es} (len : es.length = 15) (h : w.Traces es) :
    Scheme 15 (Fin w.faces.length) := ⟨fun f => w.faces[f.val].length,positionEquiv w len h⟩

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
theorem successor_follows (w : Rotations.Rotation) {es} (len : es.length = 15)
    (h : w.Traces es) (s : Flag) :
    nextDart es w.bits (dartCode s) = some (dartCode (successor (scheme w len h) s)) := by
  let e := positionEquiv w len h
  obtain ⟨⟨f,j⟩,rfl⟩ := e.surjective s
  have step : successor (scheme w len h) (e ⟨f,j⟩) = e ⟨f,finRotate _ j⟩ := by
    simp [scheme,successor,e]
  rw [step]
  dsimp only [e]
  rw [code_at_position,code_at_position]
  exact step_at _ (h.2.2.2 _ (List.getElem_mem f.isLt)) j

def SumFree {G : Presentation 15} (J : Incidence G) (w : Rotations.Rotation) {es}
    (len : es.length = 15) (h : w.Traces es) : Prop :=
  let P := drawing J (scheme w len h)
  ∀ a b c : G.Cycle, G.Factor a.val → G.Factor b.val → G.Factor c.val →
    factorClass P a + factorClass P b ≠ factorClass P c

/-- This equivalence uses the actual singular graph-class map for every
verified trace. It requires no assumption about the homology of the target. -/
theorem sum_free_iff {G : Presentation 15} (J : Incidence G) (w : Rotations.Rotation)
    {es} (len : es.length = 15) (h : w.Traces es) :
    SumFree J w len h ↔ SumFreeClasses G (boundaries w) := by
  let P := drawing J (scheme w len h)
  have trivial (z : G.Cycle) : factorClass P z = 0 ↔ z.val ∈ sums (boundaries w) :=
    (kernel_iff_cut J (scheme w len h) z).trans (boundary_span_iff_cut w len h z.val).symm
  have eq (a b c : G.Cycle) : factorClass P a + factorClass P b = factorClass P c ↔
      boundaryClass (boundaries w) (cycleSum a b) = boundaryClass (boundaries w) c := by
    have t := trivial (cycleSum (cycleSum a b) c)
    rw [factorClass_add,factorClass_add] at t
    constructor
    · intro same
      exact Quotient.sound (s := boundarySetoid G (boundaries w)) (t.mp (same ▸ add_self_mod_two _))
    · intro same
      have zero := t.mpr (Quotient.exact (s := boundarySetoid G (boundaries w)) same)
      exact (eq_neg_of_add_eq_zero_left zero).trans (neg_eq_of_add_eq_zero_left (add_self_mod_two _))
  exact ⟨fun sf a b c ha hb hc eqc => sf a b c ha hb hc ((eq a b c).mpr eqc),
    fun sf a b c ha hb hc eqc => sf a b c ha hb hc ((eq a b c).mp eqc)⟩

def polygons (w : Rotations.Rotation) (h : w.Traces petersenEdges) := scheme w rfl h

theorem polygons_pos (w : Rotations.Rotation) (h : w.Traces petersenEdges)
    (f : Fin w.faces.length) : 0 < (polygons w h).length f := by
  have step := h.2.2.2 _ (List.getElem_mem f.isLt)
  change 0 < w.faces[f.val].length
  cases eq : w.faces[f.val] with
  | nil => rw [eq] at step; contradiction
  | cons a xs => exact Nat.zero_lt_succ _

private def port (v : Vertex) (back : Bool) (i : Fin 3) : Flag :=
  let j := if back then (![0,2,1] : Fin 3 → Nat) i else i.val
  dartOfCode (Rotations.atVertex petersenEdges v.val)[j]!

private def testPort (v : Vertex) (b : Bool) :=
  (∀ i, Fan.start endPoint (port v b i) = v) ∧
  (∀ i j, port v b i = port v b j → i = j) ∧
  (∀ s : Flag, Fan.start endPoint s = v → ∃ i, port v b i = s) ∧
  ∀ i, let d := dartCode (Fan.rev (port v b i))
       target petersenEdges[d/2]! d = v.val ∧
       (if b then nextDart petersenEdges (BitVec.allOnes 17) d else nextDart petersenEdges 0 d) =
         some (dartCode (port v b (finRotate 3 i)))

private instance (v b) : Decidable (testPort v b) := by
  unfold testPort
  dsimp only
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem checked_ports : ∀ v b, (v = 0 → b = false) → testPort v b := by decide +kernel

theorem stars (w : Rotations.Rotation) (h : w.Traces petersenEdges) (v : Vertex) :
    Nonempty (Fan.Star graph.ends (polygons w h) v) := by
  let b := reversed w.bits v.val
  obtain ⟨begins,unique,covers,turn⟩ := checked_ports v b (fun eq => by simp [b,reversed,eq])
  refine ⟨⟨port v b,begins,fun _ _ => unique _ _,covers,?_⟩⟩
  intro i
  let s := Fan.rev (port v b i)
  let d := dartCode s
  have small : d < 2 * petersenEdges.length := by
    change 2 * s.1.val + s.2.val < 2 * 15
    have := s.1.isLt; have := s.2.isLt; omega
  have bound : d / 2 < petersenEdges.length := by omega
  have entry : (moves petersenEdges)[d]? =
      some ⟨target petersenEdges[d/2]! d,nextDart petersenEdges 0 d,
        nextDart petersenEdges (BitVec.allOnes 17) d⟩ := by simp [moves,small]
  have loc : target petersenEdges[d/2]! d = v.val := (turn i).1
  have eq : some (dartCode (successor (polygons w h) s)) =
      some (dartCode (port v b (finRotate 3 i))) := by
    have step : nextDart petersenEdges w.bits d = some (dartCode (successor (polygons w h) s)) :=
      successor_follows w (show petersenEdges.length = 15 from rfl) h s
    rw [← step,← advance_correct petersenEdges w.bits small]
    simp only [advance,entry,bind,Option.bind,loc]
    exact (turn i).2
  have q := congrArg (dartOfCode (m := 15)) (Option.some.inj eq)
  simpa only [decode_code] using q

theorem corners (w : Rotations.Rotation) (h : w.Traces petersenEdges) :
    Fan.Corners graph.ends (polygons w h) := by
  intro s
  let v := Fan.start graph.ends (Fan.rev s)
  obtain ⟨a⟩ := stars w h v
  obtain ⟨i,hi⟩ := a.covers (Fan.rev s) rfl
  have t := a.turn i
  rw [hi,Fan.rev_rev] at t
  rw [t]
  have same : Fan.rev s = (s.1,1 - s.2) := by
    obtain ⟨e,j⟩ := s
    fin_cases j <;> rfl
  have eq := a.begins (finRotate 3 i)
  unfold v at eq
  exact eq.trans (congrArg (Fan.start graph.ends) same)

theorem graph_connected : Fan.ConnectedEdges graph.ends := by
  have step : ∀ v : Vertex, v ≠ 0 → ∃ (e : Fin 15) (i : Fin 2),
      endPoint e i = v ∧ endPoint e (1 - i) < v := by decide +kernel
  change Fan.ConnectedEdges endPoint
  intro A c along
  have all (v : Vertex) : c v = c 0 := by
    induction v using (measure Fin.val).wf.induction with
    | h v ih =>
      by_cases eq : v = 0
      · rw [eq]
      obtain ⟨e,i,hi,lt⟩ := step v eq
      have same : c (endPoint e i) = c (endPoint e (1 - i)) := by
        fin_cases i
        · exact along e
        · exact (along e).symm
      exact (congrArg c hi.symm).trans (same.trans (ih _ lt))
  exact fun a b => (all a).trans (all b).symm

theorem embedding (w : Rotations.Rotation) (h : w.Traces petersenEdges) :
    Fan.Realization graph.ends (polygons w h) :=
  Fan.realization endPoint _ graph_connected (corners w h) (polygons_pos w h)

@[instance_reducible] def charts (w : Rotations.Rotation) (h : w.Traces petersenEdges) :
    ChartedSpace EmbeddingFaces.Plane (Fan.surface graph.ends (polygons w h)) :=
  Fan.charted (Edmonds.loopless graph) (corners w h) (polygons_pos w h) (stars w h)

theorem ambient (w : Rotations.Rotation) (h : w.Traces petersenEdges) :
    let X := Fan.surface graph.ends (polygons w h)
    let g := Fan.embedGraph graph.ends (polygons w h)
    Module.Finite F₂ (H₁ X) ∧ Nat.card (EmbeddingFaces.Face (range g)) = w.faces.length ∧
      Module.finrank F₂ (H₁ X) + w.faces.length = 7 := by
  let R := embedding w h
  let := R.compactSpace
  let := R.connectedSpace
  let := R.t2Space
  let := charts w h
  let g := Fan.embedGraph graph.ends (polygons w h)
  have count : Nat.card (EmbeddingFaces.Face (range g)) = w.faces.length :=
    (Nat.card_congr R.faces.some.symm).trans (Nat.card_fin _)
  obtain ⟨_,fin,_,_,_,eq⟩ := cellular_embedding (Edmonds.loopless graph) g R.embedding.isEmbedding.injective
    (fun t => (R.disks t).some)
  simp only [Fintype.card_fin,show petersen.stars.length = 10 from rfl,count] at eq
  change Module.finrank F₂ (H₁ (Fan.surface graph.ends (polygons w h))) + 10 +
    w.faces.length = 15 + 2 at eq
  exact ⟨fin,count,by omega⟩

end HomologicalSnark.PetersenCensus
end
