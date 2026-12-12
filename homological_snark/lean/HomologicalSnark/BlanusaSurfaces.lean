import HomologicalSnark.BlanusaBetti

/-! Facial sectors of cubic signed rotation systems on the two Blanusa graphs.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.BlanusaSurfaces
open BlanusaFaces
open FlowerCells.Cellular (Side SameSide Triangle)

abbrev Vertex := Fin 18
abbrev Edge := Fin 27
/-- A sector is one of the three corners of a vertex disk. -/
abbrev Sector := Vertex × Fin 3

structure GraphData where
  G : Presentation 27
  edges : List (Nat × Nat)
  paths : Array (List Edge)

private def star (D : GraphData) (v : Vertex) := D.G.stars[v.val]!
private def incident (D : GraphData) (t : Sector) : Edge :=
  let s := star D t.1
  if t.2 = 0 then s.1 else if t.2 = 1 then s.2.1 else s.2.2

private def endpoint (D : GraphData) (v : Vertex) (e : Edge) : Sector :=
  let s := star D v
  (v,if s.1 = e then 0 else if s.2.1 = e then 1 else 2)

private def ends (D : GraphData) (e : Edge) : Sector × Sector :=
  let (u,v) := D.edges[e.val]!
  (endpoint D (Fin.ofNat 18 u) e,endpoint D (Fin.ofNat 18 v) e)

private def step (D : GraphData) (v : Vertex) (e : Edge) : Vertex :=
  let uv := ends D e
  if v = uv.1.1 then uv.2.1 else if v = uv.2.1 then uv.1.1 else v

private def follow (D : GraphData) (v : Vertex) (es : List Edge) := es.foldl (step D) v

structure Correct (D : GraphData) : Prop where
  sizes : D.G.stars.length = 18 ∧ D.edges.length = 27
  incidence : ∀ e, incident D (ends D e).1 = e ∧ incident D (ends D e).2 = e ∧
    (ends D e).1.1 ≠ (ends D e).2.1
  slot : ∀ v i, let t := (v,i); let e := incident D t; (ends D e).1 = t ∨ (ends D e).2 = t
  stars : ∀ s ∈ D.G.stars, ∃ v : Vertex, star D v = s
  path : ∀ v : Vertex, follow D 0 D.paths[v.val]! = v

def first : GraphData := ⟨blanusaOne,blanusaEdges 7 9,#[
  [],[3,2,1,0],[3,2,1],[3,2],[3],[8],[3,12,5],[8,4],[8,7],[3,12],[8,4,25],
  [23,14],[23],[23,14,21,19],[3,12,26],[23,22,16],[23,14,21],[23,22]]⟩
def second : GraphData := ⟨blanusaTwo,blanusaEdges 2 3,#[
  [],[2,12,5,9],[8,3,10],[2,1],[2],[8],[2,12,5],[8,3],[8,7],[2,12],[23,14,13],
  [23,14],[23],[23,14,21,19],[2,1,26],[23,22,16],[23,14,21],[23,22]]⟩

theorem first_checked : Correct first := by constructor <;> decide +kernel
theorem second_checked : Correct second := by constructor <;> decide +kernel

private def next (t : Sector) : Sector := (t.1,if t.2 = 0 then 1 else if t.2 = 1 then 2 else 0)

/-- The sign of an edge pairs its two incident sectors at the two vertex disks.
Taking the quotient by these identifications gives exactly the face labels used below. -/
inductive Glue (D : GraphData) (twist : Edge → Bool) : Sector → Sector → Prop
  | first (e : Edge) : Glue D twist (ends D e).1
      (if twist e then next (ends D e).2 else (ends D e).2)
  | second (e : Edge) : Glue D twist (next (ends D e).1)
      (if twist e then (ends D e).2 else next (ends D e).2)

abbrev Face (D : GraphData) (twist : Edge → Bool) := Quot (Glue D twist)
private def label (D : GraphData) (twist : Edge → Bool) (t : Sector) : Face D twist :=
  Quot.mk _ t
private def pair (D : GraphData) (twist : Edge → Bool) (t : Sector) : Side (Face D twist) :=
  (label D twist t,label D twist (next t))
private def side (D : GraphData) (twist : Edge → Bool) (e : Edge) := pair D twist (ends D e).1

private theorem other_end (D : GraphData) (twist : Edge → Bool) (e : Edge) :
    SameSide (side D twist e) (pair D twist (ends D e).2) := by
  have a := Quot.sound (Glue.first (D := D) (twist := twist) e)
  have b := Quot.sound (Glue.second (D := D) (twist := twist) e)
  cases s : twist e <;> simp only [s,Bool.false_eq_true,ite_false,ite_true] at a b
  · exact .inl (Prod.ext a b)
  · exact .inr (Prod.ext a b)

private theorem at_slot {D : GraphData} (correct : Correct D) (twist : Edge → Bool) (t : Sector) :
    SameSide (side D twist (incident D t)) (pair D twist t) := by
  rcases correct.slot t.1 t.2 with a|b
  · exact .inl (congrArg (pair D twist) a)
  · have eq : (ends D (incident D t)).2 = t := b
    have h := other_end D twist (incident D t)
    rwa [eq] at h

private theorem corner_step {D : GraphData} (correct : Correct D) (twist : Edge → Bool) (t : Sector) :
    DualPath (side D twist) (label D twist t) (label D twist (next t)) := by
  have edge := DualPath.step (side := side D twist) (incident D t)
  rcases at_slot correct twist t with h|h <;> rw [h] at edge
  · exact edge
  · exact .symm edge

private theorem within_vertex {D : GraphData} (correct : Correct D) (twist : Edge → Bool)
    (v : Vertex) (i : Fin 3) : DualPath (side D twist) (label D twist (v,0)) (label D twist (v,i)) := by
  have cases3 : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  rcases cases3 i with rfl|rfl|rfl
  · exact .refl _
  · exact corner_step correct twist (v,0)
  · exact .symm (corner_step correct twist (v,2))

private theorem across {D : GraphData} (correct : Correct D) (twist : Edge → Bool) (e : Edge) :
    DualPath (side D twist) (label D twist ((ends D e).1.1,0)) (label D twist ((ends D e).2.1,0)) := by
  have g := Quot.sound (Glue.first (D := D) (twist := twist) e)
  apply DualPath.trans (within_vertex correct twist _ (ends D e).1.2)
  change DualPath _ (Quot.mk _ (ends D e).1) _
  rw [g]
  cases h : twist e
  · exact .symm (within_vertex correct twist _ (ends D e).2.2)
  · exact .symm (within_vertex correct twist _ (next (ends D e).2).2)

private theorem along {D : GraphData} (correct : Correct D) (twist : Edge → Bool)
    (v : Vertex) (es : List Edge) : DualPath (side D twist) (label D twist (v,0))
      (label D twist (follow D v es,0)) := by
  induction es generalizing v with
  | nil => exact .refl _
  | cons e es ih =>
    apply DualPath.trans (b := label D twist (step D v e,0)) _ (ih (step D v e))
    by_cases a : v = (ends D e).1.1
    · rw [step,ite_eq_left a,a]
      exact across correct twist e
    · by_cases b : v = (ends D e).2.1
      · rw [step,ite_eq_right a,ite_eq_left b,b]
        exact (across correct twist e).symm
      · simp only [step,ite_eq_right a,ite_eq_right b]; exact .refl _

/-- Every choice of edge pairings supplies the corner and dual-path data of the
cellular obstruction. The paths are derived from the checked primal incidences. -/
def faceMap (D : GraphData) (correct : Correct D) (twist : Edge → Bool) : FaceMap D.G (Face D twist) where
  side := side D twist
  corner s hs := by
    obtain ⟨v,rfl⟩ := correct.stars s hs
    exact ⟨label D twist (v,0),label D twist (v,1),label D twist (v,2),
      at_slot correct twist (v,0),at_slot correct twist (v,1),at_slot correct twist (v,2)⟩
  connected a b := by
    have path (t : Sector) : DualPath (side D twist) (label D twist (0,0)) (label D twist t) := by
      have h := along correct twist 0 D.paths[t.1.val]!
      rw [correct.path] at h
      exact .trans h (within_vertex correct twist t.1 t.2)
    induction a using Quot.ind with | _ t =>
      induction b using Quot.ind with | _ u => exact .trans (path t).symm (path u)

theorem first_signed_obstruction (twist : Edge → Bool) (basis : HomologyBasis (faceMap first first_checked twist) 4) :
    ¬ SumFree (faceMap first first_checked twist) := first_betti_four_not_sum_free _ basis

theorem second_signed_obstruction (twist : Edge → Bool) (basis : HomologyBasis (faceMap second second_checked twist) 4) :
    ¬ SumFree (faceMap second second_checked twist) := second_betti_four_not_sum_free _ basis

end HomologicalSnark.BlanusaSurfaces
