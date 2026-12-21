import HomologicalSnark.Blanusa

/-! Exhaustive automorphism orders for the two labelled Blanusa graphs.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Automorphisms
abbrev Vertex := Fin 18
abbrev Adj := Array (BitVec 18)
abbrev Edges := List (Nat × Nat)

def adjacent (es : Edges) (a b : Vertex) :=
  es.contains (a.val,b.val) || es.contains (b.val,a.val)

def Aut (es : Edges) (f : Vertex → Vertex) : Prop := (∀ a b, f a = f b → a = b) ∧
  (∀ b, ∃ a, f a = b) ∧ ∀ a b, adjacent es (f a) (f b) = adjacent es a b

private def neighbors (A : Adj) (a : Vertex) : BitVec 18 := A[a.val]?.getD 0

private def candidates (A : Adj) (v : Vertex) : List Vertex → List Vertex → BitVec 18
  | [], [] => BitVec.allOnes 18
  | a :: as, b :: bs =>
    let row := neighbors A b
    let keep := if (neighbors A a).getLsbD v.val then row else ~~~row
    (candidates A v as bs &&& keep) &&& ~~~(BitVec.twoPow 18 b.val)
  | _, _ => 0

private def enumerate (A : Adj) : List Vertex → List (List Vertex)
  | [] => [[]]
  | v :: vs => (enumerate A vs).flatMap fun ys =>
    let mask := candidates A v vs ys
    ((List.finRange 18).filter fun b => mask.getLsbD b.val).map (· :: ys)

private def Agrees (A : Adj) (es : Edges) := ∀ a b, (neighbors A a).getLsbD b.val = adjacent es a b

private theorem candidate_complete {A es} (agree : Agrees A es) {f} (h : Aut es f)
    (v : Vertex) (vs : List Vertex) (outside : v ∉ vs) :
    (candidates A v vs (vs.map f)).getLsbD (f v).val = true := by
  induction vs with
  | nil => exact (BitVec.getLsbD_allOnes).trans (decide_eq_true (f v).isLt)
  | cons a vs ih =>
    have fresh : (f a).val ≠ (f v).val := fun e => outside (List.mem_cons.mpr (Or.inl (h.1 _ _ (Fin.ext e)).symm))
    have prev := ih (fun hv => outside (List.mem_cons_of_mem _ hv))
    have same := h.2.2 a v
    simp only [List.map_cons,candidates,BitVec.getLsbD_and,prev,Bool.true_and,
      BitVec.getLsbD_not,BitVec.getLsbD_twoPow,(f v).isLt,(f a).isLt,decide_true,Bool.true_and,
      fresh,decide_false,Bool.not_false,Bool.and_true]
    rw [agree a v]
    cases e : adjacent es a v <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,BitVec.getLsbD_not,(f v).isLt,decide_true,Bool.true_and,
        agree (f a) (f v),same,e,Bool.not_false]

private theorem complete {A es} (agree : Agrees A es) {f} (h : Aut es f)
    (vs : List Vertex) (nd : vs.Nodup) : vs.map f ∈ enumerate A vs := by
  induction vs with
  | nil => simp [enumerate]
  | cons v vs ih =>
    refine List.mem_flatMap.mpr ⟨vs.map f,ih (List.nodup_cons.mp nd).2,?_⟩
    exact List.mem_map.mpr ⟨f v,List.mem_filter.mpr ⟨List.mem_finRange _,candidate_complete agree h v vs
      (List.nodup_cons.mp nd).1⟩,rfl⟩

structure Census where
  adj : Adj
  order : List Vertex
  rows : List (List Vertex)

def first : Census := ⟨#[4144,8260,138,276,521,385,770,1060,104,16464,34944,70656,133121,
  98306,197120,140288,26624,53248],[17,16,15,14,13,11,12,10,1,6,7,5,8,2,9,3,4,0],[
  [17,16,15,14,13,11,12,10,1,6,7,5,8,2,9,3,4,0],[11,15,16,10,13,17,12,14,1,2,9,4,3,6,7,8,5,0],
  [15,11,17,10,12,16,13,14,0,5,9,6,8,4,7,3,2,1],[16,17,11,14,12,15,13,10,0,4,7,2,3,5,9,8,6,1],
  [15,16,17,13,14,11,10,12,9,6,0,5,8,4,1,3,2,7],[11,17,16,12,14,15,10,13,9,4,1,2,3,6,0,8,5,7],
  [17,11,15,12,10,16,14,13,7,5,1,6,8,2,0,3,4,9],[16,15,11,13,10,17,14,12,7,2,0,4,3,5,1,8,6,9]]⟩

def second : Census := ⟨#[4144,8260,1154,16656,521,385,770,548,104,208,34820,70656,133121,
  98306,196616,140288,26624,53248],[17,16,15,14,13,11,12,10,2,1,6,8,7,5,9,3,4,0],[
  [17,16,15,14,13,11,12,10,2,1,6,8,7,5,9,3,4,0],[17,11,15,12,10,16,14,13,1,2,7,5,6,8,9,0,4,3],
  [4,8,9,3,6,5,0,7,2,1,13,16,10,11,15,14,17,12],[4,5,9,0,7,8,3,6,1,2,10,11,13,16,15,12,17,14]]⟩

private def decode (order row : List Vertex) (v : Vertex) := row[order.idxOf v]?.getD 0

/-- Each row is the image of all 18 vertices under precisely one graph automorphism. -/
def Exact (c : Census) (es : Edges) (count : Nat) : Prop :=
  c.rows.length = count ∧ c.rows.Nodup ∧ (∀ x : Vertex, x ∈ c.order) ∧
    (∀ row, row ∈ c.rows ↔ ∃ f, Aut es f ∧ c.order.map f = row) ∧
    ∀ f g : Vertex → Vertex, c.order.map f = c.order.map g → f = g

private def Sound (c : Census) (es : Edges) := ∀ row ∈ c.rows,
  Aut es (decode c.order row) ∧ c.order.map (decode c.order row) = row

private theorem exactCensus {c es count} (agree : Agrees c.adj es)
    (search : enumerate c.adj c.order = c.rows) (valid : Sound c es)
    (shape : c.rows.length = count ∧ c.rows.Nodup ∧ c.order.Nodup ∧ ∀ x : Vertex, x ∈ c.order) :
    Exact c es count := by
  obtain ⟨len,nd,orderNd,all⟩ := shape
  refine ⟨len,nd,all,?_,?_⟩
  · intro row
    refine ⟨fun hr => ⟨_,valid row hr⟩,?_⟩
    rintro ⟨f,h,rfl⟩
    rw [← search]
    exact complete agree h _ orderNd
  · intro f g eq
    funext v
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem (all v)
    have look := congrArg (fun row : List Vertex => row[i]?) eq
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.some.injEq,e] using look

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem first_automorphisms : Exact first (blanusaEdges 7 9) 8 := by
  apply exactCensus
  · unfold Agrees; decide +kernel
  · decide +kernel
  · unfold Sound Aut; decide +kernel
  · decide +kernel

theorem second_automorphisms : Exact second (blanusaEdges 2 3) 4 := by
  apply exactCensus
  · unfold Agrees; decide +kernel
  · decide +kernel
  · unfold Sound Aut; decide +kernel
  · decide +kernel

end HomologicalSnark.Automorphisms
