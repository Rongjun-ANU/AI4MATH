import Tait.FourCut

namespace Tait.FourCut

/-- The two new edges in the smoothing each split back into two labelled
half-edges. An incidence map selects which end occurs at each surviving port. -/
inductive OpenEdge (E : Type) where
  | old (e : E) | a₁ | a₂ | b₁ | b₂
  deriving DecidableEq

def glueBack (a b : E) : OpenEdge E → E
  | .old e => e
  | .a₁ | .a₂ => a
  | .b₁ | .b₂ => b

structure OpenPole (m : FaceMap V E F) (a b : E) where
  star : V → Triple (OpenEdge E)
  correspondence : ∀ v i, glueBack a b ((star v).get i) = (m.around v).get i
  attached : ∀ h : OpenEdge E, (h = .a₁ ∨ h = .a₂ ∨ h = .b₁ ∨ h = .b₂) →
    ∃ v i, (star v).get i = h

def TaitOpen {m : FaceMap V E F} {a b : E} (p : OpenPole m a b) (c : OpenEdge E → Nat) :=
  (∀ h, 0 < c h ∧ c h < 4) ∧ ∀ v,
    let t := p.star v
    c t.a ≠ c t.b ∧ c t.b ≠ c t.c ∧ c t.c ≠ c t.a

theorem restrict_tait {m : FaceMap V E F} {a b : E} (p : OpenPole m a b)
    (c : E → Nat) (hc : TaitEdges m c) :
    TaitOpen p (c ∘ glueBack a b) ∧
    (c ∘ glueBack a b) .a₁ = (c ∘ glueBack a b) .a₂ ∧
    (c ∘ glueBack a b) .b₁ = (c ∘ glueBack a b) .b₂ := by
  refine ⟨⟨fun h => hc.1 _,?_⟩,rfl,rfl⟩
  intro v
  have atA : glueBack a b (p.star v).a = (m.around v).a := p.correspondence v 0
  have atB : glueBack a b (p.star v).b = (m.around v).b := p.correspondence v 1
  have atC : glueBack a b (p.star v).c = (m.around v).c := p.correspondence v 2
  simpa [Function.comp_def,atA,atB,atC] using hc.2 v

/-- The reopened gadget has an actual proper colouring of all its surviving
ports, with both boundary equalities. The four-colour input is explicit. -/
theorem equal_pair_coloring {m : FaceMap V E F} {a b : E} (p : OpenPole m a b)
    (four : ∃ f, ProperFaces m f) :
    ∃ c, TaitOpen p c ∧ c .a₁ = c .a₂ ∧ c .b₁ = c .b₂ := by
  obtain ⟨f,hf⟩ := four
  obtain ⟨c,hc⟩ := from_face_coloring m f hf
  exact ⟨_,restrict_tait p c hc⟩

def smoothedEdges (p : Pole V) := p.internal ++ [(p.a₁,p.a₂),(p.b₁,p.b₂)]

def edgeCut (es : List (V × V)) (s : V → Bool) := (es.map (fun e => cross (s e.1) (s e.2))).sum

theorem edgeCut_smooth (p : Pole V) (s : V → Bool) : edgeCut (smoothedEdges p) s = smoothedCut p s := by
  simp [edgeCut,smoothedEdges,smoothedCut,internalCut,Nat.add_assoc]

theorem smoothed_loopless (p : Pole V) (interior : ∀ e∈p.internal,e.1≠e.2)
    (a : p.a₁≠p.a₂) (b : p.b₁≠p.b₂) : ∀ e∈smoothedEdges p,e.1≠e.2 := by
  intro e he
  rcases List.mem_append.mp he with hi|h
  · exact interior _ hi
  · simp at h; rcases h with rfl|rfl <;> assumption

/-- Transfer a face-coloring existence result on a given smoothing to the
associated open pole. The original-graph theorem is in `Tait.MarkedPlane`. -/
theorem equal_pairs_via_four_color (p : Pole V) (m : FaceMap V E F) {a b : E} (cutOpen : OpenPole m a b)
    (endpoints : List (V × V)) (identifies : endpoints.Perm (smoothedEdges p))
    (simpleInterior : ∀ e∈p.internal, e.1≠e.2) (simpleA : p.a₁≠p.a₂) (simpleB : p.b₁≠p.b₂)
    (threeConnected : ∀ s, nontrivial s → ∀ u v, 3 ≤ originalCut p s u v)
    (fourColorForEmbedding :
      (∀ e∈endpoints, e.1≠e.2) → (∀ s, nontrivial s → 2 ≤ edgeCut endpoints s) → ∃ f, ProperFaces m f) :
    ∃ c, TaitOpen cutOpen c ∧ c .a₁=c .a₂ ∧ c .b₁=c .b₂ := by
  apply equal_pair_coloring cutOpen
  apply fourColorForEmbedding
  · intro e he; exact smoothed_loopless p simpleInterior simpleA simpleB e (identifies.mem_iff.mp he)
  · intro s hs
    have transport {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum := by
      induction h with
      | nil => rfl
      | cons _ _ ih => simp [ih]
      | swap => simp [Nat.add_left_comm]
      | trans _ _ ih jh => exact ih.trans jh
    have eq := transport (identifies.map (fun e => cross (s e.1) (s e.2)))
    change edgeCut endpoints s = edgeCut (smoothedEdges p) s at eq
    rw [eq,edgeCut_smooth]
    exact smoothing_bridgeless p threeConnected s hs

end Tait.FourCut
