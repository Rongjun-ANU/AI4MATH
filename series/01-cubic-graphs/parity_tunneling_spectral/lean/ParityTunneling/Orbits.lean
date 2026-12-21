import ParityTunneling.Truncation

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The induced maps and the single-switch adjacency on the quotient itself. -/

namespace ParityTunneling.Truncation
open Tait Tait.Truncation

abbrev OriginalOrbit (G : Graph V) := Quot (fun x y : Coloring G => SameOrbit x.val y.val)
abbrev ExpandedOrbit (G : Graph V) (s : V → Bool) :=
  Quot (fun x y : Expanded G s => SameOrbit (readAt x) (readAt y))

def liftOrbit (G : Graph V) (s : V → Bool) : OriginalOrbit G → ExpandedOrbit G s :=
  Quot.lift (fun x => Quot.mk _ (lift G s x)) (by
    intro x y e
    exact Quot.sound (((partial_kempe_isomorphism G s).2.2 x y).1.mpr e))

def contractOrbit (G : Graph V) (s : V → Bool) : ExpandedOrbit G s → OriginalOrbit G :=
  Quot.lift (fun x => Quot.mk _ (contract G s x)) (by
    intro x y e
    apply Quot.sound
    apply (((partial_kempe_isomorphism G s).2.2 (contract G s x) (contract G s y)).1).mp
    simpa only [lift_contract] using e)

theorem contract_lift_orbit (G : Graph V) (s : V → Bool) (q : OriginalOrbit G) :
    contractOrbit G s (liftOrbit G s q) = q := by
  refine Quot.inductionOn q (fun x => ?_)
  change Quot.mk _ (contract G s (lift G s x)) = Quot.mk _ x
  rw [contract_lift]

theorem lift_contract_orbit (G : Graph V) (s : V → Bool) (q : ExpandedOrbit G s) :
    liftOrbit G s (contractOrbit G s q) = q := by
  refine Quot.inductionOn q (fun x => ?_)
  change Quot.mk _ (lift G s (contract G s x)) = Quot.mk _ x
  rw [lift_contract]

def kempeEdge (G : Graph V) (q r : OriginalOrbit G) : Prop :=
  ∃ a b, Quot.mk _ a = q ∧ Quot.mk _ b = r ∧ originalAdjacent G a b

def expandedKempeEdge (G : Graph V) (s : V → Bool) (q r : ExpandedOrbit G s) : Prop :=
  ∃ a b, Quot.mk _ a = q ∧ Quot.mk _ b = r ∧ truncatedAdjacent G s a b

/-- Lemma 3.1(1) on the actual quotient vertices. The inverse maps preserve
and reflect simple Kempe adjacency. -/
theorem quotient_graph_isomorphism (G : Graph V) (s : V → Bool) :
    (∀ q, contractOrbit G s (liftOrbit G s q) = q) ∧
    (∀ q, liftOrbit G s (contractOrbit G s q) = q) ∧
    ∀ q r, kempeEdge G q r ↔ expandedKempeEdge G s (liftOrbit G s q) (liftOrbit G s r) := by
  refine ⟨contract_lift_orbit G s,lift_contract_orbit G s,fun q r => ⟨?_,?_⟩⟩
  · rintro ⟨a,b,rfl,rfl,edge⟩
    exact ⟨lift G s a,lift G s b,rfl,rfl,(((partial_kempe_isomorphism G s).2.2 a b).2).mpr edge⟩
  · rintro ⟨a,b,ha,hb,edge⟩
    have va := (congrArg (contractOrbit G s) ha).trans (contract_lift_orbit G s q)
    have vb := (congrArg (contractOrbit G s) hb).trans (contract_lift_orbit G s r)
    refine ⟨contract G s a,contract G s b,va,vb,?_⟩
    apply (((partial_kempe_isomorphism G s).2.2 (contract G s a) (contract G s b)).2).mp
    simpa only [lift_contract] using edge

end ParityTunneling.Truncation
