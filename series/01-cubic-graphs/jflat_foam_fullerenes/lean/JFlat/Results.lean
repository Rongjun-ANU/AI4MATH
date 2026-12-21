/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Chain
import JFlat.C30
import JFlat.W4

namespace JFlat

def C30Certificate (s : Square) : Prop :=
  Realizes s cDims ∧ Chain s cDims cRanks cHom

theorem c30_of_check {o : Option Square} (h : c30Check o = true) :
    ∃ s, o = some s ∧ C30Certificate s := by
  cases o with
  | none => contradiction
  | some s =>
    change (s.closedOK cDims && s.ok cDims cRanks cHom) = true at h
    obtain ⟨g,d⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨s,rfl,closed_sound g, chain_sound d⟩

/-- Proposition 5.1, finite part. Realizes asserts the four full Gram ranks
and the four image-pairing equations. Chain uses actual subquotient dimensions. -/
theorem c30_certificate : ∃ s, c30FromRotation = some s ∧ C30Certificate s :=
  c30_of_check c30_replay.1

theorem c30_unit_of_check {o : Option Square} (h : c30UnitCheck o = true) :
    ∃ u, o = some u ∧ Realizes u cDims ∧ Chain u cDims cGeneric acyclic := by
  cases o with
  | none => contradiction
  | some u =>
    change (u.closedOK cDims && u.ok cDims cGeneric acyclic) = true at h
    obtain ⟨g,d⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨u,rfl,closed_sound g,chain_sound d⟩

theorem c30_unit : ∃ u, c30UnitFromRotation = some u ∧ Realizes u cDims ∧
    Chain u cDims cGeneric acyclic := c30_unit_of_check c30_replay.2

theorem c30_obstruction : ∃ s, c30FromRotation = some s ∧
    C30Certificate s ∧ ¬ Opposite s cDims ∧
    ∀ (A : Mat 132 114) (B : Mat 222 132) (C : Mat 204 222) (D : Mat 114 204),
      B*A = 0 → D*C = 0 → homDim A B = homDim C D →
      ¬ (Related (decode 132 114 s.d[3]!) A ∧ Related (decode 222 132 s.d[0]!) B ∧
         Related (decode 204 222 s.d[1]!) C ∧ Related (decode 114 204 s.d[2]!) D) := by
  obtain ⟨s,eq,hs⟩ := c30_certificate
  refine ⟨s,eq,hs,?_,obstruction hs.2 (by decide)⟩
  have h0 := hs.2.1.2.2.2
  have h2 := hs.2.2.2.1.2.2.2
  intro same
  exact (show cHom.a ≠ cHom.c by decide) (h0.symm.trans (same.trans h2))

structure W4Certificate (z : WResult) : Prop where
  pairedForm : Realizes z.small wSmall
  paired : Chain z.small wSmall wRanks wHom
  liftOneForm : Realizes z.one wDims
  liftOne : Chain z.one wDims wGeneric acyclic
  liftFiveForm : Realizes z.five wDims
  liftFive : Chain z.five wDims wRanks ⟨2,1,0,1⟩
  fullBlock : (decode 432 324 z.block).rank = 19
  minor : (decode 4 4 z.minor).rank = 4
  reducedGram : (decode 180 180 z.base[0]!).rank = 178
  unitForm : Realizes z.unit wDims
  generic : Chain z.unit wDims wGeneric acyclic
  raw : Chain (Square.mk #[] #[] z.raw) wDims ⟨107,60,12,72⟩ ⟨1,1,0,0⟩

theorem w4_of_check {o : Option WResult} (h : w4Check o = true) :
    ∃ z, o = some z ∧ W4Certificate z := by
  cases o with
  | none => contradiction
  | some z =>
    change w4OK z = true at h
    simp only [w4OK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g,p⟩,a⟩,b⟩,c⟩,d⟩,u⟩,v⟩,r⟩,e⟩,f⟩,t⟩ := h
    exact ⟨z,rfl,closed_sound g,chain_sound p,closed_sound a,chain_sound b,
      closed_sound c,chain_sound d,rank_sound u,rank_sound v,rank_sound r,
      closed_sound e,chain_sound f,chain_sound t⟩

/-- Remark 5.3 and Proposition 5.4, finite calculations for the four fibers.
The raw reduction still has its radical. -/
theorem w4_certificate : ∃ z, w4FromRotation = some z ∧ W4Certificate z :=
  w4_of_check w4_replay

def BothVanish (s : Square) (n : Quad) : Prop :=
  homDim (decode n.a n.d s.d[3]!) (decode n.b n.a s.d[0]!) = 0 ∧
  homDim (decode n.c n.b s.d[1]!) (decode n.d n.c s.d[2]!) = 0

theorem w4_two_cases : ∃ z, w4FromRotation = some z ∧
    W4Certificate z ∧ BothVanish z.small wSmall ∧ BothVanish z.one wDims := by
  obtain ⟨z,e,h⟩ := w4_certificate
  exact ⟨z,e,h,⟨h.paired.1.2.2.2,h.paired.2.2.1.2.2.2⟩,
    h.liftOne.1.2.2.2,h.liftOne.2.2.1.2.2.2⟩

end JFlat
