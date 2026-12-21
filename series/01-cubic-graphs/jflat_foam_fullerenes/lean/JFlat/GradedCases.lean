/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.GradedSquare

/-! Graded conclusions for the two marked inputs. The common W4
degree-zero vanishing refers to the actual quotient at K₁. -/
namespace JFlat.Disk.MarkedInput
noncomputable section
open StateDegree Spherical.Fixed Spherical.Fixed.Ordinary W4Index

variable {D : Diagram} (A : Grading D)

def Grading.NoZero := ∀ v ∈ A.w.piece 0, D.d.induced v = 0 → v ∈ LinearMap.range D.c.induced

theorem Grading.of_acyclic (cap : D.K1.Bound 84) (h : D.Ordinary wDims wGeneric acyclic) :
    A.NoZero := by
  let _ := cap.1
  have dim : Module.finrank F (Homology D.c.induced D.d.induced) = 0 := h.2.2.2.2.2.2.2
  have zero := Module.finrank_zero_iff.mp dim
  intro v _ hv
  let z : LinearMap.ker D.d.induced := ⟨v,hv⟩
  have eq : (StateDegree.edges D.c D.d).mkQ z = 0 := zero.elim _ _
  change z ∈ StateDegree.edges D.c D.d
  exact (Submodule.Quotient.mk_eq_zero _).mp eq

namespace Theory
variable {t s e : Frame} {G : Geometry t.input} {T : Testers} {h : Corners t.input}
  (P : Theory G T h)

theorem c_profile (trace : cFrame = some t) :
    (P.grading (Interface.c30 trace)).ProfileAt cProfile := by
  have card := c_count trace
  obtain ⟨u,q,o,f,g⟩ := constants_c30 Scalar64.roots
  cases Option.some.inj (trace.symm.trans o)
  obtain ⟨z,k,form,chain⟩ := c30_certificate
  cases Option.some.inj (f.symm.trans k)
  have src := (Bool.and_eq_true_iff.mp four_replay).1
  have proof := (Bool.and_eq_true_iff.mp cycles_replay).1
  rw [trace,f] at src proof
  have bound := P.x.law.bound P.fx
  rw [← h.x.colors,card.a0] at bound
  exact P.profile (Interface.c30 trace) (c_rows trace) card.a1 card.a2 card.a3
    (reduced_bound bound) (Bool.and_eq_true_iff.mp src).1 g form chain ⟨rfl,rfl,rfl,rfl⟩ proof

theorem w_profile (trace : wFrames = some (t,s,e))
    (ord : (P.diagram (Interface.w4 trace).1).Ordinary wSmall wRanks wHom) :
    (P.grading (Interface.w4 trace).1).ProfileAt wProfile := by
  have card := w_count trace
  obtain ⟨u,v,b,z,eq,k,_,q,_⟩ := constants_w4 Scalar64.roots
  have r := Option.some.inj (trace.symm.trans eq)
  simp only [Prod.mk.injEq] at r
  obtain ⟨rfl,rfl,rfl⟩ := r
  obtain ⟨o,l,c⟩ := w4_certificate
  cases Option.some.inj (k.symm.trans l)
  have proof := (Bool.and_eq_true_iff.mp cycles_replay).2
  have prep := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,k] at prep proof
  simp only [wPass,Bool.and_eq_true] at prep
  have cap : P.x.law.boundary.Bound wSmall.a :=
    ⟨(reduced_bound (P.x.law.bound P.fx)).1,ord.1.1.le⟩
  have qs := (w_input trace).2.1
  obtain ⟨a,_,_,_,_⟩ := t
  obtain ⟨b,l,m,n,o⟩ := s
  change a = b at qs
  subst b
  let f : Frame := ⟨a,l,m,n,o⟩
  exact profile (t:=f) P (Interface.w4 trace).2.1 (w_rows trace).2.1 card.a1 card.a2 card.a3
    cap prep.1.1.1.2 q c.pairedForm c.paired ⟨rfl,rfl,rfl,rfl⟩ (Bool.and_eq_true_iff.mp proof).1

def GradedResult (trace : wFrames = some (t,s,e)) : Prop :=
  let M := P.raw (P.x_rank trace) (w_rows trace).1
  let D := P.diagram (Interface.w4 trace).1
  let A := P.grading (Interface.w4 trace).1
  Module.finrank F (A.x.piece (-1)) = 19 ∧ A.NoZero ∧
    ((M.det = 1 ∧ D.Ordinary wSmall wRanks wHom ∧ A.ProfileAt wProfile) ∨
      ((∃ V, Integral.Replaced M V first) ∧ D.Ordinary wDims wGeneric acyclic))

theorem w_graded (trace : wFrames = some (t,s,e)) : P.GradedResult trace := by
  obtain ⟨dim,alts⟩ := P.w4 trace
  refine ⟨dim,?_⟩
  rcases alts with ⟨det,h₁⟩|⟨rep,h₂⟩
  · have cycles := P.w_profile trace h₁
    exact ⟨Grading.k1_zero _ cycles,.inl ⟨det,h₁,cycles⟩⟩
  · have bound := P.w.law.bound P.fw
    rw [← h.w.colors,(w_count trace).a3] at bound
    exact ⟨Grading.of_acyclic _ (reduced_bound bound) h₂,.inr ⟨rep,h₂⟩⟩

end Theory
end
end JFlat.Disk.MarkedInput
