/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ClosedPolynomial
import JFlat.Homogeneous

/-! The grading on the actual radical quotient. Project on incoming
generators before taking the quotient. A homogeneous saddle intertwines
the two projectors, including on classes represented by sums. -/
namespace JFlat.Disk
noncomputable section
open Submodule Module Spherical.Fixed Spherical.Fixed.Ordinary

structure StateDegree (A : Boundary) where
  wt : A.Foam → ℤ
  pair : ∀ x y, A.closed x y ≠ 0 → wt x + wt y = 0

variable {A B : Boundary} (g : StateDegree A) (d : ℤ)
namespace StateDegree

def pick : A.Free →ₗ[F] A.Free :=
  Finsupp.linearCombination F fun a => if g.wt a = d then A.gen a else 0

theorem gen (a : A.Foam) : g.pick d (A.gen a) = if g.wt a = d then A.gen a else 0 := by
  simp [pick,Boundary.gen,Finsupp.linearCombination_single]

theorem test (x : A.Free) (y : A.Foam) :
    A.close (g.pick d x) y = if d + g.wt y = 0 then A.close x y else 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,hu,hv]
    split <;> simp
  | single a c =>
    have e : Finsupp.single a c = c • A.gen a := by simp [Boundary.gen]
    rw [e,map_smul,gen,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,A.close_gen]
    by_cases eq : A.closed a y = 0
    · split <;> simp [eq]
    have ok := g.pair a y eq
    by_cases i : g.wt a = d
    · rw [ite_eq_left i,ite_eq_left (by omega : d + g.wt y = 0),A.close_gen]
    · rw [ite_eq_right i,ite_eq_right (by omega : d + g.wt y ≠ 0)]
      simp

theorem respects : A.radical ≤ LinearMap.ker (A.classOf.comp (g.pick d)) := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  apply A.inspect_injective
  rw [LinearMap.comp_apply,A.inspect_class,map_zero]
  funext y
  rw [g.test,LinearMap.mem_ker.mp hx]
  simp

def project : A.State →ₗ[F] A.State :=
  A.radical.liftQ (A.classOf.comp (g.pick d)) (g.respects d)

theorem read (x : A.State) (y : A.Foam) :
    A.inspect (g.project d x) y = if d + g.wt y = 0 then A.inspect x y else 0 := by
  obtain ⟨v,rfl⟩ := A.radical.mkQ_surjective x
  exact g.test d v y

def piece : Submodule F A.State :=
  span F (Set.range fun a : {a // g.wt a = d} => A.classOf (A.gen a.val))

theorem projection {k : ℤ} {v : A.State} (hv : v ∈ g.piece k) :
    g.project d v = if k = d then v else 0 := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨⟨a,ha⟩,rfl⟩ := h
    change A.classOf (g.pick d (A.gen a)) = if k = d then A.classOf (A.gen a) else 0
    rw [g.gen,ha]
    split <;> simp
  | zero => simp
  | add u v _ _ hu hv => rw [map_add,hu,hv]; split <;> simp
  | smul c u _ h => rw [map_smul,h]; split <;> simp

theorem image (v : A.State) : g.project d v ∈ g.piece d := by
  obtain ⟨x,rfl⟩ := A.radical.mkQ_surjective v
  change A.classOf (g.pick d x) ∈ _
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add,map_add]; exact add_mem hu hv
  | single a c =>
    have e : Finsupp.single a c = c • A.gen a := by simp [Boundary.gen]
    rw [e,map_smul,map_smul,g.gen]
    apply Submodule.smul_mem
    split
    · rename_i h
      exact subset_span ⟨⟨a,h⟩,rfl⟩
    · simp

theorem member (x : A.State) (h : ∀ a, A.inspect x a ≠ 0 → d + g.wt a = 0) :
    x ∈ g.piece d := by
  have e : g.project d x = x := by
    apply A.inspect_injective
    funext y
    rw [g.read]
    split
    · rfl
    · exact (not_not.mp (mt (h y) (by assumption))).symm
  exact e ▸ g.image d x

variable (l : StateDegree B) (D : Saddle A B) (s : ℤ)

def Shifts : Prop := ∀ a, l.wt (D.glue a) = g.wt a + s

theorem commute (h : g.Shifts l D s) (v : A.State) :
    l.project d (D.induced v) = D.induced (g.project (d-s) v) := by
  obtain ⟨x,rfl⟩ := A.radical.mkQ_surjective v
  change l.project d (D.induced (A.classOf x)) = D.induced (g.project (d-s) (A.classOf x))
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | single a c =>
    have e : Finsupp.single a c = c • A.gen a := by simp [Boundary.gen]
    have m : D.induced (A.classOf (A.gen a)) = B.classOf (B.gen (D.glue a)) := by
      rw [D.induced_class]
      simp [Saddle.onFree,Boundary.gen,Finsupp.linearCombination_single]
    have h₁ : A.classOf (A.gen a) ∈ g.piece (g.wt a) := subset_span ⟨⟨a,rfl⟩,rfl⟩
    have h₂ : B.classOf (B.gen (D.glue a)) ∈ l.piece (g.wt a + s) :=
      subset_span ⟨⟨_,h a⟩,rfl⟩
    rw [e,map_smul,map_smul,map_smul,map_smul,map_smul,m,l.projection d h₂,g.projection _ h₁]
    simp only [show g.wt a + s = d ↔ g.wt a = d-s by omega]
    split <;> simp [m]

variable {w : Web} {V : View w} {C : Ordinary.Family V} {K : Type} [Field K] {r : Roots K}

def ofLaw (L : C.ClosedLaw r) : StateDegree L.boundary where
  wt a := (a : C.Generator).val.degree
  pair a b h := by simpa using L.homogeneous a b 0 h

end StateDegree
end
end JFlat.Disk
