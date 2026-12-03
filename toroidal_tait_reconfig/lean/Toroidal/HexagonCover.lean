import Toroidal.HexagonalFaces
import Toroidal.BranchConnectivity
import Toroidal.TorusCover
import Mathlib.GroupTheory.GroupAction.Quotient

namespace Toroidal.HexagonCover
open Dir Rays HoneycombEuler FaceCorners
variable {a b : ℤ} [Fintype (X a b)] (c : Labels a b) (hc : Proper c)

/-- Identify the two sheets over the endpoints of a D-edge. Crossing H or V
and returning along D gives the two permutations on the fiber over Side 1. -/
noncomputable def shift (d : Dir) : Equiv.Perm (BranchOn c false) :=
  (opposite c hc d).trans (opposite c hc flat).symm

theorem commuting (cop : IsCoprime a b) (positive : 0<nBranch c) :
    Commute (shift c hc up) (shift c hc left) := by
  have six := (HexagonalFaces.hexagons c hc cop positive).2.2.2
  ext x
  have eq := congrArg Prod.fst (six (Sum.inl (shift c hc left x),flat))
  change Sum.inl (β := BranchOn c true) ((opposite c hc up).symm ((opposite c hc left)
    ((opposite c hc flat).symm ((opposite c hc up) ((opposite c hc left).symm
    ((opposite c hc flat) (shift c hc left x))))))) = Sum.inl (shift c hc left x) at eq
  have h := Sum.inl.inj eq
  simp only [shift,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply] at h
  exact (congrArg (opposite c hc flat).symm ((opposite c hc up).symm_apply_eq.mp h)).symm

def generator : Dir → Cell | flat => 0 | left => (0,1) | up => (1,0)

section
variable {S : Type*} (p q : Equiv.Perm S)
def walk (z : Cell) := p^z.1*q^z.2

theorem walk_add (comm : Commute p q) (x y : Cell) :
    walk p q (x+y)=walk p q x*walk p q y := by
  obtain ⟨i,j⟩ := x; obtain ⟨k,l⟩ := y
  change p^(i+k)*q^(j+l)=(p^i*q^j)*(p^k*q^l)
  rw [zpow_add,zpow_add]
  calc
    _ = p^i*(p^k*q^j)*q^l := by group
    _ = p^i*(q^j*p^k)*q^l := by rw [(comm.zpow_zpow k j).eq]
    _ = _ := by group

def sheetAction (comm : Commute p q) : AddAction Cell S where
  vadd z s := walk p q z s
  zero_vadd s := by change ((p^(0:ℤ))*(q^(0:ℤ))) s=s; simp
  add_vadd z w s := congrArg (fun f : Equiv.Perm S => f s) (walk_add p q comm z w)
end

noncomputable def move (z : Cell) := walk (shift c hc up) (shift c hc left) z

private theorem one_step (d) : move c hc (generator d)=shift c hc d := by
  cases d <;> ext s <;> simp [move,generator,walk,shift]

private noncomputable def sheet : End c → BranchOn c false
  | .inl s => s
  | .inr t => (opposite c hc flat).symm t

theorem transitive (cop : IsCoprime a b) (positive : 0<nBranch c) (s t : BranchOn c false) :
    ∃ z, move c hc z s=t := by
  let P := fun e : End c => ∃ z, move c hc z s=sheet c hc e
  have add (z w : Cell) (x : BranchOn c false) :
      move c hc (z+w) x=move c hc z (move c hc w x) :=
    congrArg (fun f : Equiv.Perm _ => f x) (walk_add _ _ (commuting c hc cop positive) z w)
  have zero (x : BranchOn c false) : move c hc 0 x=x := by simp [move,walk]
  have stable (e d) (he : P e) : P (cross c hc d e) := by
    obtain ⟨z,hz⟩ := he
    cases e with
    | inl u =>
      refine ⟨generator d+z,?_⟩
      rw [add,hz,one_step]; rfl
    | inr t =>
      have eq : move c hc (generator d) ((opposite c hc d).symm t)=sheet c hc (.inr t) := by
        simp [one_step,sheet,shift]
      refine ⟨-generator d+z,?_⟩
      rw [add,hz,←eq,←add,neg_add_cancel,zero]; rfl
  exact BranchConnectivity.connected c hc cop P stable (.inl s) (.inl t) ⟨0,zero s⟩

/-- The period subgroup is constructed from the actual ray matchings. Its real
lattice projection is a topological cover. The chart identifies all source-side
vertices, intertwines all three two-edge walks, and counts every point fiber. -/
theorem actual_lattice_cover (cop : IsCoprime a b) (positive : 0<nBranch c) (s : BranchOn c false) :
    ∃ (K : AddSubgroup Cell) (chart : Cell ⧸ K ≃ BranchOn c false),
      (∀ z d, chart (QuotientAddGroup.mk' K (z+generator d))=
        shift c hc d (chart (QuotientAddGroup.mk' K z))) ∧
      IsCoveringMap (TorusCover.projection TorusCover.integerGrid K) ∧
      (∀ y, Nat.card ((TorusCover.projection TorusCover.integerGrid K) ⁻¹' {y})=
        Nat.card (BranchOn c false)) ∧ K.index=Nat.card (BranchOn c false) := by
  letI := sheetAction _ _ (commuting c hc cop positive)
  let K := AddAction.stabilizer Cell s
  have all : Function.Surjective (Subtype.val : AddAction.orbit Cell s → BranchOn c false) := by
    intro x; obtain ⟨z,h⟩ := transitive c hc cop positive s x; exact ⟨⟨x,z,h⟩,rfl⟩
  let e := (AddAction.orbitEquivQuotientStabilizer Cell s).symm
  let chart : Cell ⧸ K ≃ BranchOn c false :=
    e.trans (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,all⟩)
  have follows (z : Cell) : chart (QuotientAddGroup.mk' K z)=move c hc z s :=
    AddAction.orbitEquivQuotientStabilizer_symm_apply Cell s z
  letI : Finite (Cell ⧸ K) := Finite.of_equiv (BranchOn c false) chart.symm
  have count : K.index=Nat.card (BranchOn c false) := Nat.card_congr chart
  have top := TorusCover.real_torus_cover K
  refine ⟨K,chart,?_,top.1,fun y => (top.2 y).trans count,count⟩
  intro z d
  rw [follows,follows,add_comm]
  change walk _ _ _ s=_
  rw [walk_add _ _ (commuting c hc cop positive),Equiv.Perm.mul_apply]
  exact congrArg (fun f : Equiv.Perm _ => f (move c hc z s)) (one_step c hc d)

/-- With three sheets and noncommuting monodromies, local colored graph covering
still holds but the first face circuit has length eighteen. -/
private def testMatch : Dir → Equiv.Perm (Fin 3)
  | flat => 1 | left => Equiv.swap 1 2 | up => Equiv.swap 0 1
private def testFace (x : (Bool × Fin 3) × Dir) : (Bool × Fin 3) × Dir :=
  ((!x.1.1,if x.1.1 then (testMatch x.2).symm x.1.2 else testMatch x.2 x.1.2),rotate x.2)
theorem ramified_graph_example :
    (∀ x, ((testFace x).1.1,(testFace x).2)=baseFace (x.1.1,x.2)) ∧
    (testFace^[18]) ((false,0),flat)=((false,0),flat) ∧
    (∀ i : Fin 17, (testFace^[i.val+1]) ((false,0),flat)≠((false,0),flat)) := by decide

end Toroidal.HexagonCover
