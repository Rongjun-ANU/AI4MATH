import Toroidal.CupIntersection
import Toroidal.ThomUniqueness

/-! Count actual parameter values mapping to the second curve. Subdivision
pieces either miss its core or meet it once and change sides in its collar. -/
namespace Toroidal.TransverseCount
open CategoryTheory Limits Cellular SingularCurves SingularCup CollarIntersection
open ThomUniqueness Set Convexity
open scoped Simplicial
noncomputable section
private abbrev I := unitInterval
variable {S : TopCat.{0}} {B : Type} [TopologicalSpace B] (C : Collar B S)

abbrev Hits (p : C(I,S)) := {t : I // p t ∈ C.core}

/-- A subdivision into these pieces has no crossings at its subdivision
vertices. A crossing piece has one physical hit and opposite endpoint sides. -/
def Transverse (p : C(I,S)) : Prop :=
  (∀ t, p t ∉ C.core) ∨
  ((∃! t, p t ∈ C.core) ∧ (∀ t, p t ∈ range C.chart) ∧
    ∃ (a b : B) (u v : I), p 0 = C.chart (a,u) ∧ p 1 = C.chart (b,v) ∧
      ((u < CollarDuality.center ∧ CollarDuality.center < v) ∨
       (v < CollarDuality.center ∧ CollarDuality.center < u)))

private theorem hit_cases {p : C(I,S)} (h : Transverse C p) :
    IsEmpty (Hits C p) ∨ (Subsingleton (Hits C p) ∧ Nonempty (Hits C p)) := by
  rcases h with miss|⟨⟨a,ha,unique⟩,_⟩
  · exact Or.inl ⟨fun t => miss t.val t.property⟩
  · exact Or.inr ⟨⟨fun x y => Subtype.ext ((unique _ x.property).trans (unique _ y.property).symm)⟩, ⟨a,ha⟩⟩

private theorem finite_hits {p : C(I,S)} (h : Transverse C p) : Finite (Hits C p) := by
  rcases hit_cases C h with he|⟨hs,_⟩
  · let := he; infer_instance
  · let := hs; infer_instance

/-- A normalized singular cocycle counts each actual transverse meeting. -/
theorem count_piece {τ : Cochain S 1} (ht : Closed τ) (norm : Normalized C τ)
    (p : C(I,S)) (regular : Transverse C p) :
    ev τ p = (Nat.card (Hits C p) : F₂) := by
  have miss (q : C(I,S)) (off : ∀ t, q t ∉ C.core) : ev τ q = 0 :=
    norm.1 _ (fun t => off (StdSimplex.homeomorphI t))
  rcases regular with off|cross
  · let : IsEmpty (Hits C p) := ⟨fun t => off t.val t.property⟩
    simp [miss p off]
  · obtain ⟨unique, inside, a, b, u, v, start, finish, opposite⟩ := cross
    have one : Nat.card (Hits C p) = 1 := by
      apply Nat.card_eq_one_iff_unique.mpr
      obtain ⟨t, mem, only⟩ := unique
      exact ⟨⟨fun x y => Subtype.ext ((only _ x.property).trans (only _ y.property).symm)⟩, ⟨t,mem⟩⟩
    obtain ⟨w, side, _, within⟩ := collar_primitive C τ ht 1 miss norm.2
    rw [within p inside, start, finish, one, Nat.cast_one]
    rcases opposite with ⟨lo,hi⟩|⟨lo,hi⟩
    · simp [side a u lo.ne, side b v hi.ne', lo.not_gt, hi]
    · simp [side a u hi.ne', side b v lo.ne, lo.not_gt, hi]

variable {J : Type} [Fintype J] (p : J → C(I,S))
def chain : R ⟶ (K S).X 1 := ∑ j, (Sing S).ιChainComplex (CollarDuality.edge (p j))
def curve (closed : chain p ≫ (K S).d 1 0 = 0) : H₁ S :=
  ((K S).liftCycles' (chain p) 0 rfl closed ≫ (K S).homologyπ 1) (1 : F₂)

/-- The transverse count is the normal functional on the *singular homology
class* of the first curve. The count is a cardinal of actual hits, with
multiplicity across distinct traversals. -/
theorem count_class (regular : ∀ j, Transverse C (p j)) (closed : chain p ≫ (K S).d 1 0 = 0) :
    IntersectionTrace.functional _ (closed_winding C.normalMap) (curve p closed) =
      (Nat.card (Σ j, Hits C (p j)) : F₂) := by
  obtain ⟨τ, ht, off, fibre, same⟩ := RelativeIntersection.normalized_cocycle C
  have norm : Normalized C τ := ⟨off, fun b => fibre b _ (fun _ => rfl)⟩
  let (j : J) : Finite (Hits C (p j)) := finite_hits C (regular j)
  have calcSum : ((K S).liftCycles' (chain p) 0 rfl closed ≫ (K S).homologyπ 1) ≫
      IntersectionTrace.functional τ ht = (∑ j, ev τ (p j)) • 𝟙 R := by
    change (_ ≫ (K S).homologyπ 1) ≫ ((K S).homologyι 1 ≫ _) = _
    unfold HomologicalComplex.liftCycles'
    rw [Category.assoc, ← Category.assoc ((K S).homologyπ 1), HomologicalComplex.homology_π_ι]
    simp only [HomologicalComplex.descOpcycles', ← Category.assoc,
      HomologicalComplex.liftCycles_i]
    rw [Category.assoc, HomologicalComplex.p_descOpcycles]
    simp [chain, Preadditive.sum_comp, Finset.sum_smul, ev]
  rw [← same, Nat.card_sigma, Nat.cast_sum]
  exact (congrArg (fun f : R ⟶ R => f (1 : F₂)) calcSum).trans
    (by simp [count_piece C ht norm _ (regular _)])

end
end Toroidal.TransverseCount
