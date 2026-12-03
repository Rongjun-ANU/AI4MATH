import Toroidal.ModelFace
import Toroidal.MarkedSkeleton

/-! Index the developed physical faces by the faces in the standard
lattice cover, using a distinguished up-dart on each face. -/
namespace Toroidal.ModelIndex
open Dir Rays HoneycombEuler FaceCorners HexagonCover FlatHexagons TorusCover Set Topology EmbeddedHoneycomb
noncomputable section
variable {a b : ℤ} [Fintype (X a b)] (c : Labels a b) (hc : Proper c)

def regionAt (s : BranchOn c false) := mark c hc (.inl s,Dir.up)
theorem regions (cop : IsCoprime a b) (pos : 0<nBranch c) : Function.Bijective (regionAt c hc) := by
  obtain ⟨rb,_,recB,_⟩ := HexagonalFaces.hexagons c hc cop pos
  constructor
  · intro x y eq
    have bf : (Quot.mk _ (.inl x,Dir.up) : Boundary c hc)=Quot.mk _ (.inl y,Dir.up) := rb.injective eq
    have dart : (Sum.inl x,Dir.up)=(Sum.inl y,Dir.up) := recB.injective (Prod.ext bf rfl)
    exact Sum.inl.inj (congrArg Prod.fst dart)
  · intro r
    obtain ⟨b,hr⟩ := rb.surjective r
    obtain ⟨⟨z,d⟩,hz⟩ := recB.surjective (b,false,Dir.up)
    have hb := congrArg Prod.fst hz
    have ht : projectDart (z,d)=(false,Dir.up) := congrArg Prod.snd hz
    cases z with
    | inl z =>
      obtain rfl : d=Dir.up := congrArg Prod.snd ht
      exact ⟨z,(congrArg (regionOfBoundary c hc) hb).trans hr⟩
    | inr z => exact Bool.noConfusion (congrArg Prod.fst ht)

variable (K : AddSubgroup Grid) (chart : Grid ⧸ K ≃ BranchOn c false)
variable (walk : ∀ z d, chart (QuotientAddGroup.mk' K (z+generator d))=shift c hc d (chart (QuotientAddGroup.mk' K z)))
private abbrev mk := QuotientAddGroup.mk' K
private def node (s : Bool) (x : Grid ⧸ K) : End c :=
  if s then .inr (opposite c hc .flat (chart x)) else .inl (chart x)

include walk in
private theorem moves (x : Grid ⧸ K) (d : Dir) :
    opposite c hc d (chart x)=opposite c hc .flat (chart (x+mk K (generator d))) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [←map_add,walk]; exact ((opposite c hc .flat).apply_symm_apply _).symm

include walk in
private theorem cross_node (s : Bool) (x : Grid ⧸ K) (d : Dir) :
    cross c hc d (node c hc K chart s x)=node c hc K chart (!s) (if s then x-mk K (generator d) else x+mk K (generator d)) := by
  cases s
  · exact congrArg Sum.inr (moves c hc K chart walk x d)
  · change Sum.inl ((opposite c hc d).symm ((opposite c hc .flat) (chart x)))=Sum.inl (chart (x-mk K (generator d)))
    apply congrArg Sum.inl; apply (opposite c hc d).injective
    rw [Equiv.apply_symm_apply,moves c hc K chart walk (x-mk K (generator d)),sub_add_cancel]

private def cell (i : Fin 6) : Grid :=
  if ModelFace.backward i then ModelFace.source i+generator (ModelFace.color i) else ModelFace.source i
private def flag (x : Grid ⧸ K) (i : Fin 6) : End c × Dir :=
  (node c hc K chart (ModelFace.backward i) (x+mk K (cell i)),ModelFace.color i)

include walk in
private theorem next (x : Grid ⧸ K) (i : Fin 6) : face c hc (flag c hc K chart x i)=flag c hc K chart x (i+1) := by
  have h : ∀ i : Fin 6, ModelFace.backward (i+1)= !(ModelFace.backward i) ∧
      ModelFace.color (i+1)=rotate (ModelFace.color i) ∧
      cell (i+1)=(if ModelFace.backward i then cell i-generator (ModelFace.color i) else cell i+generator (ModelFace.color i)) := by decide
  unfold flag face; simp only [cross_node c hc K chart walk,(h i).1,(h i).2.2]
  rw [(h i).2.1]
  congr 2
  cases hb : ModelFace.backward i <;> simp [hb,map_add,map_sub,add_assoc,sub_eq_add_neg]

def dart (s : BranchOn c false) (i : Fin 6) := (face c hc)^[i.val] (.inl s,Dir.up)

include walk in
private theorem orbit (x : Grid ⧸ K) (i : Fin 6) : dart c hc (chart x) i=flag c hc K chart x i := by
  have initial : flag c hc K chart x 0=(.inl (chart x),Dir.up) := by
    change ((Sum.inl (chart (x+mk K 0)) : End c),Dir.up)=_; rw [map_zero,add_zero]
  have all (n : ℕ) : (face c hc)^[n] (.inl (chart x),Dir.up)=flag c hc K chart x (Fin.ofNat 6 n) := by
    induction n with
    | zero => exact initial.symm
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,next c hc K chart walk]
      apply congrArg (flag c hc K chart x); apply Fin.ext
      change (n%6+1)%6=(n+1)%6; omega
  simpa [dart] using all i.val

include walk in
theorem names (x : Grid ⧸ K) (i : Fin 6) :
    let w := dart c hc (chart x) i
    DevelopedBoundary.namedEdge c hc w.1 w.2=(chart (x+mk K (ModelFace.source i)),ModelFace.color i) ∧
      ∀ t, DevelopedBoundary.sideTime c w.1 t=ModelFace.clock i t := by
  rw [orbit c hc K chart walk x i]
  unfold flag node cell
  cases hb : ModelFace.backward i
  · simp [hb,DevelopedBoundary.namedEdge,DevelopedBoundary.sideTime,ModelFace.clock]
  · simp only [hb,ite_true,Bool.true_eq,decide_true,Prod.mk.injEq,true_and,DevelopedBoundary.namedEdge]
    have eq := moves c hc K chart walk (x+mk K (ModelFace.source i)) (ModelFace.color i)
    rw [map_add (mk K),←add_assoc,←eq,Equiv.symm_apply_apply]
    simp [DevelopedBoundary.sideTime,ModelFace.clock,hb]

end
end Toroidal.ModelIndex
