import HomologicalSnark.TwoSided
import HomologicalSnark.DetectCrossing

/-! The lower bound for arbitrary cellular embeddings in a two-sided
surface, including embeddings given without boundary parametrizations.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits TauCeti Set Topology
open scoped Classical unitInterval
noncomputable section
namespace HomologicalSnark.SurfaceTopology.Crossing
open Singular (H₁ Hmap inclusion)
open Singular.EmbeddingFaces (Face region)
variable {X : TopCat.{0}} {U V U' V' : Set X}

open Singular (realization factorClass graphDrawing cycleSupport)
open AlternatingPairs BinarySubspaces Presentation
variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Plane X]

variable (g : realization J₂ ⟶ X)
abbrev imageClass (x : W) : H₁ X := factorClass ((graphDrawing J₂).map g) (vector x)

theorem class_add (x y : W) :
    imageClass g (x ^^^ y) = imageClass g x + imageClass g y := by
  unfold imageClass
  rw [vector_add,Singular.factorClass_add]

theorem class_eq (x y : W) :
    imageClass g (x ^^^ y) = 0 ↔ imageClass g x = imageClass g y := by
  rw [class_add]
  exact ⟨fun h => add_right_cancel (h.trans (Singular.add_self_mod_two _).symm),
    fun h => by rw [h,Singular.add_self_mod_two]⟩

def nonzero (x : F₂) : Bool := decide (x ≠ 0)

theorem nz_add : ∀ a b, nonzero (a+b) = (nonzero a ^^ nonzero b) := by decide

theorem nz_zero (x : F₂) : nonzero x = false ↔ x = 0 := by simp [nonzero]

/-- Construct the form on the ten graph coordinates. It detects exactly
the kernel of the graph map, even when the embedding is specified only
by an injection with open disk complements. -/
theorem induced_pairing (ori : TwoSided X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) :
    ∃ P : Pairing,
      (∀ x y, edge x &&& edge y = 0 → P.eval x y = false) ∧
      (∀ x, imageClass g x = 0 ↔ ∀ y, P.eval x y = false) := by
  obtain ⟨U,V,S⟩ := split_exists J₂ g inj red
  obtain ⟨f,bj,_⟩ := complete g S inj
  have z (x : W) : ∃ w, delta S.op S.oq w = project (U ∩ V) (imageClass g x) := by
    obtain ⟨a,ha⟩ := bj.surjective (project (U ∩ V) (imageClass g x))
    exact ⟨f a,ha⟩
  choose lift hl using z
  let b (x y : W) := value g S (lift x) y
  have right (x y z) : b x (y ^^^ z) = b x y + b x z := by
    unfold b value
    rw [vector_add,cross_xor]
  have left (x y z) : b (x ^^^ y) z = b x z + b y z := by
    have eq : delta S.op S.oq (lift (x ^^^ y)) = delta S.op S.oq (lift x + lift y) := by
      rw [map_add,hl,hl,hl,class_add,map_add]
    exact (value_eq g S eq z).trans (value_add ..)
  have diag (x : W) : b x x = 0 :=
    cross_support J₂ g S _ (vector x) _ (hl x) (self_off J₂ g ori inj _)
  have sym (x y : W) : b x y = b y x := by
    have q := diag (x ^^^ y)
    rw [left,right,right,diag,diag,zero_add,add_zero] at q
    exact add_right_cancel (q.trans (Singular.add_self_mod_two _).symm)
  let P : Pairing := ⟨fun x y => nonzero (b x y),fun x y => congrArg nonzero (sym x y),
    fun x => (nz_zero _).mpr (diag x),fun x y z => by rw [right,nz_add]⟩
  refine ⟨P,?_,?_⟩
  · intro x y off
    apply (nz_zero _).mpr
    apply cross_support J₂ g S _ (vector y) _ (hl x)
    have dis := Singular.disjoint_cycles J₂ g inj (vector x) (vector y) off
    obtain ⟨a,ha⟩ := Singular.cycle_support_class J₂ g (vector x)
    let A := cycleSupport J₂ g (vector x)
    let B := cycleSupport J₂ g (vector y)
    have sub : A ⊆ Bᶜ := fun _ h m => disjoint_left.mp dis h m
    let i : TopCat.of A ⟶ TopCat.of (Bᶜ : Set X) :=
      TopCat.ofHom ⟨fun p => ⟨p.val,sub p.property⟩,
        continuous_subtype_val.subtype_mk (fun p => sub p.property)⟩
    refine ⟨Hmap i a,?_⟩
    change _ = factorClass ((graphDrawing J₂).map g) (vector x)
    rw [← ha]
    have e : inclusion A = i ≫ inclusion Bᶜ := rfl
    rw [e]
    unfold Hmap
    rw [CategoryTheory.Functor.map_comp]
    rfl
  intro x
  constructor
  · intro hx y
    exact (nz_zero _).mpr (cross_zero J₂ g S (lift x) (by rw [hl,hx,map_zero]) (vector y))
  intro hx
  have q := detect g S inj (lift x) (fun y => (nz_zero _).mp (hx y))
  rw [hl,S.join] at q
  have := ChartedSpace.locallyPathConnectedSpace Plane X
  apply project_faithful (Singular.EmbeddingFaces.closed_graph_image _ _) disk
  rwa [map_zero]


/-- A sum-free cellular image of the second Blanusa snark cannot occur at
ambient first Betti number six or below on a two-sided surface. -/
theorem second_low_betti (ori : TwoSided X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (small : Module.finrank F₂ (H₁ X) ≤ 6) :
    ∃ a b c : blanusaTwo.Cycle, blanusaTwo.Factor a.val ∧ blanusaTwo.Factor b.val ∧
      blanusaTwo.Factor c.val ∧
      factorClass ((graphDrawing J₂).map g) a + factorClass ((graphDrawing J₂).map g) b =
        factorClass ((graphDrawing J₂).map g) c := by
  obtain ⟨_,fin,_⟩ := Singular.blanusa_embedding_betti (.inr rfl) J₂ g inj disk
  haveI : Finite (H₁ X) := Module.finite_of_finite F₂
  have card := Nat.card_congr (Module.finBasis F₂ (H₁ X)).equivFun.toEquiv
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod] at card
  have le : Nat.card (H₁ X) ≤ 64 := card.le.trans (Nat.pow_le_pow_right (by decide) small)
  obtain ⟨P,sep,ker⟩ := induced_pairing g ori inj disk
  have xor (u v : BinarySubspaces.V) : imageClass g (up (u ^^^ v)) = 0 ↔
      imageClass g (up u) = imageClass g (up v) := by
    rw [show up (u ^^^ v) = up u ^^^ up v from BitVec.setWidth_xor,class_eq]
  obtain ⟨vs,len,ind,zero⟩ := kernel_triple (fun u => imageClass g (up u)) le xor
  suffices f : ∃ z : blanusaTwo.Cycle, blanusaTwo.Forbidden z.val ∧
      factorClass ((graphDrawing J₂).map g) z = 0 by
    obtain ⟨z,⟨a,b,c,ha,hb,hc,eq⟩,hz⟩ := f
    let u : blanusaTwo.Cycle := ⟨a,ha.isCycle⟩
    let v : blanusaTwo.Cycle := ⟨b,hb.isCycle⟩
    let w : blanusaTwo.Cycle := ⟨c,hc.isCycle⟩
    have same : cycleSum (cycleSum u v) w = z := Subtype.ext eq
    rw [← same,Singular.factorClass_add,Singular.factorClass_add] at hz
    exact ⟨u,v,w,ha,hb,hc,add_right_cancel (hz.trans (Singular.add_self_mod_two _).symm)⟩
  by_contra no
  let s := mask (sums vs)
  have dim : IsSubspaceOfDim BlanusaCensus.second.pool s 3 := by
    refine ⟨vs,len,ind,?_,rfl⟩
    intro v m
    apply (BlanusaCensus.second_coordinates.allowed _).mpr
    intro bad
    exact no ⟨vector (up v),by change blanusaTwo.Forbidden (edge _); rwa [edge_up],zero v m⟩
  obtain ⟨v,hv,h⟩ := radical P sep dim
    (fun u m => (ker _).mp (zero u ((has_mask _ _).mp m)))
  exact no ⟨vector (up v),by change blanusaTwo.Forbidden (edge _); rwa [edge_up],(ker _).mpr h⟩

theorem second_genus (ori : TwoSided X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (sf : ∀ a b c : blanusaTwo.Cycle, blanusaTwo.Factor a.val → blanusaTwo.Factor b.val →
      blanusaTwo.Factor c.val →
      factorClass ((graphDrawing J₂).map g) a + factorClass ((graphDrawing J₂).map g) b ≠
        factorClass ((graphDrawing J₂).map g) c)
    {r : ℕ} (genus : Module.finrank F₂ (H₁ X) = 2*r) :
    2*r + Nat.card (Face (range g)) = 11 ∧ (r = 4 ∨ r = 5) := by
  obtain ⟨_,_,b⟩ := Singular.blanusa_embedding_betti (.inr rfl) J₂ g inj disk
  have large : ¬ Module.finrank F₂ (H₁ X) ≤ 6 := by
    intro small
    obtain ⟨a,d,c,ha,hd,hc,eq⟩ := second_low_betti g ori inj disk small
    exact sf a d c ha hd hc eq
  refine ⟨?_,?_⟩
  · rw [← genus]
    exact b
  · have h : 2*r + Nat.card (Face (range g)) = 11 := by rw [← genus]; exact b
    omega

theorem second_handles (ori : TwoSided X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (sf : ∀ a b c : blanusaTwo.Cycle, blanusaTwo.Factor a.val → blanusaTwo.Factor b.val →
      blanusaTwo.Factor c.val →
      factorClass ((graphDrawing J₂).map g) a + factorClass ((graphDrawing J₂).map g) b ≠
        factorClass ((graphDrawing J₂).map g) c)
    {r : ℕ} (D : PolygonSchema X (CellularBetti.handleWord r)) :
    2*r + Nat.card (Face (range g)) = 11 ∧ (r = 4 ∨ r = 5) :=
  second_genus g ori inj disk sf D.handles.2

end HomologicalSnark.SurfaceTopology.Crossing
end
