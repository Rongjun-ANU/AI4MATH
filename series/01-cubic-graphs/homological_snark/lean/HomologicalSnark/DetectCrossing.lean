import HomologicalSnark.GraphCrossing

/-! Ten probes detect every relative one-class for the second Blanusa
graph. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits TauCeti Set Topology
open scoped Classical unitInterval
noncomputable section
namespace HomologicalSnark.SurfaceTopology.Crossing
open Singular (H₁ Hmap inclusion)
open Singular.EmbeddingFaces (Face region)
variable {X : TopCat.{0}} {U V U' V' : Set X}

open Singular (realization factorClass graphDrawing)
open AlternatingPairs (W vector)
open Presentation

abbrev J₂ := secondIncidence
abbrev Wt := Fin 10 → F₂

def chord (i : Fin 10) : Fin 27 := ![0,1,2,3,4,6,13,14,15,17] i
def red := Finset.univ.image chord

def probe (i : Fin 10) : W := ![789,415,943,162,270,940,685,351,264,626] i

def mark : Fin 18 → Option (Fin 10) :=
  ![some 2,some 0,none,some 1,none,some 3,some 5,none,none,some 4,some 6,none,some 7,
    some 8,none,none,none,some 9]

def paint (a : Wt) (v : Vertices blanusaTwo) : F₂ :=
  ((mark v).map a).getD 0

theorem probe_read (a : Wt) (i : Fin 10) :
    cross J₂ red (paint a) (vector (probe i)) = a i := by
  have inj : Function.Injective chord := by unfold Function.Injective; decide +kernel
  have bits : ∀ j k, (vector (probe k)).val.getLsbD (chord j).val = decide (j = k) :=
    by decide +kernel
  have labels : ∀ j,
      (mark (J₂.ends (chord j) 0) = some j ∧ mark (J₂.ends (chord j) 1) = none) ∨
      (mark (J₂.ends (chord j) 1) = some j ∧ mark (J₂.ends (chord j) 0) = none) :=
    by decide +kernel
  rw [cross,red,Finset.sum_image inj.injOn]
  simp only [bits,decide_eq_true_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rcases labels i with ⟨l,r⟩|⟨l,r⟩ <;> simp [paint,l,r]

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Plane X]

variable (g : realization J₂ ⟶ X) (S : Split J₂ g red U V)
abbrev value (z : Rel (U ∪ V) 2) (x : W) :=
  cross J₂ red (readVertices _ S.node_off z) (vector x)

theorem value_add (z w : Rel (U ∪ V) 2) (x : W) :
    value g S (z+w) x = value g S z x + value g S w x := by
  unfold value
  rw [map_add,cross_add]

theorem value_eq {z w : Rel (U ∪ V) 2} (e : delta S.op S.oq z = delta S.op S.oq w) (x : W) :
    value g S z x = value g S w x := by
  have eq : delta S.op S.oq (z+w) = 0 := by rw [map_add,e,Singular.add_self_mod_two]
  have h : value g S (z+w) x = 0 := cross_zero J₂ g S _ eq _
  rw [value_add] at h
  exact add_right_cancel (h.trans (Singular.add_self_mod_two _).symm)

theorem complete (inj : Function.Injective g) :
    ∃ f : Wt → Rel (U ∪ V) 2, Function.Bijective (fun a => delta S.op S.oq (f a)) ∧
      ∀ a i, value g S (f a) (probe i) = a i := by
  let D := Singular.embeddedCells J₂.ends g inj (Edmonds.loopless J₂)
  have h (a : Wt) := supply (p := node J₂ g) D.vertex_inj S.node_off S.meet (paint a)
  choose f hf using h
  have test (a : Wt) (i : Fin 10) : value g S (f a) (probe i) = a i := by
    have eq : readVertices _ S.node_off (f a) = paint a := funext (hf a)
    unfold value
    rw [eq,probe_read]
  let F (a : Wt) := delta S.op S.oq (f a)
  have mono : Function.Injective F := by
    intro a b e
    funext i
    exact (test a i).symm.trans ((value_eq g S (z := f a) (w := f b) e _).trans (test b i))
  have v : Nonempty (Vertices blanusaTwo) := ⟨⟨0,by decide⟩⟩
  obtain ⟨fin,le⟩ := split_bound J₂ g S inj Singular.Rotation.second_connected (by decide)
  have inst : Finite (Rel (U ∩ V) 1) := Module.finite_of_finite F₂
  have eq : Nat.card Wt = Nat.card (Rel (U ∩ V) 1) := by
    apply Nat.le_antisymm (Nat.card_le_card_of_injective F mono)
    have sz : Nat.card Wt = 1024 := by
      unfold Wt
      rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]
      rfl
    exact le.trans_eq sz.symm
  exact ⟨f,(Nat.bijective_iff_injective_and_card F).mpr ⟨mono,eq⟩,test⟩

theorem detect (inj : Function.Injective g) (z : Rel (U ∪ V) 2)
    (hz : ∀ y, value g S z y = 0) : delta S.op S.oq z = 0 := by
  obtain ⟨f,hf,test⟩ := complete g S inj
  obtain ⟨a,ha⟩ := hf.surjective (delta S.op S.oq z)
  obtain ⟨b,hb⟩ := hf.surjective (delta S.op S.oq 0)
  change delta S.op S.oq (f a) = _ at ha
  change delta S.op S.oq (f b) = _ at hb
  have same : a = b := by
    funext i
    rw [← test a,← test b,value_eq g S ha,value_eq g S hb,hz]
    simp [value,cross]
  rw [← ha,same,hb,map_zero]

end HomologicalSnark.SurfaceTopology.Crossing
end
