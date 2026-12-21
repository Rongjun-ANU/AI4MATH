/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Polyhedra
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! Affine tests for a finite page. Eliminate a bounded parameter by
moving it down to zero or to the first active lower constraint. This
also works when the two spanning vectors are dependent. -/

namespace JFlat.PL.Cuts
noncomputable section
open Set
open scoped Classical

abbrev Test (E : Type) [AddCommGroup E] [Module ℝ E] := E →ᵃ[ℝ] ℝ
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def meet (L : Finset (Test E)) : Set E := {x | ∀ f ∈ L, 0 ≤ f x}

inductive Region : Set E → Prop
  | empty : Region ∅
  | piece (L : Finset (Test E)) : Region (meet L)
  | join {S T : Set E} : Region S → Region T → Region (S ∪ T)

variable {S T : Set E}

theorem Region.inter (a : Region S) (b : Region T) : Region (S ∩ T) := by
  induction a with
  | empty => rw [empty_inter]; exact .empty
  | join _ _ i j => rw [union_inter_distrib_right]; exact .join i j
  | piece L =>
    induction b with
    | empty => rw [inter_empty]; exact .empty
    | join _ _ i j => rw [inter_union_distrib_left]; exact .join i j
    | piece K =>
      have e : meet L ∩ meet K = meet (L ∪ K) := by
        ext x
        simp only [meet,mem_inter_iff,mem_ofPred_eq,Finset.mem_union]
        grind
      rw [e]
      exact .piece _

theorem Region.nonneg (f : Test E) : Region {x | 0 ≤ f x} := by
  simpa [meet] using (Region.piece {f})

theorem Region.le (f g : Test E) : Region {x | f x ≤ g x} := by
  simpa [sub_nonneg] using (Region.nonneg (g-f))

theorem Region.eq (f g : Test E) : Region {x | f x = g x} := by
  convert (Region.le f g).inter (Region.le g f) using 1
  ext
  simp [le_antisymm_iff]

theorem Region.unit (f : Test E) : Region {x | PL.unit (f x)} := by
  exact (Region.nonneg f).inter (Region.le f (AffineMap.const ℝ _ 1))

theorem Region.union {ι : Type} (I : Finset ι) (A : ι → Set E)
    (h : ∀ i ∈ I, Region (A i)) : Region (⋃ i ∈ I, A i) := by
  induction I using Finset.induction_on with
  | empty => simp; exact .empty
  | @insert i I _ ih =>
    rw [Finset.set_biUnion_insert]
    exact .join (h _ (by simp)) (ih fun j b => h _ (by simp [b]))

def slope (f : Test (E × ℝ)) := f.linear (0,1)

def root (f : Test (E × ℝ)) : Test E :=
  (-(slope f)⁻¹) • (f.comp ((AffineMap.id ℝ E).prod (AffineMap.const ℝ E 0)))

theorem at_height (f : Test (E × ℝ)) (x : E) (t : ℝ) :
    f (x,t) = t * slope f + f (x,0) := by
  have e : (x,t) = t • ((0,1) : E × ℝ) +ᵥ (x,(0:ℝ)) := by
    simp [Prod.smul_mk, vadd_eq_add]
  conv_lhs => rw [e,AffineMap.map_vadd,map_smul]
  rfl

theorem at_root (f : Test (E × ℝ)) (x : E) (h : 0 < slope f) : f (x,root f x) = 0 := by
  rw [at_height]
  change (-(slope f)⁻¹ * f (x,0)) * slope f + f (x,0) = 0
  field_simp
  ring

def candidates (L : Finset (Test (E × ℝ))) : Finset (Test E) :=
  insert (AffineMap.const ℝ E 0) (L.image root)

theorem reduce (L : Finset (Test (E × ℝ))) (x : E) {t : ℝ} (m : PL.unit t)
    (a : (x,t) ∈ meet L) :
    ∃ g ∈ candidates L, PL.unit (g x) ∧ (x,g x) ∈ meet L := by
  let I := (candidates L).filter (fun g => g x ≤ t)
  have z : AffineMap.const ℝ E 0 ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _, m.1⟩
  obtain ⟨g, k, j⟩ := Finset.exists_max_image I (fun g => g x) ⟨_,z⟩
  obtain ⟨b,u⟩ := Finset.mem_filter.mp k
  refine ⟨g,b,⟨j _ z,u.trans m.2⟩,?_⟩
  intro f e
  have v := a f e
  rw [at_height] at v ⊢
  rcases le_or_gt (slope f) 0 with h|h
  · linarith [mul_le_mul_of_nonpos_right u h]
  have q := at_root f x h
  rw [at_height] at q
  have r : root f x ≤ t := le_of_mul_le_mul_right (by linarith) h
  have p : root f ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem root e),r⟩
  linarith [mul_le_mul_of_nonneg_right (j _ p) h.le]

def shadow (A : Set (E × ℝ)) : Set E := {x | ∃ t, PL.unit t ∧ (x,t) ∈ A}

theorem Region.shadow {A : Set (E × ℝ)} (d : Region A) : Region (Cuts.shadow A) := by
  induction d with
  | empty => simp [Cuts.shadow]; exact .empty
  | @join S T _ _ i j =>
    have e : Cuts.shadow (S ∪ T) = Cuts.shadow S ∪ Cuts.shadow T := by
      ext
      simp only [Cuts.shadow,mem_ofPred_eq,mem_union]
      grind
    rw [e]
    exact .join i j
  | piece L =>
    let K := fun g : Test E => L.image fun f => f.comp ((AffineMap.id ℝ E).prod g)
    have k (g : Test E) (x : E) : x ∈ meet (K g) ↔ (x,g x) ∈ meet L := by
      simp [meet,K]
    let D := fun g : Test E => {x | PL.unit (g x)} ∩ meet (K g)
    have e : Cuts.shadow (meet L) = ⋃ g ∈ candidates L, D g := by
      ext x
      simp only [D,Cuts.shadow,mem_iUnion,mem_inter_iff,mem_ofPred_eq,k]
      constructor
      · rintro ⟨_,u,v⟩
        obtain ⟨g,e,a,b⟩ := reduce L x u v
        exact ⟨g,e,a,b⟩
      · rintro ⟨g,_,u,v⟩
        exact ⟨g x,u,v⟩
    rw [e]
    exact .union _ D fun g _ => (Region.unit g).inter (.piece _)

abbrev Param := (Space × ℝ) × ℝ

def x₁ : Test Param := AffineMap.fst.comp (AffineMap.fst.comp AffineMap.fst)
def x₂ : Test Param := AffineMap.fst.comp
  (AffineMap.snd.comp (AffineMap.fst.comp AffineMap.fst))
def x₃ : Test Param := AffineMap.snd.comp
  (AffineMap.snd.comp (AffineMap.fst.comp AffineMap.fst))
def s : Test Param := AffineMap.snd.comp AffineMap.fst
def t : Test Param := AffineMap.snd

def coord (a v w : ℝ) : Test Param := AffineMap.const ℝ _ a + v • s + w • t

theorem at_coord (a v w : ℝ) (x : Space) (u r : ℝ) :
    coord a v w ((x,u),r) = a + u*v + r*w := by
  change a + v*u + w*r = _
  ring

theorem page (p v w : Space) (b : Bool) : Region (face p v w b) := by
  let c := if b then s else t
  have j := (((Region.eq (coord p.1 v.1 w.1) x₁).inter
    (Region.eq (coord p.2.1 v.2.1 w.2.1) x₂)).inter
    (Region.eq (coord p.2.2 v.2.2 w.2.2) x₃)).inter (Region.le t c)
  convert j.shadow.shadow using 1
  ext x
  cases b <;>
    simp only [face,shadow,mem_ofPred_eq,mem_inter_iff,at_coord,affinePoint,Prod.ext_iff,
      c, Bool.false_eq_true, ite_true, ite_false, x₁,x₂,x₃,s,t,AffineMap.comp_apply,
      AffineMap.coe_fst,AffineMap.coe_snd] <;> grind

end
end JFlat.PL.Cuts
