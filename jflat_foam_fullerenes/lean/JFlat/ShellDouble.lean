/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellFoam

/-! Every collared PL arrow with empty source admits a closed extension.
First insert identity cylinders at both ends. Then double across the
upper plane. The prescribed boundary and all dots are retained. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology Filter
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z T U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]

namespace Scene
open Local (Ordinary)
variable {x : Space} {F G : WebEnd} {a : Scene} {L : Set Plane}

def turnOver : Space ≃ₜ Space where
  toFun := PL.axis 2 (-1)
  invFun := PL.axis 2 (-1)
  left_inv x := by ext <;> simp [PL.axis,xy,atLevel,PL.up]
  right_inv x := by ext <;> simp [PL.axis,xy,atLevel,PL.up]
  continuous_toFun := by unfold PL.axis xy atLevel PL.up; fun_prop
  continuous_invFun := by unfold PL.axis xy atLevel PL.up; fun_prop

theorem turn_height (x : Space) : PL.up (turnOver x) = 2 - PL.up x := by
  simp [turnOver,PL.axis,PL.up,atLevel,sub_eq_add_neg]

def doubleSet (S : Set Space) := S ∪ turnOver '' S

theorem double_wires (p : Wires S) : Wires (doubleSet S) := by
  apply p.join
  induction p with
  | nil => rw [image_empty]; exact .nil
  | cons q _ ih =>
    obtain ⟨x,y,rfl⟩ := q
    have e : turnOver '' Between x y = Between (turnOver x) (turnOver y) := by
      rw [Between,Between,image_image]
      apply EqOn.image_eq
      intro s _
      ext <;> simp [turnOver,PL.axis,PL.Cone.ray,PL.up,xy,atLevel]
      ring
    rw [image_union,e]
    exact .cons ⟨_,_,rfl⟩ ih

theorem low_part (s : S ⊆ slab) (h : PL.up x ≤ 1) :
    x ∈ S ↔ x ∈ doubleSet S := by
  refine ⟨Or.inl,?_⟩
  rintro (m|⟨z,m,rfl⟩)
  · exact m
  rw [turn_height] at h
  have e : PL.up z = 1 := by linarith [show PL.up z ≤ 1 from (s m).2]
  have i : turnOver z = z := by
    change atLevel (xy z) (2 + -1 * PL.up z) = z
    rw [show 2 + -1 * PL.up z = PL.up z by linarith]
    rfl
  rwa [i]

theorem slice (s : S ⊆ slab) : doubleSet S ∩ slab = S := by
  exact Subset.antisymm (fun _ m => (low_part s m.2.2).mpr m.1)
    (fun _ m => ⟨.inl m,s m⟩)

theorem flip_part (s : S ⊆ slab) (h : PL.up x ≤ 1) :
    x ∈ S ↔ turnOver x ∈ doubleSet S := by
  rw [low_part s h]
  have e : turnOver (turnOver x) = x := turnOver.symm_apply_apply x
  simp only [doubleSet,mem_union,turnOver.injective.mem_set_image]
  have a : x ∈ turnOver '' S ↔ turnOver x ∈ S := by
    constructor
    · rintro ⟨y,h,rfl⟩
      rwa [show turnOver (turnOver y) = y from turnOver.symm_apply_apply _]
    · exact fun m => ⟨_,m,e⟩
  rw [a,or_comm]

theorem double_top (s : S ⊆ slab) (c : Collar true (1/4) S L)
    (h : PL.up x ∈ Ioo (3/4:ℝ) (5/4)) : x ∈ doubleSet S ↔ xy x ∈ L := by
  rcases le_total (PL.up x) 1 with i|i
  · rw [← low_part s i]
    exact c _ ⟨by linarith [h.1],i⟩ (by change 1-PL.up x ≤ _; linarith [h.1])
  have j : PL.up (turnOver x) ≤ 1 := by rw [turn_height]; linarith
  have m : turnOver (turnOver x) = x := turnOver.symm_apply_apply x
  have e := flip_part s j
  rw [m] at e
  rw [← e]
  exact c _ ⟨by rw [turn_height]; linarith [h.2],j⟩
    (by change 1-PL.up (turnOver x) ≤ _; rw [turn_height]; linarith [h.2])

theorem top_band (s : S ⊆ slab) (c : Collar true (1/4) S L) (h : PL.up x = 1/2) :
    ∀ᶠ y in 𝓝 x, y ∈ bandAt L ↔ slideBy (1/2) y ∈ doubleSet S := by
  have m : PL.up x ∈ Ioo (1/4:ℝ) (3/4) := by rw [h]; norm_num
  filter_upwards [in_slab (show PL.up x ∈ Ioo (0:ℝ) 1 by rw [h]; norm_num),
    level.continuousAt (isOpen_Ioo.mem_nhds m)] with y b d
  have t : PL.up (slideBy (1/2) y) ∈ Ioo (3/4:ℝ) (5/4) := by
    change PL.up y + 1/2 ∈ Ioo _ _
    exact ⟨by linarith [d.1],by linarith [d.2]⟩
  rw [double_top s c t]
  exact and_iff_right b

theorem double_ordinary (f : Foam a) (u : Foam (cylinder F))
    (b : ∀ x ∈ a.body, 0 < PL.up x)
    (p : Collar true (1/4) a.body F.1) (q : Collar true (1/4) a.seam F.2)
    (m : x ∈ doubleSet a.body) : Ordinary (doubleSet a.body) (doubleSet a.seam) x := by
  by_cases t : PL.up x = 1
  · let y := atLevel (xy x) (1/2)
    have i : PL.up y = 1/2 := rfl
    have j : slideBy (1/2) y = x := by
      change atLevel (xy x) (1/2+1/2) = x
      rw [show (1:ℝ)/2+1/2 = PL.up x by linarith]; rfl
    have v := top_band a.inside p i
    have o := u.ordinary y (v.self_of_nhds.mpr (j.symm ▸ m)) (by rw [i]; norm_num)
    exact j ▸ carry o (slideBy (1/2)) v (top_band a.graph q i).self_of_nhds
  rcases m with k|⟨y,k,rfl⟩
  · have l := lt_of_le_of_ne (show PL.up x ≤ 1 from (a.inside k).2) t
    refine carry (f.ordinary _ k ⟨b _ k,l⟩) (Homeomorph.refl _) ?_ (low_part a.graph l.le)
    filter_upwards [level.continuousAt (isOpen_Iio.mem_nhds (show PL.up x ∈ Iio (1:ℝ) from l))] with z d
    exact low_part a.inside (le_of_lt d)
  rw [turn_height] at t
  have l : PL.up y < 1 := lt_of_le_of_ne (a.inside k).2 (fun e => t (by linarith))
  refine carry (f.ordinary _ k ⟨b _ k,l⟩) turnOver ?_ (flip_part a.graph l.le)
  filter_upwards [level.continuousAt (isOpen_Iio.mem_nhds (show PL.up y ∈ Iio (1:ℝ) from l))] with z d
  exact flip_part a.inside (le_of_lt d)


theorem close (f : Foam a) (u : Foam (cylinder (webEnd P W)))
    (b : ∀ x ∈ a.body, 1/4 ≤ PL.up x)
    (p : Collar true (1/4) a.body (Prescribed.view P all)) (q : Collar true (1/4) a.seam W) :
    Extension P W a.body a.seam (a.body \ a.seam) (doubleSet a.body) (doubleSet a.seam) := by
  have v : PL.Polyhedral (doubleSet a.body) := .join f.flat (f.flat.axis_image 2 (-1))
  refine ⟨v,(PL.Cone.uniform v 0).1,double_wires f.wires,
    union_subset_union f.internal (image_mono f.internal),
    fun x m => double_ordinary f u (fun _ t => lt_of_lt_of_le (by norm_num) (b _ t)) p q m,
    slice a.inside,slice a.graph,?_,fun _ h => double_top a.inside p h,
    fun _ h => double_top a.graph q h,rfl,f.flat,f.wires⟩
  intro x h t
  exact h.2.not_ge (b _ ((low_part a.inside (show PL.up x ≤ 1 by linarith [h.2])).mpr t))

theorem promote (f : Foam a)
    (e : Extension P W a.body a.seam (a.body \ a.seam) S Z) :
    ∃ B : Representative P W, scene B = a := by
  let l : List ↥(a.body \ a.seam) := a.dots.attach.map
    (fun x => ⟨x.val,(a.valid _ x.property).1⟩)
  have m : l.map Subtype.val = a.dots := by
    unfold l
    rw [List.map_map]
    exact List.attach_map_subtype_val a.dots
  have d : l.Nodup := List.Nodup.of_map Subtype.val (by rw [m]; exact f.distinct)
  have h : ∀ x ∈ l, PL.up x.val ∈ Ioo (0:ℝ) 1 := by
    intro x t
    exact (a.valid _ (m ▸ List.mem_map_of_mem (f:=Subtype.val) t)).2
  refine ⟨⟨_,_,_,⟨_,_,e⟩,l,d,h⟩,?_⟩
  change Scene.mk a.body a.seam (l.map Subtype.val) _ _ _ = a
  cases a
  simp only [m]

/-- On the top quarter the new support is exactly a product.
On the lower quarter it is empty. -/
def extendSet (S : Set Space) (L : Set Plane) :=
  paste (paste (bandAt ∅) S) (bandAt L)

theorem extend_floor (x : Space) (h : x ∈ extendSet S L) (s : S ⊆ slab) :
    1/4 ≤ PL.up x := by
  rcases h with ⟨y,(⟨z,k,rfl⟩|⟨z,k,rfl⟩),rfl⟩|⟨y,k,rfl⟩
  · exact k.2.elim
  · rw [high,high]
    linarith [show 0 ≤ PL.up z from (s k).1]
  · rw [high]
    linarith [show 0 ≤ PL.up y from k.1.1]

theorem extend_roof (s : S ⊆ slab) (L : Set Plane) :
    Collar true (1/4) (extendSet S L) L := by
  intro x m k
  change 1-PL.up x ≤ 1/4 at k
  have h : (half 1).symm x ∈ slab := by
    change PL.up ((half 1).symm x) ∈ Icc (0:ℝ) 1
    rw [low]
    exact ⟨by linarith,by linarith [show PL.up x ≤ 1 from m.2]⟩
  have e := upper (T:=bandAt L) (paste_slab (S:=bandAt ∅) (fun _ b => b.1) s)
    (show 0 < PL.up ((half 1).symm x) by rw [low]; linarith)
  rw [Homeomorph.apply_symm_apply] at e
  exact e.symm.trans (and_iff_right h)

theorem complete (f : Foam a) (u : Foam (cylinder (webEnd P W)))
    (p : EdgeAt false a emptyEnd) (q : EdgeAt true a (webEnd P W)) :
    ∃ B : Representative P W, Related a (scene B) := by
  let b := (cylinder emptyEnd).stack a
  have k : Foam b := empty.stack f (tube _ _) p empty
  have g : EdgeAt true b (webEnd P W) := q.top _
  let c := b.stack (cylinder (webEnd P W))
  have t : Foam c := k.stack u g (tube _ _) u
  have eq : Related a c := Related.trans (b:=b) p.unit g.unit
  obtain ⟨B,j⟩ := promote t (close t u (fun x m => extend_floor
    (S:=a.body) (L:=Prescribed.view P all) x m a.inside)
    (extend_roof a.inside _) (extend_roof a.graph _))
  exact ⟨B,by rw [j]; exact eq⟩

end Scene

theorem onto (p : Prescribed.Plan P) (g : W.Finite) (A : Representative P W) :
    Function.Surjective (embed p g A) := by
  intro Y
  obtain ⟨a,f,i,j,t⟩ := Y.property
  obtain ⟨B,b⟩ := Scene.complete f (Scene.boundary A p g) i j
  refine ⟨Quot.mk full B,Subtype.ext (Subtype.ext ?_)⟩
  exact (Quot.sound b).symm.trans t

/-- The full continuous quotient is exactly the space of ordinary
collared arrows from the empty object to this prescribed boundary. -/
def arrowEquiv (p : Prescribed.Plan P) (g : W.Finite) (A : Representative P W) :
    FullClass P W ≃ Scene.Arrow source (target p g A) :=
  Equiv.ofBijective (embed p g A) ⟨(embed p g A).injective,onto p g A⟩

def arrowValue (t : HomeoEuler) (p : Prescribed.Plan P) (g : W.Finite)
    (A : Representative P W) (w : Web) (c : Paint) (s : Specialization K)
    (X : Scene.Arrow source (target p g A)) : K :=
  fullValue t w c s ((arrowEquiv p g A).symm X)

theorem arrowValue_mk (t : HomeoEuler) (p : Prescribed.Plan P) (g : W.Finite)
    (A B : Representative P W) (w : Web) (c : Paint) (s : Specialization K) :
    arrowValue t p g A w c s (embed p g A (Quot.mk full B)) = B.value w c s := by
  change fullValue t w c s ((arrowEquiv p g A).symm (arrowEquiv p g A (Quot.mk full B))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
