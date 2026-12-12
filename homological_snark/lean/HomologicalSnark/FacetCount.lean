import HomologicalSnark.ShoreLattices
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A finite positive-cone proof of the large-order step of the Petersen graph
lemma in Abdi and Silina, *Integral bases, perfect matchings, and the Petersen
graph*, §2 (arXiv:2508.15602). Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open Module
namespace FacetCount

/- The support of a nonnegative linear functional is the complement of its
zero face on the vertex set. Minimal nonempty supports thus encode facets. -/
section FiniteRows
variable {α : Type}
local notation "U" => (Finset.univ : Finset α)
variable {W : Submodule ℝ (α → ℝ)} {D A B C : Finset α} {x y : α → ℝ}

private def supp (D : Finset α) (x : α → ℝ) := D.filter fun i => 0 < x i

private structure Rep (W : Submodule ℝ (α → ℝ)) (D A : Finset α) (x : α → ℝ) : Prop where
  mem : x ∈ W
  nonneg : ∀ i ∈ D, 0 ≤ x i
  support : supp D x = A

private def Live (W : Submodule ℝ (α → ℝ)) (D A : Finset α) :=
  A.Nonempty ∧ ∃ x, Rep W D A x

private structure Ray (W : Submodule ℝ (α → ℝ)) (D A : Finset α) : Prop where
  live : Live W D A
  minimal : ∀ T ⊆ A, Live W D T → A ⊆ T

private def rays [Fintype α] (W : Submodule ℝ (α → ℝ)) (D : Finset α) :=
  Finset.univ.filter fun A => Ray W D A

private theorem Rep.iff_mem (h : Rep W D A x) (i) : i ∈ A ↔ i ∈ D ∧ 0 < x i := by
  rw [← h.support, supp, Finset.mem_filter]

private theorem Rep.zero (h : Rep W D A x) (i) (hi : i ∈ D) (ha : i ∉ A) : x i = 0 :=
  le_antisymm (le_of_not_gt fun p => ha ((h.iff_mem i).mpr ⟨hi,p⟩)) (h.nonneg i hi)

private theorem Rep.sub (h : Rep W D A x) : A ⊆ D := fun i hi => ((h.iff_mem i).mp hi).1

private theorem Rep.pos (h : Rep W D A x) (i) (hi : i ∈ A) : 0 < x i := ((h.iff_mem i).mp hi).2

private theorem Ray.sub (h : Ray W D A) : A ⊆ D := by
  obtain ⟨_,hx⟩ := h.live.2
  exact hx.sub

private theorem Ray.anti (h : Ray W D A) (k : Ray W D B) (ab : A ⊆ B) : A = B :=
  Finset.Subset.antisymm ab (k.minimal _ ab h.live)

private theorem in_rays [Fintype α] : A ∈ rays W D ↔ Ray W D A := by simp [rays]

private theorem has_ray [Fintype α] (h : Live W D A) : ∃ B ⊆ A, Ray W D B := by
  let choices := Finset.univ.filter (fun B => B ⊆ A ∧ Live W D B)
  have start : A ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.refl _,h⟩
  obtain ⟨B,hB,minimal⟩ := Finset.exists_min_image choices Finset.card ⟨A,start⟩
  obtain ⟨sub,live⟩ := (Finset.mem_filter.mp hB).2
  refine ⟨B,sub,live,fun T ht l => ?_⟩
  have le := minimal T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht.trans sub,l⟩)
  exact (Finset.eq_of_subset_of_card_le ht le).symm.subset

private theorem ratio (ne : A.Nonempty) (y : α → ℝ) (p : ∀ i ∈ A, 0 < y i) (x : α → ℝ) :
    ∃ c : ℝ, (∀ i ∈ A, 0 ≤ x i - c * y i) ∧ ∃ j ∈ A, x j - c * y j = 0 := by
  obtain ⟨j,hj,min⟩ := Finset.exists_min_image A (fun i => x i / y i) ne
  exact ⟨x j / y j,fun i hi => sub_nonneg.mpr ((le_div_iff₀ (p i hi)).mp (min i hi)),
    j,hj,sub_eq_zero.mpr (div_mul_cancel₀ _ (p j hj).ne').symm⟩

/-- Restricting to a minimal support leaves a single linear direction.
The vector being restricted may have either sign. -/
private theorem proportional (ha : Ray W D A) (hy : Rep W D A y)
    (hx : x ∈ W) (off : ∀ i ∈ D, i ∉ A → x i = 0) :
    ∃ c : ℝ, ∀ i ∈ D, x i = c * y i := by
  obtain ⟨c,nn,j,hj,z⟩ := ratio ha.live.1 y hy.pos x
  let u := x - c • y
  have van (i) (hi : i ∈ D) (out : i ∉ A) : u i = 0 := by
    simp [u,off i hi out,hy.zero i hi out]
  have rep : Rep W D (supp D u) u := by
    refine ⟨W.sub_mem hx (W.smul_mem _ hy.mem),fun i hi => ?_,rfl⟩
    by_cases mem : i ∈ A
    · exact nn i mem
    · exact (van i hi mem).ge
  have sub : supp D u ⊆ A := by
    intro i hu
    by_contra n
    exact (rep.pos _ hu).ne' (van i (rep.sub hu) n)
  refine ⟨c,fun i hi => ?_⟩
  apply sub_eq_zero.mp
  change u i = 0
  by_contra n
  have hit : i ∈ supp D u := (rep.iff_mem _).mpr ⟨hi,lt_of_le_of_ne (rep.nonneg _ hi) (Ne.symm n)⟩
  exact (rep.pos j (ha.minimal _ sub ⟨⟨i,hit⟩,u,rep⟩ hj)).ne' z

private def Generated (W : Submodule ℝ (α → ℝ)) : Prop :=
  ∀ T : Submodule ℝ (α → ℝ), (∀ x ∈ W, (∀ i, 0 ≤ x i) → x ∈ T) → W ≤ T

variable [Fintype α]

/-- Cancel the smallest nonnegative ratio on a minimal support.
The remaining positive support is strictly smaller. -/
private theorem decompose (T : Submodule ℝ (α → ℝ))
    (base : ∀ x ∈ W, (∀ i ∈ D, x i = 0) → x ∈ T)
    (selected : ∀ B, Ray W D B → ∃ y ∈ T, Rep W D B y)
    (hx : Rep W D A x) : x ∈ T := by
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    by_cases ne : A.Nonempty
    · obtain ⟨B,hb,ray⟩ := has_ray (W:=W) (D:=D) (A:=A) ⟨ne,x,hx⟩
      obtain ⟨y,yt,hy⟩ := selected B ray
      obtain ⟨c,nn,j,hj,z⟩ := ratio ray.live.1 y hy.pos x
      let u := x - c • y
      have same (i) (hi : i ∈ D) (out : i ∉ B) : u i = x i := by simp [u,hy.zero i hi out]
      have hu : Rep W D (supp D u) u := by
        refine ⟨W.sub_mem hx.mem (W.smul_mem _ hy.mem),fun i hi => ?_,rfl⟩
        by_cases h : i ∈ B
        · exact nn _ h
        · rw [same i hi h]
          exact hx.nonneg _ hi
      have lt : supp D u ⊂ A := by
        constructor
        · intro i hi
          by_cases h : i ∈ B
          · exact hb h
          · exact (hx.iff_mem i).mpr ⟨hu.sub hi,(same _ (hu.sub hi) h) ▸ hu.pos _ hi⟩
        · exact fun h => (hu.pos j (h (hb hj))).ne' z
      simpa only [u,sub_add_cancel] using T.add_mem (ih _ lt hu) (T.smul_mem c yt)
    · exact base _ hx.mem (fun i hi => hx.zero i hi fun ha => ne ⟨i,ha⟩)

private theorem ray_count (gen : Generated W) :
    finrank ℝ W ≤ (rays W U).card := by
  let F := rays W U
  choose b hb using (fun a : ↥F => (in_rays.mp a.property).live.2)
  let T := Submodule.span ℝ (Set.range b)
  have le : W ≤ T := by
    apply gen
    intro x hx nn
    apply decompose (D:=U) (A:=supp U x) T _ _ ⟨hx,fun i _ => nn i,rfl⟩
    · intro u _ zero
      rw [show u = 0 from funext fun i => zero i (Finset.mem_univ _)]
      exact T.zero_mem
    · intro B ray
      let a : ↥F := ⟨B,in_rays.mpr ray⟩
      exact ⟨b a,Submodule.subset_span (Set.mem_range_self _),hb a⟩
  have bound : finrank ℝ T ≤ Fintype.card ↥F := finrank_range_le_card b
  simpa [F] using (Submodule.finrank_mono le).trans bound

variable [DecidableEq α]

private theorem local_count (gen : Generated W) (ray : Ray W U A) :
    finrank ℝ W ≤ (rays W Aᶜ).card + 1 := by
  let F := rays W Aᶜ
  choose b hb using (fun a : ↥F => (in_rays.mp a.property).live.2)
  obtain ⟨y,hy⟩ := ray.live.2
  let genVec (i : Option ↥F) := i.elim y b
  let T := Submodule.span ℝ (Set.range genVec)
  have le : W ≤ T := by
    apply gen
    intro x hx nn
    apply decompose (D:=Aᶜ) (A:=supp Aᶜ x) T _ _ ⟨hx,fun i _ => nn i,rfl⟩
    · intro u hu zero
      obtain ⟨c,hc⟩ := proportional ray hy hu (fun i _ h => zero i (Finset.mem_compl.mpr h))
      rw [show u = c • y from funext fun i => hc i (Finset.mem_univ _)]
      exact T.smul_mem c (Submodule.subset_span ⟨none,rfl⟩)
    · intro B rb
      let a : ↥F := ⟨B,in_rays.mpr rb⟩
      exact ⟨b a,Submodule.subset_span ⟨some a,rfl⟩,hb a⟩
  have bound : finrank ℝ T ≤ Fintype.card (Option ↥F) := finrank_range_le_card genVec
  simpa [F] using (Submodule.finrank_mono le).trans bound

private theorem restrict_rep (h : Rep W U C x) (s : C ⊆ A ∪ B) (r : Ray W Aᶜ B)
    (out : ¬ C ⊆ A) : Rep W Aᶜ B x := by
  have rep : Rep W Aᶜ (C \ A) x := by
    refine ⟨h.mem,fun i _ => h.nonneg i (Finset.mem_univ _),?_⟩
    ext i
    simp only [supp,Finset.mem_filter,Finset.mem_compl,Finset.mem_sdiff,h.iff_mem,
      Finset.mem_univ,true_and,and_comm]
  have sub : C \ A ⊆ B := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp (s h₁)).resolve_left h₂
  have ne : (C \ A).Nonempty := Finset.sdiff_nonempty.mpr out
  rw [Finset.Subset.antisymm sub (r.minimal _ sub ⟨ne,x,rep⟩)] at rep
  exact rep

private theorem same_support (a : Ray W U A) (r : Ray W Aᶜ B)
    (h : Rep W U C x) (k : Rep W U D y) (hx : Rep W Aᶜ B x) (hy : Rep W Aᶜ B y)
    (nc : ¬ A ⊆ C) (nd : ¬ A ⊆ D) : C = D := by
  obtain ⟨c,hc⟩ := proportional r hy h.mem hx.zero
  obtain ⟨l,hl⟩ := r.live.1
  have cp : 0 < c := by
    have eq := hc l (r.sub hl)
    have pos := hx.pos _ hl
    rw [eq] at pos
    exact pos_of_mul_pos_left pos (hy.pos _ hl).le
  obtain ⟨z,hz⟩ := a.live.2
  obtain ⟨t,ht⟩ := proportional a hz (W.sub_mem h.mem (W.smul_mem c k.mem))
    (fun i _ hi => sub_eq_zero.mpr (hc i (Finset.mem_compl.mpr hi)))
  have expr (i) : x i - c * y i = t * z i := ht i (Finset.mem_univ _)
  obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr nc
  obtain ⟨j,hj⟩ := Finset.sdiff_nonempty.mpr nd
  obtain ⟨ia,ic⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨ja,jd⟩ := Finset.mem_sdiff.mp hj
  have ti := expr i
  have tj := expr j
  rw [h.zero _ (Finset.mem_univ _) ic,zero_sub] at ti
  rw [k.zero _ (Finset.mem_univ _) jd,mul_zero,sub_zero] at tj
  have le : t ≤ 0 := by
    by_contra! gt
    exact (not_lt_of_ge (neg_nonpos.mpr (mul_nonneg cp.le (k.nonneg i (Finset.mem_univ _)))))
      (ti.symm ▸ mul_pos gt (hz.pos i ia))
  have ge : 0 ≤ t := by
    by_contra! lt
    exact (h.nonneg j (Finset.mem_univ _)).not_gt (tj.symm ▸ mul_neg_of_neg_of_pos lt (hz.pos j ja))
  have eq (i) : x i = c * y i := sub_eq_zero.mp (by rw [expr,le_antisymm le ge,zero_mul])
  ext i
  rw [h.iff_mem,k.iff_mem,eq i]
  exact and_congr_right fun _ => ⟨fun p => pos_of_mul_pos_right p cp.le,mul_pos cp⟩

/-- An adjacent facet is obtained by lifting a minimal support off A.
A nonzero positive row in the union has exactly three possible supports. -/
private theorem adjacent (a : Ray W U A) (r : Ray W Aᶜ B) :
    ∃ C, Ray W U C ∧ ¬ A ⊆ C ∧ C ⊆ A ∪ B ∧
      ∀ D ⊆ A ∪ B, Live W U D → D = A ∨ D = C ∨ D = A ∪ B := by
  obtain ⟨y,hy⟩ := a.live.2
  obtain ⟨x,hx⟩ := r.live.2
  obtain ⟨c,nn,j,hj,zero⟩ := ratio a.live.1 y hy.pos x
  let u := x - c • y
  have same (i) (hi : i ∉ A) : u i = x i := by
    simp [u,hy.zero i (Finset.mem_univ _) hi]
  have hu : Rep W U (supp U u) u := by
    refine ⟨W.sub_mem hx.mem (W.smul_mem _ hy.mem),fun i _ => ?_,rfl⟩
    by_cases hi : i ∈ A
    · exact nn i hi
    · rw [same i hi]
      exact hx.nonneg i (Finset.mem_compl.mpr hi)
  have inside : supp U u ⊆ A ∪ B := by
    intro i hi
    apply Finset.mem_union.mpr
    by_cases h : i ∈ A
    · exact .inl h
    · exact .inr ((hx.iff_mem i).mpr ⟨Finset.mem_compl.mpr h,(same i h) ▸ hu.pos i hi⟩)
  obtain ⟨l,hl⟩ := r.live.1
  have ne : (supp U u).Nonempty :=
    ⟨l,(hu.iff_mem l).mpr ⟨Finset.mem_univ _,by rw [same l (Finset.mem_compl.mp (r.sub hl))]; exact hx.pos l hl⟩⟩
  obtain ⟨C,sub,cr⟩ := has_ray (W:=W) (D:=U) (A:=supp U u) ⟨ne,u,hu⟩
  have ac : ¬ A ⊆ C := fun inc => (hu.pos j (sub (inc hj))).ne' zero
  have ca : ¬ C ⊆ A := fun inc => ac (a.minimal _ inc cr.live)
  have csub := sub.trans inside
  refine ⟨C,cr,ac,csub,fun D dsub ld => ?_⟩
  obtain ⟨v,hv⟩ := ld.2
  by_cases da : D ⊆ A
  · exact .inl (Finset.Subset.antisymm da (a.minimal _ da ld))
  have vr := restrict_rep hv dsub r da
  by_cases ad : A ⊆ D
  · refine .inr (.inr (Finset.Subset.antisymm dsub (Finset.union_subset ad ?_)))
    intro i hi
    exact (hv.iff_mem i).mpr ⟨Finset.mem_univ _,vr.pos i hi⟩
  obtain ⟨w,hw⟩ := cr.live.2
  exact .inr (.inl (same_support a r hv hw vr (restrict_rep hw csub r ca) ad ac))

variable {E : Type} [Fintype E] (edge : E → Finset α)

private def touched (W : Submodule ℝ (α → ℝ)) (A : Finset α) :=
  Finset.univ.filter fun e => ∃ B, Ray W Aᶜ B ∧ edge e = A ∪ B

private theorem touch_iff (e : E) :
    e ∈ touched edge W A ↔ ∃ B, Ray W Aᶜ B ∧ edge e = A ∪ B := by simp [touched]

private theorem at_most_two (e : E) :
    ((rays W U).filter fun A => e ∈ touched edge W A).card ≤ 2 := by
  let sides := (rays W U).filter fun A => e ∈ touched edge W A
  by_cases ne : sides.Nonempty
  · obtain ⟨A,hA⟩ := ne
    obtain ⟨a,ae⟩ := Finset.mem_filter.mp hA
    obtain ⟨B,b,eq⟩ := (touch_iff _ _).mp ae
    obtain ⟨C,_,ac,cs,three⟩ := adjacent (in_rays.mp a) b
    have sub : sides ⊆ {A,C} := by
      intro D hd
      obtain ⟨rd,de⟩ := Finset.mem_filter.mp hd
      obtain ⟨T,_,eq'⟩ := (touch_iff _ _).mp de
      have dsub : D ⊆ A ∪ B := by rw [← eq,eq']; exact Finset.subset_union_left
      rcases three D dsub (in_rays.mp rd).live with ha|hc|hu
      · simp [ha]
      · simp [hc]
      · have ha : A ⊆ D := hu.symm ▸ Finset.subset_union_left
        have eqA := (in_rays.mp a).anti (in_rays.mp rd) ha
        simp [eqA]
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  · exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ne)).le.trans (Nat.zero_le _)

/-- Every facet has at least d such neighbours, and each ridge can be charged
to a distinct missing edge incident with at most two facets. -/
private theorem count_edges (gen : Generated W)
    (live : ∀ e, Live W U (edge e)) (none : ∀ e, ¬ Ray W U (edge e))
    (missing : ∀ A C, Ray W U A → Ray W U C → A ≠ C → ∃ e, edge e ⊆ A ∪ C) :
    finrank ℝ W * (finrank ℝ W - 1) ≤ Fintype.card E * 2 := by
  let F := rays W U
  have many (A) (h : A ∈ F) : finrank ℝ W - 1 ≤ (touched edge W A).card := by
    have a := in_rays.mp h
    have sub : rays W Aᶜ ⊆ (touched edge W A).image (fun e => edge e \ A) := by
      intro B hb
      have b := in_rays.mp hb
      obtain ⟨C,c,ac,cs,three⟩ := adjacent a b
      obtain ⟨e,he⟩ := missing A C a c (fun eq => ac eq.subset)
      have eu : edge e = A ∪ B := by
        rcases three _ (he.trans (Finset.union_subset Finset.subset_union_left cs)) (live e) with l|r|t
        · exact (none e (l.symm ▸ a)).elim
        · exact (none e (r.symm ▸ c)).elim
        · exact t
      refine Finset.mem_image.mpr ⟨e,(touch_iff _ _).mpr ⟨B,b,eu⟩,?_⟩
      rw [eu]
      ext i
      have out (hi : i ∈ B) : i ∉ A := Finset.mem_compl.mp (b.sub hi)
      simp only [Finset.mem_sdiff,Finset.mem_union]
      tauto
    exact (Nat.sub_le_iff_le_add.mpr (local_count gen a)).trans
      ((Finset.card_le_card sub).trans Finset.card_image_le)
  calc
    _ ≤ F.card * (finrank ℝ W - 1) := Nat.mul_le_mul_right _ (ray_count gen)
    _ = ∑ _A ∈ F, (finrank ℝ W - 1) := by simp
    _ ≤ ∑ A ∈ F, (touched edge W A).card := Finset.sum_le_sum many
    _ = ∑ e : E, (F.filter fun A => e ∈ touched edge W A).card := by
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
      rw [Finset.sum_comm]
      simp [touched]
    _ ≤ ∑ _e : E, (2:ℕ) := Finset.sum_le_sum fun e _ => at_most_two edge e
    _ = _ := by simp

end FiniteRows

open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph
open scoped Matrix

variable {V E : Type} [Fintype E] [DecidableEq E]
variable (H : LooplessGraph V E)

private def rows (e : E) (M : H.Matching) := H.indicator M e
private def rowSpace := Submodule.span ℝ (Set.range (rows H))
private def edgeSupport (e : E) := supp Finset.univ (rows H e)

private theorem edge_iff (e : E) (M : H.Matching) :
    M ∈ edgeSupport H e ↔ e ∈ M.val := by
  rw [edgeSupport,supp,Finset.mem_filter]
  by_cases h : e ∈ M.val <;> simp [rows,indicator,h]

private theorem row_dim :
    finrank ℝ (rowSpace H) = finrank ℝ (Submodule.span ℝ (Set.range H.indicator)) := by
  let X : Matrix H.Matching E ℝ := fun M e => H.indicator M e
  exact X.rank_eq_finrank_span_cols.symm.trans X.rank_eq_finrank_span_row

omit [Fintype E] in
private theorem gen_space : Generated (rowSpace H) := by
  intro T h
  apply Submodule.span_le.mpr
  rintro _ ⟨e,rfl⟩
  exact h _ (Submodule.subset_span ⟨e,rfl⟩) (fun M => H.indicator_nonneg M e)

private theorem row_rep (e : E) : Rep (rowSpace H) Finset.univ (edgeSupport H e) (rows H e) :=
  ⟨Submodule.subset_span ⟨e,rfl⟩,fun M _ => H.indicator_nonneg M e,rfl⟩

private theorem row_live (cover : Covered H) (e : E) :
    Live (rowSpace H) Finset.univ (edgeSupport H e) := by
  obtain ⟨M,hit⟩ := cover e
  exact ⟨⟨M,(edge_iff H e M).mpr hit⟩,_,row_rep H e⟩

private theorem restriction (f : (E → ℝ) →ₗ[ℝ] ℝ) :
    (fun M => f (H.indicator M)) ∈ rowSpace H := by
  let unit (e : E) : E → ℝ := fun d => if d = e then 1 else 0
  have decomp (M : H.Matching) :
      ∑ e, H.indicator M e • unit e = H.indicator M := by
    funext d
    simp [Finset.sum_apply,unit]
  have eq : (fun M => f (H.indicator M)) = ∑ e, f (unit e) • rows H e := by
    funext M
    conv_lhs => rw [← decomp M,map_sum]
    simp [Finset.sum_apply,rows,mul_comm]
  rw [eq]
  exact (rowSpace H).sum_mem fun e _ => (rowSpace H).smul_mem _ (row_rep H e).mem

omit [Fintype E] in
private theorem functional {x : H.Matching → ℝ} (hx : x ∈ rowSpace H) :
    ∃ f : (E → ℝ) →ₗ[ℝ] ℝ, ∀ M, f (H.indicator M) = x M := by
  unfold rowSpace at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,rfl⟩ := h
    exact ⟨LinearMap.proj e,fun _ => rfl⟩
  | zero => exact ⟨0,fun _ => rfl⟩
  | add a b _ _ i j =>
    obtain ⟨f,hf⟩ := i
    obtain ⟨g,hg⟩ := j
    exact ⟨f+g,fun M => by simp [hf,hg]⟩
  | smul a b _ i =>
    obtain ⟨f,hf⟩ := i
    exact ⟨a • f,fun M => by simp [hf]⟩

private theorem coordinate_span {e : E} (r : Ray (rowSpace H) Finset.univ (edgeSupport H e))
    (x : E → ℝ) (inSpan : x ∈ Submodule.span ℝ (Set.range H.indicator)) (van : x e = 0) :
    x ∈ Submodule.span ℝ {y | ∃ M : H.Matching, e ∉ M.val ∧ H.indicator M = y} := by
  by_contra h
  obtain ⟨f,ne,ker⟩ := Submodule.exists_le_ker_of_notMem h
  have off (M : H.Matching) (_ : M ∈ Finset.univ) (out : M ∉ edgeSupport H e) :
      f (H.indicator M) = 0 :=
    ker (Submodule.subset_span ⟨M,fun hit => out ((edge_iff H e M).mpr hit),rfl⟩)
  obtain ⟨c,hc⟩ := proportional r (row_rep H e) (restriction H f) off
  let g : (E → ℝ) →ₗ[ℝ] ℝ := f - c • LinearMap.proj e
  have le : Submodule.span ℝ (Set.range H.indicator) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M,rfl⟩
    exact sub_eq_zero.mpr (hc M (Finset.mem_univ _))
  have eq : f x - c * x e = 0 := le inSpan
  exact ne (by simpa [van] using eq)

variable [Fintype V] [DecidableEq V] [Nonempty E]

/-- A positive row whose zero face covers every edge forces an odd-cut
equality there. Move away from one point of positive value and invoke Edmonds. -/
private theorem tight_row {A : Finset H.Matching} (r : Ray (rowSpace H) Finset.univ A)
    (cov : ∀ e, ∃ M ∈ Aᶜ, e ∈ M.val) :
    ∃ S, ProperCut H S ∧ Aᶜ ⊆ onCut H S := by
  obtain ⟨M,hM⟩ := r.live.1
  obtain ⟨b,hb⟩ := r.live.2
  obtain ⟨f,hf⟩ := functional H hb.mem
  let F := Aᶜ
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨N,hN,_⟩ := cov e
  let w : ℝ := (F.card : ℝ)⁻¹
  have pos : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (show F.Nonempty from ⟨N,hN⟩)
  have wp : 0 < w := inv_pos.mpr pos
  let x := fun e => ∑ P ∈ F, w * H.indicator P e
  have total : ∑ _P ∈ F, w = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ pos.ne'
  have zero : f x = 0 := by
    have eq : x = ∑ P ∈ F, w • H.indicator P := by funext d; simp [x,Finset.sum_apply]
    rw [eq,map_sum]
    apply Finset.sum_eq_zero
    intro P hp
    simp [hf,hb.zero P (Finset.mem_univ _) (Finset.mem_compl.mp hp)]
  have positive (d) : 0 < x d := by
    obtain ⟨P,hp,hit⟩ := cov d
    exact Finset.sum_pos' (fun n _ => mul_nonneg wp.le (H.indicator_nonneg n d))
      ⟨P,hp,by simpa [indicator,hit] using wp⟩
  have degrees (v) : H.degree x v = 1 := by
    unfold degree x
    rw [← Finset.sum_filter,Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl ?_) total
    intro P _
    have h := H.degree_indicator P v
    rw [degree,← Finset.sum_filter] at h
    rw [← Finset.mul_sum,h,mul_one]
  have weak (T) (ht : Odd T.card) (P : H.Matching) (_ : P ∈ F) :
      w ≤ w * H.cutMass (H.indicator P) T :=
    le_mul_of_one_le_right wp.le ((H.indicator_mem_constraintPolytope P).2.2 T ht)
  have avg (T) := cut_expected H T F (fun _ => w) H.indicator x (fun _ => rfl)
  have feas : x ∈ H.constraintPolytope := by
    refine ⟨fun d => (positive d).le,degrees,fun T ht => ?_⟩
    simpa only [total,avg] using Finset.sum_le_sum (weak T ht)
  have subset (T) (ht : Odd T.card) (tight : H.cutMass x T = 1) : F ⊆ onCut H T := by
    intro P hp
    rw [onCut_iff]
    apply le_antisymm _ ((H.indicator_mem_constraintPolytope P).2.2 T ht)
    by_contra! gt
    have lt := Finset.sum_lt_sum (weak T ht) ⟨P,hp,lt_mul_of_one_lt_right wp gt⟩
    rw [total,avg,tight] at lt
    exact lt_irrefl _ lt
  by_contra no
  let u := x - H.indicator M
  have deg (v) : H.degree u v = 0 := by
    unfold u
    rw [degree_sub,degrees,degree_indicator,sub_self]
  have dir (T : Finset V) (ht : Odd T.card) (tight : H.cutMass x T = 1) : 0 ≤ H.cutMass u T := by
    have mem : M ∈ onCut H T := by
      by_contra out
      have s := subset T ht tight
      refine no ⟨T,⟨ht,⟨M,out⟩,?_⟩,s⟩
      intro d
      obtain ⟨P,hp,hit⟩ := cov d
      exact ⟨P,s hp,hit⟩
    unfold u
    rw [cutMass_sub,tight,(onCut_iff _ _ _).mp mem,sub_self]
  obtain ⟨t,ht,hz⟩ := perturb H feas positive u deg dir
  have nn : 0 ≤ f (x + t • u) := by
    have even : Even (Fintype.card V) := by
      have size := H.matching_incidence_count M Finset.univ
      simp only [Finset.mem_univ,ite_true,Finset.sum_const,smul_eq_mul,Finset.card_univ] at size
      exact ⟨M.val.card,by omega⟩
    obtain ⟨p,⟨nonneg,_⟩,eq⟩ := (H.mem_polytope_iff _).mp
      ((H.polytope_eq_constraints even).symm ▸ hz)
    have expand : x + t • u = ∑ P, p P • H.indicator P := by
      rw [← eq]
      funext d
      simp [mean,Finset.sum_apply]
    rw [expand,map_sum]
    apply Finset.sum_nonneg
    intro P _
    rw [map_smul,smul_eq_mul,hf]
    exact mul_nonneg (nonneg P) (hb.nonneg P (Finset.mem_univ _))
  simp [u,zero,hf] at nn
  exact (not_le.mpr (mul_pos ht (hb.pos M hM))) nn

omit [Nonempty E] in
private theorem live_cut {S} (p : ProperCut H S) :
    Live (rowSpace H) Finset.univ (onCut H S)ᶜ := by
  obtain ⟨M,out⟩ := p.proper
  obtain ⟨v,_⟩ := Finset.card_pos.mp p.odd.pos
  let cut : (E → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => H.cutMass x S
      map_add' := fun x y => by simpa using H.cutMass_linear x y 1 1 S
      map_smul' := fun t x => by simpa using H.cutMass_linear x x t 0 S }
  let deg : (E → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => H.degree x v
      map_add' := fun x y => by simpa using H.degree_linear x y 1 1 v
      map_smul' := fun t x => by simpa using H.degree_linear x x t 0 v }
  have eq (P : H.Matching) :
      (cut - deg) (H.indicator P) = H.cutMass (H.indicator P) S - 1 := by
    change H.cutMass (H.indicator P) S - H.degree (H.indicator P) v = _
    rw [degree_indicator]
  have ge (P : H.Matching) := (H.indicator_mem_constraintPolytope P).2.2 S p.odd
  refine ⟨⟨M,Finset.mem_compl.mpr out⟩,_,restriction H (cut-deg),?_,?_⟩
  · intro P _
    rw [eq]
    exact sub_nonneg.mpr (ge P)
  ext P
  rw [supp,Finset.mem_filter,Finset.mem_compl,eq,onCut_iff]
  exact ⟨fun h => (sub_pos.mp h.2).ne',fun ne =>
    ⟨Finset.mem_univ _,sub_pos.mpr (lt_of_le_of_ne (ge P) (Ne.symm ne))⟩⟩

private theorem ray_cut (covered : Covered H)
    (none : ∀ e, ¬ Ray (rowSpace H) Finset.univ (edgeSupport H e))
    {A} (r : Ray (rowSpace H) Finset.univ A) :
    ∃ S, MaximalCut H S ∧ onCut H S = Aᶜ := by
  have cov (e) : ∃ M ∈ Aᶜ, e ∈ M.val := by
    by_contra h
    have sub : edgeSupport H e ⊆ A := by
      intro M hm
      by_contra out
      exact h ⟨M,Finset.mem_compl.mpr out,(edge_iff H e M).mp hm⟩
    exact none e ((Finset.Subset.antisymm sub (r.minimal _ sub (row_live H covered e))).symm ▸ r)
  obtain ⟨S,p,sub⟩ := tight_row H r cov
  obtain ⟨T,st,m⟩ := enlarge H p
  have le := sub.trans st
  have lt : (onCut H T)ᶜ ⊆ A := by simpa using Finset.compl_subset_compl.mpr le
  have top := r.minimal _ lt (live_cut H m.toProperCut)
  exact ⟨T,m,Finset.Subset.antisymm (by simpa using Finset.compl_subset_compl.mpr top) le⟩

/-- A large graph has a coordinate facet or two maximal proper separating
cut faces whose common matchings cover every edge. The two numerical
hypotheses isolate the degree and span estimates from the face count. -/
theorem large_facet_dichotomy (covered : Covered H) (large : 12 ≤ Fintype.card V)
    (degree : 3 * Fintype.card V ≤ 2 * Fintype.card E)
    (rank : Fintype.card E + 1 ≤
      finrank ℝ (Submodule.span ℝ (Set.range H.indicator)) + Fintype.card V) :
    (∃ e : E, (∃ M : H.Matching, e ∈ M.val) ∧
      ∀ x ∈ Submodule.span ℝ (Set.range H.indicator), x e = 0 →
        x ∈ Submodule.span ℝ {y | ∃ M : H.Matching, e ∉ M.val ∧ H.indicator M = y}) ∨
    ∃ S T, MaximalCut H S ∧ MaximalCut H T ∧ onCut H S ≠ onCut H T ∧
      ∀ e, ∃ M ∈ onCut H S, M ∈ onCut H T ∧ e ∈ M.val := by
  by_cases coord : ∃ e, Ray (rowSpace H) Finset.univ (edgeSupport H e)
  · obtain ⟨e,h⟩ := coord
    exact Or.inl ⟨e,covered e,coordinate_span H h⟩
  right
  by_contra no
  have none (e) : ¬ Ray (rowSpace H) Finset.univ (edgeSupport H e) := fun h => coord ⟨e,h⟩
  have missing (A C) (a : Ray (rowSpace H) Finset.univ A)
      (c : Ray (rowSpace H) Finset.univ C) (ne : A ≠ C) :
      ∃ e, edgeSupport H e ⊆ A ∪ C := by
    obtain ⟨S,s,hs⟩ := ray_cut H covered none a
    obtain ⟨T,t,ht⟩ := ray_cut H covered none c
    have diff : onCut H S ≠ onCut H T := by
      rw [hs,ht]
      intro eq
      exact ne (by simpa using congrArg (fun F : Finset H.Matching => Fᶜ) eq)
    by_contra bad
    refine no ⟨S,T,s,t,diff,fun e => ?_⟩
    have miss : ¬ edgeSupport H e ⊆ A ∪ C := fun sub => bad ⟨e,sub⟩
    obtain ⟨M,hm,out⟩ := Finset.not_subset.mp miss
    rw [hs,ht]
    exact ⟨M,Finset.mem_compl.mpr (fun m => out (Finset.mem_union_left _ m)),
      Finset.mem_compl.mpr (fun m => out (Finset.mem_union_right _ m)),(edge_iff H e M).mp hm⟩
  have count := count_edges (edgeSupport H) (gen_space H) (row_live H covered) none missing
  rw [← row_dim H] at rank
  let d := finrank ℝ (rowSpace H)
  have ge : 7 ≤ d := by unfold d; omega
  have lt : Fintype.card E * 2 < 7 * (d - 1) := by unfold d; omega
  exact (not_lt_of_ge count) (lt.trans_le (Nat.mul_le_mul_right _ ge))

end FacetCount
end HomologicalSnark.ActiveEdmonds
end
