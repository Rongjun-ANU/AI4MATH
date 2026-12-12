import HomologicalSnark.MaximalCut

/-! Integral matching combinations on the two arbitrary-degree contractions
of a separating cut. The contraction and gluing maps are those of the
OpenAI matching library. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

section General
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

def imatch (M : H.Matching) (e : E) : ℤ := if e ∈ M.val then 1 else 0

/-- Saturation for a general loopless matching model. Contractions of a
separating cut can have a vertex of degree greater than three. -/
def Saturated (G : LooplessGraph V E) : Prop :=
  ∀ z : E → ℤ, (fun e => (z e : ℝ)) ∈ Submodule.span ℝ (Set.range G.indicator) →
    z ∈ Submodule.span ℤ (Set.range (imatch G))

abbrev Kept (S : Finset V) := {e // H.left e ∈ S ∨ H.right e ∈ S}

def faceLattice (S : Finset V) :=
  Submodule.span ℤ {x | ∃ M ∈ onCut H S, imatch H M = x}

theorem one_port (S : Finset V) (M : H.Matching) :
    M ∈ onCut H S ↔ ∃! e, e ∈ M.val ∧ H.Crosses S e := by
  have count : H.cutMass (H.indicator M) S = ((M.val ∩ H.cut S).card : ℝ) := by
    rw [cutMass]
    simp only [indicator,Finset.sum_boole]
    rw [show (H.cut S).filter (· ∈ M.val) = M.val ∩ H.cut S by ext; simp [and_comm]]
  rw [onCut_iff,count,Nat.cast_eq_one,Finset.card_eq_one]
  constructor
  · rintro ⟨e,he⟩
    have iff (d) : d ∈ M.val ∧ H.Crosses S d ↔ d = e := by
      rw [← mem_cut,← Finset.mem_inter,he,Finset.mem_singleton]
    exact ⟨e,(iff e).mpr rfl,fun d h => (iff d).mp h⟩
  · rintro ⟨e,he,uniq⟩
    refine ⟨e,Finset.ext fun d => ?_⟩
    rw [Finset.mem_inter,mem_cut,Finset.mem_singleton]
    exact ⟨uniq d,fun h => h.symm ▸ he⟩

private lemma keep {S} {e : E} (h : H.Crosses S e) : H.left e ∈ S ∨ H.right e ∈ S :=
  h.elim (fun p => .inl p.1) (fun p => .inr p.2)

theorem restrict_perfect (S) (M : H.Matching) (hm : M ∈ onCut H S) :
    ∃ N : (H.onSide S).Matching, ∀ e : Kept H S, e ∈ N.val ↔ e.val ∈ M.val := by
  let B := Finset.univ.filter (fun e : Kept H S => e.val ∈ M.val)
  have iff (e) : e ∈ B ↔ e.val ∈ M.val := by simp [B]
  refine ⟨⟨B,?_⟩,iff⟩
  rintro (_|v)
  · obtain ⟨e,⟨he,hc⟩,eq⟩ := (one_port H S M).mp hm
    refine ⟨⟨e,keep H hc⟩,⟨(iff _).mpr he,(H.onSide_incident_none _ _).mpr hc⟩,?_⟩
    exact fun d h => Subtype.ext (eq _ ⟨(iff _).mp h.1,(H.onSide_incident_none _ _).mp h.2⟩)
  · obtain ⟨e,⟨he,hv⟩,eq⟩ := M.property v.val
    have h : H.left e ∈ S ∨ H.right e ∈ S := by
      rcases hv with l|r
      · exact .inl (l.symm ▸ v.property)
      · exact .inr (r.symm ▸ v.property)
    refine ⟨⟨e,h⟩,⟨(iff _).mpr he,(H.onSide_incident_some _ _ _).mpr hv⟩,?_⟩
    exact fun d h => Subtype.ext (eq _ ⟨(iff _).mp h.1,(H.onSide_incident_some _ _ _).mp h.2⟩)

private theorem restrict_real (S : Finset V) {u : E → ℝ}
    (hu : u ∈ Submodule.span ℝ {x | ∃ M ∈ onCut H S, H.indicator M = x}) :
    (fun e : Kept H S => u e.val) ∈ Submodule.span ℝ (Set.range (H.onSide S).indicator) := by
  let W := Submodule.span ℝ (Set.range (H.onSide S).indicator)
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨M,hm,rfl⟩ := h
    obtain ⟨N,eq⟩ := restrict_perfect H S M hm
    exact Submodule.subset_span ⟨N,by funext e; simp [indicator,eq]⟩
  | zero => exact W.zero_mem
  | add _ _ _ _ a b => exact W.add_mem a b
  | smul r _ _ h => exact W.smul_mem r h

theorem on_comp (S : Finset V) : onCut H Sᶜ = onCut H S := by
  ext M
  simp [onCut_iff,cutMass]

private theorem restrict_int (S : Finset V) {u : E → ℤ} (hu : u ∈ faceLattice H S) :
    (fun e : Kept H S => u e.val) ∈ Submodule.span ℤ (Set.range (imatch (H.onSide S))) := by
  let W := Submodule.span ℤ (Set.range (imatch (H.onSide S)))
  unfold faceLattice at hu
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨M,hm,rfl⟩ := h
    obtain ⟨N,eq⟩ := restrict_perfect H S M hm
    exact Submodule.subset_span ⟨N,by funext e; simp [imatch,eq]⟩
  | zero => exact W.zero_mem
  | add _ _ _ _ a b => exact W.add_mem a b
  | smul r _ _ h => exact W.smul_mem r h

private def port (S : Finset V) (e : ↥(H.cut S)) : Kept H S :=
  ⟨e.val,keep H ((H.mem_cut S _).mp e.property)⟩

/-- Choose one reference matching through each port. Lifting a signed sum
on one shore then has a prescribed trace on the other shore. -/
private theorem lift_side {S} (covers : ∀ e, ∃ N ∈ onCut H S, e ∈ N.val)
    {x : Kept H S → ℤ} (hx : x ∈ Submodule.span ℤ (Set.range (imatch (H.onSide S)))) :
    ∃ u ∈ faceLattice H S, (∀ e : Kept H S, u e.val = x e) ∧
      ((∀ p, x (port H S p) = 0) → ∀ e : Kept H Sᶜ, u e.val = 0) := by
  choose b on hit using covers
  let trace (x : Kept H S → ℤ) (d : E) :=
    ∑ p : ↥(H.cut S), x (port H S p) * imatch H (b p.val) d
  have main : ∃ u ∈ faceLattice H S, (∀ e : Kept H S, u e.val = x e) ∧
      ∀ e : Kept H Sᶜ, u e.val = trace x e.val := by
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨M,rfl⟩ := h
      let k := H.boundaryEdge S M
      have cross : H.Crosses S k.val := H.boundaryEdge_crosses _ _
      let p : ↥(H.cut S) := ⟨k.val,(H.mem_cut _ _).mpr cross⟩
      obtain ⟨N,hn⟩ := restrict_perfect H Sᶜ (b k.val) (by rw [on_comp]; exact on _)
      have other := (H.crosses_compl S k.val).mpr cross
      let l : Kept H Sᶜ := ⟨k.val,keep H other⟩
      have eq : (H.boundaryEdge S M).val = (H.boundaryEdge Sᶜ N).val :=
        ((H.boundary_eq_iff_mem Sᶜ N l other).mpr ((hn l).mpr (hit _))).symm
      let D := H.glueMatching S ⟨(M,N),eq⟩
      have left (e : Kept H S) : e.val ∈ D.val ↔ e ∈ M.val := H.mem_glued_left S M N eq e
      have right (e : Kept H Sᶜ) : e.val ∈ D.val ↔ e.val ∈ (b k.val).val :=
        (H.mem_glued_right S M N eq e).trans (hn e)
      have good : D ∈ onCut H S := by
        apply (one_port H S D).mpr
        refine ⟨k.val,⟨(left k).mpr (H.boundaryEdge_mem _ _),cross⟩,?_⟩
        rintro d ⟨mem,hc⟩
        let a : Kept H S := ⟨d,keep H hc⟩
        exact ((H.boundary_eq_iff_mem S M a hc).mpr ((left a).mp mem)).symm
      refine ⟨imatch H D,Submodule.subset_span ⟨D,good,rfl⟩,fun e => ?_,fun e => ?_⟩
      · simp only [imatch,left]
      · have choice (q : ↥(H.cut S)) : port H S q ∈ M.val ↔ p = q :=
          (H.boundary_eq_iff_mem S M _ ((H.mem_cut _ _).mp q.property)).symm.trans
            ⟨fun h => Subtype.ext h,fun h => congrArg (fun t : ↥(H.cut S) => t.val) h⟩
        simp only [trace,imatch,choice,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
          Finset.mem_univ,ite_true,right]
        rfl
    | zero =>
      exact ⟨0,(faceLattice H S).zero_mem,fun _ => rfl,by simp [trace]⟩
    | add a b _ _ h j =>
      obtain ⟨u,hu,l,r⟩ := h
      obtain ⟨v,hv,l',r'⟩ := j
      exact ⟨u+v,(faceLattice H S).add_mem hu hv,fun e => by simp only [Pi.add_apply,l,l'],
        fun e => by simp only [Pi.add_apply,r,r',trace,add_mul,Finset.sum_add_distrib]⟩
    | smul c a _ h =>
      obtain ⟨u,hu,l,r⟩ := h
      exact ⟨c • u,(faceLattice H S).smul_mem c hu,fun e => by simp only [Pi.smul_apply,l],
        fun e => by simp only [Pi.smul_apply,r,trace,smul_eq_mul,mul_assoc,Finset.mul_sum]⟩
  obtain ⟨u,h,l,r⟩ := main
  exact ⟨u,h,l,fun zero e => by simp only [r,trace,zero,zero_mul,Finset.sum_const_zero]⟩

/-- The lattice on the cut face is the fibre product over the port
coordinates. First lift the left combination. Its difference from the
target has zero ports, so the right correction vanishes on the left. -/
theorem glue_signed {S} (covers : ∀ e, ∃ N ∈ onCut H S, e ∈ N.val) (z : E → ℤ)
    (left : (fun e : Kept H S => z e.val) ∈ Submodule.span ℤ (Set.range (imatch (H.onSide S))))
    (right : (fun e : Kept H Sᶜ => z e.val) ∈ Submodule.span ℤ (Set.range (imatch (H.onSide Sᶜ)))) :
    z ∈ faceLattice H S := by
  have eq : faceLattice H Sᶜ = faceLattice H S := by unfold faceLattice; rw [on_comp]
  obtain ⟨u,hu,lu,_⟩ := lift_side H covers left
  have ur := restrict_int H Sᶜ (u:=u) (eq.symm ▸ hu)
  let W := Submodule.span ℤ (Set.range (imatch (H.onSide Sᶜ)))
  have cover : ∀ e, ∃ N ∈ onCut H Sᶜ, e ∈ N.val := by rw [on_comp]; exact covers
  obtain ⟨v,hv,rv,lv⟩ := lift_side H cover (x:=fun e => (z-u) e.val) (W.sub_mem right ur)
  have zero (p) : (z-u) (port H Sᶜ p).val = 0 := by
    have cross := (H.crosses_compl S p.val).mp ((H.mem_cut _ _).mp p.property)
    exact sub_eq_zero.mpr (lu ⟨p.val,keep H cross⟩).symm
  have vanish : ∀ e : Kept H S, v e.val = 0 := by
    have h := lv zero
    rw [compl_compl] at h
    exact h
  have val : z = u + v := by
    funext e
    by_cases kept : H.left e ∈ S ∨ H.right e ∈ S
    · have a : u e = z e := lu ⟨e,kept⟩
      have b : v e = 0 := vanish ⟨e,kept⟩
      simp [a,b]
    · have c : H.left e ∈ Sᶜ := Finset.mem_compl.mpr (fun h => kept (.inl h))
      have a : v e = z e - u e := rv ⟨e,.inl c⟩
      simp [a]
  rw [eq] at hv
  rw [val]
  exact (faceLattice H S).add_mem hu hv

theorem face_saturated {S} (covers : ∀ e, ∃ N ∈ onCut H S, e ∈ N.val)
    (left : Saturated (H.onSide S)) (right : Saturated (H.onSide Sᶜ))
    (z : E → ℤ) (hz : (fun e => (z e : ℝ)) ∈
      Submodule.span ℝ {x | ∃ M ∈ onCut H S, H.indicator M = x}) :
    z ∈ faceLattice H S := by
  apply glue_signed H covers
  · exact left _ (restrict_real H S hz)
  · exact right _ (restrict_real H Sᶜ (u:=fun e => (z e : ℝ)) (by rw [on_comp]; exact hz))

/-- A cut met once by every matching needs no extra lattice direction. -/
theorem saturated_of_tight (S : Finset V) (all : ∀ M, M ∈ onCut H S)
    (covered : ∀ e, ∃ M : H.Matching, e ∈ M.val)
    (left : Saturated (H.onSide S)) (right : Saturated (H.onSide Sᶜ)) : Saturated H := by
  intro z hz
  have cover (e) : ∃ N ∈ onCut H S, e ∈ N.val := by
    obtain ⟨M,he⟩ := covered e
    exact ⟨M,all _,he⟩
  have sub : Set.range H.indicator ⊆ {x | ∃ N ∈ onCut H S, H.indicator N = x} := by
    rintro _ ⟨N,rfl⟩
    exact ⟨N,all _,rfl⟩
  exact (Submodule.span_mono (show {x | ∃ N ∈ onCut H S, imatch H N = x} ⊆ Set.range (imatch H)
    from by rintro _ ⟨N,_,rfl⟩; exact ⟨N,rfl⟩)) (face_saturated H cover left right z
      (Submodule.span_mono sub hz))

def cutInterior (S : Finset V) :=
  Finset.univ.filter (fun e => H.left e ∈ S ∧ H.right e ∈ S)

/-- Count edges internal to the shore, so the functional has integral
coefficients even on targets with negative entries. -/
def cutLevel (S : Finset V) (k : ℕ) (v : V) : (E → ℝ) →ₗ[ℝ] ℝ where
  toFun x := k * H.degree x v - ∑ e ∈ cutInterior H S, x e
  map_add' x y := by
    have h := H.degree_linear x y 1 1 v
    simp only [one_smul,one_mul] at h
    simp only [h,Pi.add_apply,Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    simp only [degree,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      ← mul_ite_zero,← Finset.mul_sum]
    ring

theorem cutLevel_indicator (S : Finset V) (k : ℕ) (hk : S.card = 2*k+1) (v : V) (M : H.Matching) :
    2 * cutLevel H S k v (H.indicator M) = H.cutMass (H.indicator M) S - 1 := by
  have double : S.card = (M.val ∩ H.cut S).card + 2 * (M.val ∩ cutInterior H S).card := by
    rw [← H.matching_incidence_count M S]
    have eq (s : Finset E) : M.val.filter (· ∈ s) = M.val ∩ s := by ext; simp
    calc
      _ = ∑ e ∈ M.val, ((if e ∈ H.cut S then 1 else 0) +
          2 * (if e ∈ cutInterior H S then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases l : H.left e ∈ S <;> by_cases r : H.right e ∈ S <;> simp [cutInterior,Crosses,l,r]
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        simp only [Finset.sum_boole,eq,Nat.cast_id]
  have count (s : Finset E) : (∑ e ∈ s, H.indicator M e) = ((M.val ∩ s).card : ℝ) := by
    simp only [indicator,Finset.sum_boole]
    rw [show s.filter (· ∈ M.val) = M.val ∩ s by ext; simp [and_comm]]
  change 2 * ((k:ℝ) * H.degree (H.indicator M) v -
    ∑ e ∈ cutInterior H S, H.indicator M e) = _ - 1
  rw [degree_indicator,count,cutMass,count]
  have real : 2*(k:ℝ)+1 = ((M.val ∩ H.cut S).card : ℝ) +
      2 * ((M.val ∩ cutInterior H S).card : ℝ) := by exact_mod_cast hk.symm.trans double
  linarith

/-- A triple crossing adds a primitive integral direction. This works
recursively on arbitrary matching models, for all integral targets. -/
theorem saturated_of_triple [Nonempty E] (even : Even (Fintype.card V))
    {S} (h : MaximalCut H S) (A : H.Matching) (three : H.cutMass (H.indicator A) S = 3)
    (left : Saturated (H.onSide S)) (right : Saturated (H.onSide Sᶜ)) : Saturated H := by
  obtain ⟨k,hk⟩ := h.odd
  obtain ⟨v,_⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let F := {x | ∃ M ∈ onCut H S, H.indicator M = x}
  let W := Submodule.span ℝ (insert (H.indicator A) F)
  have out : A ∉ onCut H S := by rw [onCut_iff,three]; norm_num
  have all : Submodule.span ℝ (Set.range H.indicator) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M,rfl⟩
    exact maximal_cut_spans H even h A out W (Submodule.subset_span (.inl rfl))
      (fun N hn => Submodule.subset_span (.inr ⟨N,hn,rfl⟩)) M
  have hz : Submodule.span ℝ F ≤ LinearMap.ker (cutLevel H S k v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M,hm,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    have e := cutLevel_indicator H S k hk v M
    rw [(onCut_iff _ _ _).mp hm] at e
    linarith
  have one : cutLevel H S k v (H.indicator A) = 1 := by
    linarith [cutLevel_indicator H S k hk v A]
  intro z mem
  obtain ⟨a,y,hy,eq⟩ := Submodule.mem_span_insert.mp (all mem)
  have zero : cutLevel H S k v y = 0 := hz hy
  let r : ℤ := k * (∑ e, if H.Incident v e then z e else 0) - ∑ e ∈ cutInterior H S, z e
  have real : (r:ℝ) = a := by
    have val := congrArg (cutLevel H S k v) eq
    rw [map_add,map_smul,zero,one,smul_eq_mul,mul_one,add_zero] at val
    rw [← val]
    change (r:ℝ) = (k:ℝ) * H.degree (fun e => (z e : ℝ)) v - ∑ e ∈ cutInterior H S, (z e : ℝ)
    simp [r,degree]
  let residual := z - r • imatch H A
  have sy : (fun e => (residual e : ℝ)) = y := by
    funext e
    have val := congrFun eq e
    change (z e : ℝ) = a * H.indicator A e + y e at val
    simp only [residual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul,
      imatch,Int.cast_ite,Int.cast_one,Int.cast_zero,real]
    unfold indicator at val
    linarith
  have rest := face_saturated H h.covers left right residual (sy.symm ▸ hy)
  let L := Submodule.span ℤ (Set.range (imatch H))
  have sub : faceLattice H S ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M,_,rfl⟩
    exact Submodule.subset_span ⟨M,rfl⟩
  simpa only [residual,sub_add_cancel] using
    L.add_mem (sub rest) (L.smul_mem r (show imatch H A ∈ L from Submodule.subset_span ⟨A,rfl⟩))

end General

open Presentation CutDecomposition MatchingPivots
variable {G : Presentation m} {H : Model G}

private theorem add_weights (A B : List (ℤ × BitVec m)) (e : Fin m) :
    edgeWeight e (A ++ B) = edgeWeight e A + edgeWeight e B := by
  induction A with
  | nil => simp [edgeWeight]
  | cons a l h => simp [edgeWeight,h,add_assoc]

private theorem mul_weights (a : ℤ) (A : List (ℤ × BitVec m)) (e : Fin m) :
    edgeWeight e (A.map fun b => (a*b.1,b.2)) = a * edgeWeight e A := by
  induction A with
  | nil => simp [edgeWeight]
  | cons b l h => simp [edgeWeight,h,mul_add,mul_ite]

private theorem signed_representation (real : Realizes H) (dist : DistinctStars G)
    (P : H.Matching → Prop) {u : Active G → ℤ}
    (hu : u ∈ Submodule.span ℤ {x | ∃ M, P M ∧ imatch H M = x}) :
    ∃ xs : List (ℤ × BitVec m),
      (∀ t ∈ xs, G.PerfectMatching t.2 ∧ ∃ M, P M ∧ decode M = t.2) ∧
      ∀ e : Active G, edgeWeight e.val xs = u e := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨M,hm,rfl⟩ := h
    refine ⟨[(1,decode M)],?_,fun e => ?_⟩
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨decode_perfect real dist M,M,hm,rfl⟩
    · simp only [edgeWeight,imatch,decode_bit,add_zero]
  | zero => exact ⟨[],by simp,fun _ => rfl⟩
  | add a b _ _ ih jh =>
    obtain ⟨A,ha,va⟩ := ih
    obtain ⟨B,hb,vb⟩ := jh
    exact ⟨A++B,fun t ht => (List.mem_append.mp ht).elim (ha t) (hb t),
      fun e => by rw [add_weights,va e,vb e]; rfl⟩
  | smul r a _ ih =>
    obtain ⟨A,ha,va⟩ := ih
    refine ⟨A.map (fun t => (r*t.1,t.2)),?_,fun e => ?_⟩
    · intro t ht
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
      exact ha b hb
    · rw [mul_weights,va e]
      rfl

theorem integral_on_shores (real : Realizes H) (dist : DistinctStars G)
    {S} (face : ProperCut H S) (left : Saturated (H.onSide S))
    (right : Saturated (H.onSide Sᶜ)) : integralOnCutFace G (H.cut S) := by
  intro z hz
  have sub : oneCrossingVectors G (H.cut S) ⊆
      {x | ∃ M ∈ onCut H S, H.indicator M = x} := by
    rintro _ ⟨x,hx,one,rfl⟩
    have eq : H.indicator (encode real dist x hx) = MatchingPivots.indicator G x := by
      funext e
      simp only [LooplessGraph.indicator,MatchingPivots.indicator,mem_encode]
    exact ⟨_,(onCut_iff _ _ _).mpr (by rw [eq]; exact one),eq⟩
  have member := face_saturated H face.covers left right z (Submodule.span_mono sub hz)
  obtain ⟨xs,hx,values⟩ := signed_representation real dist (fun M => M ∈ onCut H S) member
  refine ⟨xs,fun t ht => ?_,values⟩
  obtain ⟨perfect,M,hm,eq⟩ := hx t ht
  have val : MatchingPivots.indicator G (decode M) = H.indicator M := by
    funext e
    simp only [LooplessGraph.indicator,MatchingPivots.indicator,decode_bit]
  refine ⟨perfect,?_⟩
  rw [← eq,val]
  exact (onCut_iff H S M).mp hm

theorem lattice_from_contractions (real : Realizes H) (dist : DistinctStars G)
    (ends : TwoEnds G) (law : UniformLaw G) {S} (face : MaximalCut H S)
    (A : H.Matching) (three : H.cutMass (H.indicator A) S = 3)
    (left : Saturated (H.onSide S)) (right : Saturated (H.onSide Sᶜ)) : G.MatchingLatticeOne :=
  lattice_of_maximal_cut real dist ends law face A three
    (integral_on_shores real dist face.toProperCut left right)

end HomologicalSnark.ActiveEdmonds
end

/-! Integer decomposition and induction at general contractions.
-/

open scoped Classical
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

def DegreeOnly : Prop :=
  ∀ x : E → ℝ, (∀ e, 0 ≤ x e) → (∀ v, H.degree x v = 1) → x ∈ H.constraintPolytope

def Covered : Prop := ∀ e, ∃ M : H.Matching, e ∈ M.val

private def degreeInt (v : V) : (E → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ e, if H.Incident v e then x e else 0
  map_add' _ _ := by simp only [Pi.add_apply,ite_add_ite,← Finset.sum_add_distrib]; simp
  map_smul' _ _ := by simp [Finset.mul_sum,mul_ite]

private theorem real_degree (v : V) (u : E → ℤ) :
    H.degree (fun e => (u e : ℝ)) v = (degreeInt H v u : ℝ) := by
  simp [degree,degreeInt]

private theorem match_degree (v : V) (M : H.Matching) : degreeInt H v (imatch H M) = 1 := by
  have h := real_degree H v (imatch H M)
  have eq : (fun e => (imatch H M e : ℝ)) = H.indicator M := by
    funext e
    simp [imatch,indicator]
  rw [eq,degree_indicator] at h
  exact_mod_cast h.symm

private theorem same_degree {u : E → ℤ} (hu : (fun e => (u e : ℝ)) ∈
    Submodule.span ℝ (Set.range H.indicator)) (v w : V) :
    degreeInt H v u = degreeInt H w u := by
  have eq (x) (hx : x ∈ Submodule.span ℝ (Set.range H.indicator)) :
      H.degree x v = H.degree x w := by
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨M,rfl⟩ := h; rw [degree_indicator,degree_indicator]
    | zero => simp [degree]
    | add a b _ _ h j =>
      have A := H.degree_linear a b 1 1 v
      have B := H.degree_linear a b 1 1 w
      simp only [one_smul,one_mul,h,j] at A B
      exact A.trans B.symm
    | smul r a _ h =>
      have A := H.degree_linear a a r 0 v
      have B := H.degree_linear a a r 0 w
      simp only [zero_smul,add_zero,zero_mul,h] at A B
      exact A.trans B.symm
  have h := eq _ hu
  rw [real_degree,real_degree] at h
  exact_mod_cast h

private theorem positive_lattice (bvn : DegreeOnly H) (k : ℕ)
    (u : E → ℤ) (nonneg : ∀ e, 0 ≤ u e) (deg : ∀ v, degreeInt H v u = k) :
    u ∈ Submodule.span ℤ (Set.range (imatch H)) := by
  let L := Submodule.span ℤ (Set.range (imatch H))
  induction k generalizing u with
  | zero =>
    have z : u = 0 := by
      funext e
      have le : u e ≤ degreeInt H (H.left e) u := by
        change u e ≤ ∑ f, if H.Incident (H.left e) f then u f else 0
        have h := Finset.single_le_sum (s:=Finset.univ)
          (f:=fun f => if H.Incident (H.left e) f then u f else 0)
          (fun i _ => ite_nonneg (nonneg _) le_rfl) (Finset.mem_univ e)
        simpa only [ite_eq_left (show H.Incident (H.left e) e from .inl rfl)] using h
      rw [deg] at le
      exact le_antisymm (by simpa using le) (nonneg e)
    rw [z]; exact L.zero_mem
  | succ k ih =>
    let c : ℝ := (k:ℝ)+1
    have cp : 0 < c := by unfold c; positivity
    let x := fun e => (u e : ℝ) / c
    have feas : x ∈ H.constraintPolytope := by
      apply bvn
      · exact fun e => div_nonneg (by exact_mod_cast nonneg e) cp.le
      · intro v
        have h := real_degree H v u
        rw [deg] at h
        change (∑ e, if H.Incident v e then (u e : ℝ)/c else 0) = 1
        have div : (∑ e, if H.Incident v e then (u e : ℝ)/c else 0) =
            H.degree (fun e => (u e : ℝ)) v / c := by
          simp [degree,div_eq_mul_inv,Finset.sum_mul,ite_mul]
        rw [div,h]
        push_cast
        exact div_self cp.ne'
    obtain ⟨M,hit⟩ := H.exists_supported_matching feas
    have next (e) : 0 ≤ (u - imatch H M) e := by
      by_cases he : e ∈ M.val
      · have pos : 0 < u e := by
          have h : 0 < (u e : ℝ)/c := hit e he
          exact_mod_cast (div_pos_iff_of_pos_right cp).mp h
        simp only [Pi.sub_apply,imatch,he,ite_true]
        omega
      · simpa [imatch,he] using nonneg e
    have d (v) : degreeInt H v (u - imatch H M) = k := by
      rw [map_sub,deg,match_degree]; omega
    simpa using L.add_mem (ih _ next d) (show imatch H M ∈ L from Submodule.subset_span ⟨M,rfl⟩)

/-- Shift a signed target by an actual matching combination, apply the
integer decomposition argument, then undo the shift. -/
theorem saturated_of_degree [Nonempty V] (covered : Covered H) (bvn : DegreeOnly H) :
    Saturated H := by
  intro u hu
  choose N on using covered
  let c (e) := max 0 (-u e)
  let a := ∑ e, c e • imatch H (N e)
  let L := Submodule.span ℤ (Set.range (imatch H))
  have al : a ∈ L := L.sum_mem (fun e _ => L.smul_mem _ (Submodule.subset_span ⟨N e,rfl⟩))
  have pos (e) : 0 ≤ (u+a) e := by
    have h : c e ≤ a e := by
      unfold a
      rw [Finset.sum_apply]
      have nonneg (f : E) (_ : f ∈ Finset.univ) : 0 ≤ (c f • imatch H (N f)) e := by
        simp only [Pi.smul_apply,smul_eq_mul,imatch]
        exact mul_nonneg (le_max_left _ _) (ite_nonneg zero_le_one le_rfl)
      simpa [imatch,on] using Finset.single_le_sum nonneg (Finset.mem_univ e)
    have le : -u e ≤ c e := le_max_right _ _
    rw [Pi.add_apply]; omega
  obtain ⟨v⟩ := ‹Nonempty V›
  have nn : 0 ≤ degreeInt H v (u+a) :=
    Finset.sum_nonneg fun e _ => ite_nonneg (pos e) le_rfl
  have reg (w) : degreeInt H w (u+a) = ((degreeInt H v (u+a)).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg nn,map_add,map_add,same_degree H hu w v]
    simp only [a,map_sum,map_smul,match_degree]
  simpa using L.sub_mem (positive_lattice H bvn _ (u+a) pos reg) al

private theorem single (v : V) (x : E → ℝ) : H.cutMass x {v} = H.degree x v := by
  have eq : H.cut {v} = Finset.univ.filter (H.Incident v) := by
    ext e
    simp only [mem_cut,Crosses,Finset.mem_singleton,Finset.mem_filter,Finset.mem_univ,
      true_and,Incident]
    have diff := H.loopless e
    grind
  rw [cutMass,eq,Finset.sum_filter,degree]

private theorem nontrivial (S : Finset V) (odd : Odd S.card) (even : Even (Fintype.card V))
    (x : E → ℝ) (reg : ∀ v, H.degree x v = 1) (neq : H.cutMass x S ≠ 1) :
    1 < S.card ∧ 1 < Sᶜ.card := by
  have h (D : Finset V) (same : H.cut D = H.cut S) : D.card ≠ 1 := by
    intro eq
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp eq
    exact neq ((show H.cutMass x S = H.cutMass x {v} by rw [cutMass,cutMass,same]).trans
      ((single H v x).trans (reg v)))
  have left := h S rfl
  have right := h Sᶜ (H.cut_compl S)
  have add := Finset.card_add_card_compl S
  obtain ⟨a,ha⟩ := odd
  obtain ⟨b,hb⟩ := even
  omega

theorem cut_of_non_degree [Nonempty E] (covered : Covered H) (even : Even (Fintype.card V))
    (bad : ¬ DegreeOnly H) :
    ∃ S : Finset V, Odd S.card ∧ 1 < S.card ∧ 1 < Sᶜ.card ∧
      ∀ e, ∃ M ∈ onCut H S, e ∈ M.val := by
  unfold DegreeOnly at bad
  push Not at bad
  obtain ⟨x,nn,reg,fail⟩ := bad
  let cuts := Finset.univ.filter fun D : Finset V => Odd D.card ∧ H.cutMass x D < 1
  have nonempty : cuts.Nonempty := by
    by_contra none
    apply fail
    exact ⟨nn,reg,fun D ho => le_of_not_gt fun lt => none
      ⟨D,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,lt⟩⟩⟩
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨M,_⟩ := covered e
  haveI : Nonempty H.Matching := ⟨M⟩
  have cardP : 0 < (Fintype.card H.Matching : ℝ) := by exact_mod_cast Fintype.card_pos
  let w := fun _ : H.Matching => (Fintype.card H.Matching : ℝ)⁻¹
  have wp (N) : 0 < w N := inv_pos.mpr cardP
  have total : ∑ N, w N = 1 := by
    simp only [w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ cardP.ne'
  let y := H.mean w
  have feas : y ∈ H.constraintPolytope := H.polytope_subset_constraintPolytope
    ((H.mem_polytope_iff y).mpr ⟨w,⟨fun N => (wp N).le,total⟩,rfl⟩)
  have pos (d) : 0 < y d := by
    obtain ⟨N,hit⟩ := covered d
    exact Finset.sum_pos' (fun a _ => mul_nonneg (wp a).le (H.indicator_nonneg _ _))
      ⟨N,Finset.mem_univ _,by simpa [indicator,hit] using wp N⟩
  let slope (D) := (H.cutMass y D - 1) / (H.cutMass y D - H.cutMass x D)
  obtain ⟨S,hS,minimal⟩ := Finset.exists_min_image cuts slope nonempty
  obtain ⟨odd,lt⟩ := (Finset.mem_filter.mp hS).2
  have ge := feas.2.2 S odd
  have diff : 0 < H.cutMass y S - H.cutMass x S := by linarith
  let t := slope S
  have tp : 0 ≤ t := div_nonneg (by linarith : 0 ≤ H.cutMass y S - 1) diff.le
  have small : t < 1 := (div_lt_iff₀ diff).mpr (by linarith)
  let z := (1-t) • y + t • x
  have positive (e) : 0 < z e :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr small) (pos _)) (mul_nonneg tp (nn _))
  have face : H.cutMass z S = 1 := by
    have ratio : t * (H.cutMass y S - H.cutMass x S) = H.cutMass y S - 1 :=
      div_mul_cancel₀ _ diff.ne'
    unfold z
    rw [cutMass_linear]
    linarith
  have good : z ∈ H.constraintPolytope := by
    refine ⟨fun e => (positive e).le,fun v => ?_,fun D ho => ?_⟩
    · unfold z
      rw [degree_linear,feas.2.1,reg]
      ring
    · unfold z
      rw [cutMass_linear]
      have g := feas.2.2 D ho
      by_cases less : H.cutMass x D < 1
      · have ratio : t ≤ slope D := minimal D (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,less⟩)
        have bound := (le_div_iff₀ (by linarith : 0 < H.cutMass y D - H.cutMass x D)).mp ratio
        linarith
      · linarith [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr small.le),
          mul_le_mul_of_nonneg_left (le_of_not_gt less) tp]
  obtain ⟨l,r⟩ := nontrivial H S odd even x reg lt.ne
  refine ⟨S,odd,l,r,fun d => ?_⟩
  obtain ⟨N,hit,h⟩ := separating_of_positive H even good positive S odd face d
  exact ⟨N,(onCut_iff _ _ _).mpr h,hit⟩

def InternalTight (S : Finset V) : Prop :=
  Odd S.card ∧ 1 < S.card ∧ 1 < Sᶜ.card ∧ ∀ M, M ∈ onCut H S

def NoTriple : Prop :=
  ∀ S, MaximalCut H S → ∀ A, H.cutMass (H.indicator A) S ≠ 3

/-- A step only uses a tight cut, or a proper maximal cut at which
a triple crossing has been established. -/
def Step (S : Finset V) : Prop :=
  InternalTight H S ∨ (MaximalCut H S ∧ ∃ A, H.cutMass (H.indicator A) S = 3)

structure Failure : Prop where
  edges : Nonempty E
  even : Even (Fintype.card V)
  covered : Covered H
  fails : ¬ Saturated H

theorem covered_side {S} (cover : ∀ e, ∃ N ∈ onCut H S, e ∈ N.val) : Covered (H.onSide S) := by
  intro e
  obtain ⟨N,on,hit⟩ := cover e.val
  obtain ⟨L,hl⟩ := restrict_perfect H S N on
  exact ⟨L,(hl e).mpr hit⟩

private theorem side_failure (edges : Nonempty E) {S : Finset V}
    (odd : Odd S.card) (cover : ∀ e, ∃ N ∈ onCut H S, e ∈ N.val)
    (fail : ¬ Saturated (H.onSide S)) : Failure (H.onSide S) := by
  obtain ⟨e⟩ := edges
  obtain ⟨N,hn,_⟩ := cover e
  obtain ⟨L,_⟩ := restrict_perfect H S N hn
  obtain ⟨k,hk⟩ := odd
  refine ⟨⟨H.boundaryEdge S L⟩,?_,covered_side H cover,fail⟩
  rw [Fintype.card_option,Fintype.card_coe]
  exact ⟨k+1,by omega⟩

theorem descend (failure : Failure H) {S} (step : Step H S) :
    Fintype.card (Option ↥S) < Fintype.card V ∧
    Fintype.card (Option ↥(Sᶜ : Finset V)) < Fintype.card V ∧
    (Failure (H.onSide S) ∨ Failure (H.onSide Sᶜ)) := by
  letI := failure.edges
  have data : Odd S.card ∧ 1 < S.card ∧ 1 < Sᶜ.card ∧
      (∀ e, ∃ M ∈ onCut H S, e ∈ M.val) ∧
      (Saturated (H.onSide S) → Saturated (H.onSide Sᶜ) → Saturated H) := by
    rcases step with ⟨odd,l,r,all⟩|⟨maximal,M,three⟩
    · refine ⟨odd,l,r,?_,saturated_of_tight H S all failure.covered⟩
      intro e
      obtain ⟨N,he⟩ := failure.covered e
      exact ⟨N,all N,he⟩
    · obtain ⟨l,r⟩ := nontrivial H S maximal.odd failure.even (H.indicator M)
        (H.degree_indicator M) (by rw [three]; norm_num)
      exact ⟨maximal.odd,l,r,maximal.covers,saturated_of_triple H failure.even maximal M three⟩
  obtain ⟨odd,l,r,cover,combine⟩ := data
  have size := Finset.card_add_card_compl S
  rw [Fintype.card_option,Fintype.card_option,Fintype.card_coe,Fintype.card_coe]
  refine ⟨by omega,by omega,?_⟩
  by_cases sat : Saturated (H.onSide S)
  · have other : Odd Sᶜ.card := by
      obtain ⟨k,hk⟩ := odd
      obtain ⟨j,hj⟩ := failure.even
      exact ⟨j-k-1,by omega⟩
    exact .inr (side_failure H failure.edges other (by rw [on_comp]; exact cover)
      (fun h => failure.fails (combine sat h)))
  · exact .inl (side_failure H failure.edges odd cover sat)

theorem no_step (failure : Failure H) (none : ∀ S, ¬ Step H S) :
    (∀ S, ¬ InternalTight H S) ∧ ¬ DegreeOnly H ∧
    (∃ S, MaximalCut H S) ∧ NoTriple H := by
  letI := failure.edges
  obtain ⟨e⟩ := failure.edges
  haveI : Nonempty V := ⟨H.left e⟩
  have bad : ¬ DegreeOnly H := fun h => failure.fails (saturated_of_degree H failure.covered h)
  refine ⟨fun S h => none S (.inl h),bad,?_,fun S h M three => none S (.inr ⟨h,M,three⟩)⟩
  obtain ⟨S,odd,l,r,cov⟩ := cut_of_non_degree H failure.covered failure.even bad
  have proper : ∃ M, M ∉ onCut H S := by
    by_contra! all
    exact none _ (.inl ⟨odd,l,r,all⟩)
  obtain ⟨T,_,maximal⟩ := enlarge H (S:=S) ⟨odd,proper,cov⟩
  exact ⟨T,maximal⟩

/-- A finite decomposition. A successful tree ends in degree-only graphs.
A failed tree has an obstruction on at least one side of each admissible
choice of cut. The definition contains no lattice or cover assumption. -/
def Resolves : ℕ → {V E : Type} → [Fintype V] → [Fintype E] →
    [DecidableEq V] → [DecidableEq E] → LooplessGraph V E → Prop
  | 0, _, _, _, _, _, _, G => DegreeOnly G
  | n+1, _, _, _, _, _, _, G => DegreeOnly G ∨
    ∃ S, Step G S ∧ Resolves n (G.onSide S) ∧ Resolves n (G.onSide Sᶜ)

theorem failure_blocks (failure : Failure H) (n : ℕ) : ¬ Resolves n H := by
  induction n generalizing V E with
  | zero =>
    obtain ⟨e⟩ := failure.edges
    letI : Nonempty V := ⟨H.left e⟩
    exact fun b => failure.fails (saturated_of_degree H failure.covered b)
  | succ n ih =>
    rintro (degree | ⟨S,step,l,r⟩)
    · obtain ⟨e⟩ := failure.edges
      letI : Nonempty V := ⟨H.left e⟩
      exact failure.fails (saturated_of_degree H failure.covered degree)
    · rcases (descend H failure step).2.2 with a|b
      · exact ih _ a l
      · exact ih _ b r

theorem saturation_by_descent [Nonempty E] (covered : Covered H) (even : Even (Fintype.card V))
    {n} (proof : Resolves n H) : Saturated H :=
  of_not_not fun fail => failure_blocks H ⟨inferInstance,even,covered,fail⟩ n proof

open Presentation CutDecomposition MatchingPivots

/-- Apply a successful decomposition on the active graph to an actual
terminal component, with unused root labels handled by the lattice lift. -/
theorem lattice_one_by_descent {G : Presentation m} {K : Model G} (real : Realizes K)
    (dist : DistinctStars G) (ends : TwoEnds G) (law : UniformLaw G)
    {n} (proof : Resolves n K) : G.MatchingLatticeOne := by
  by_contra fail
  obtain ⟨S,maximal⟩ := maximal_cut_of_failure real dist ends law fail
  obtain ⟨k,hk⟩ := maximal.odd
  obtain ⟨v,_⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  letI : Nonempty (Active G) := ⟨⟨(G.stars.get v).1,_,G.stars.get_mem v,.inl rfl⟩⟩
  have even : Even (Fintype.card (Vertices G)) := by simpa [Vertices] using even_vertices ends
  have cover : Covered K := by
    intro e
    obtain ⟨M,_,hit⟩ := maximal.covers e
    exact ⟨M,hit⟩
  have sat := saturation_by_descent K cover even proof
  let W := Submodule.span ℝ (Set.range K.indicator)
  have mem : (fun _ : Active G => (1:ℝ)) ∈ W := by
    have col (i) (hi : i ∈ law.support) : MatchingPivots.indicator G (law.matching i) ∈ W := by
      apply Submodule.subset_span
      refine ⟨encode real dist _ (law.perfect i hi),?_⟩
      funext e
      simp only [MatchingPivots.indicator,LooplessGraph.indicator,mem_encode]
    have h := W.sum_mem fun i (hi : i ∈ law.support) => W.smul_mem (3 * law.weight i) (col i hi)
    convert h using 1
    funext e
    change 1 = (∑ i ∈ law.support,
      (3 * law.weight i) • MatchingPivots.indicator G (law.matching i)) e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,
      MatchingPivots.indicator,law.marginal]
    norm_num
  have member := sat (fun _ => 1) (by simpa using mem)
  have eq : Set.range (imatch K) = {x | ∃ M, True ∧ imatch K M = x} := by
    ext x; simp [Set.mem_range]
  rw [eq] at member
  obtain ⟨xs,valid,val⟩ := signed_representation real dist (fun _ => True) member
  obtain ⟨A,_⟩ := maximal.proper
  exact fail (lattice_one_of_active (decode_perfect real dist A) xs
    (fun t ht => (valid t ht).1) (fun e he => val ⟨e,he⟩))

theorem odd_cover_by_descent {G : Presentation m} {K : Model G} (real : Realizes K)
    (dist : DistinctStars G) (ends : TwoEnds G) (law : UniformLaw G)
    {n} (proof : Resolves n K) : OddMatchingCover G :=
  odd_cover_of_lattice_one dist (lattice_one_by_descent real dist ends law proof)

end HomologicalSnark.ActiveEdmonds
end
