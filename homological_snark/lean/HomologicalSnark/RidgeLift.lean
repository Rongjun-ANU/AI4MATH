import HomologicalSnark.PortPairs

/-! A degree-zero integral direction between distinct full-support facets.
Choose the shore on which two matchings with the same exit disagree.
The odd half of that shore has interchangeable boundary endpoints.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

namespace PortPairs

def Joint (A B : Finset V) := ∀ e, ∃ M ∈ onCut H A, M ∈ onCut H B ∧ e ∈ M.val

theorem single_cross {A B : Finset V} (odd : Odd (A ∩ B).card) {M : H.Matching}
    (a : M ∈ onCut H A) (b : M ∈ onCut H B) : M ∈ onCut H (A ∩ B) := by
  have sub : M.val ∩ H.cut (A ∩ B) ⊆ M.val ∩ H.cut A ∪ M.val ∩ H.cut B := by
    intro e
    simp only [Finset.mem_union,Finset.mem_inter,mem_cut,Crosses]
    tauto
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [onCut_iff,cut_number,Nat.cast_eq_one] at a b ⊢
  obtain ⟨k,h⟩ := matching_cut_size H M (A ∩ B)
  obtain ⟨j,t⟩ := odd
  omega

/-- Deleting the unique exit gives a signed incidence vector on the shore
with a hole at its endpoint. -/
theorem hole {X : Finset V} {M : H.Matching} (on : M ∈ onCut H X)
    {e} (mem : e ∈ M.val) (cross : H.Crosses X e) {u} (hu : u ∈ X) (inc : H.Incident u e) :
    (fun v => (if v ∈ X then (1:ℝ) else 0)) - point u ∈ internal H X := by
  let F := M.val.filter (fun d => H.left d ∈ X ∧ H.right d ∈ X)
  have eq : (fun v => (if v ∈ X then (1:ℝ) else 0)) - point u = ∑ d ∈ F, column H d := by
    funext v
    rw [Pi.sub_apply,Finset.sum_apply]
    simp_rw [col_val]
    rw [Finset.sum_boole]
    by_cases h : v ∈ X ∧ v ≠ u
    · obtain ⟨d,⟨hd,id⟩,uniq⟩ := M.property v
      have ne : d ≠ e := by
        intro he; subst d
        unfold Crosses at cross
        unfold Incident at id inc
        grind
      have no : ¬ H.Crosses X d := fun c => ne (((one_port H X M).mp on).unique ⟨hd,c⟩ ⟨mem,cross⟩)
      have inside : H.left d ∈ X ∧ H.right d ∈ X := by
        unfold Incident at id
        unfold Crosses at no
        grind
      have eq : F.filter (H.Incident v) = {d} := by
        ext a
        simp only [F,Finset.mem_filter,Finset.mem_singleton]
        exact ⟨fun k => uniq a ⟨k.1.1,k.2⟩,by rintro rfl; exact ⟨⟨hd,inside⟩,id⟩⟩
      simp [eq,h.1,point,Pi.single_apply,h.2]
    · have eq : F.filter (H.Incident v) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨z,id⟩ := Finset.mem_filter.mp hd
        obtain ⟨memD,l,r⟩ := Finset.mem_filter.mp z
        have hv : v ∈ X := by unfold Incident at id; grind
        have ve := of_not_not (show ¬ v ≠ u from fun ne => h ⟨hv,ne⟩)
        subst v
        have de := (M.property u).unique ⟨memD,id⟩ ⟨mem,inc⟩
        subst d
        exact cross.elim (fun a => a.2 r) (fun a => a.1 l)
      rw [eq,Finset.card_empty,Nat.cast_zero]
      by_cases same : v = u
      · subst v; simp [hu,point]
      · have off : v ∉ X := fun k => h ⟨k,same⟩
        simp [off,point,Pi.single_apply,same]
  rw [eq]
  exact (internal H X).sum_mem fun d hd =>
    col_in H (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2

theorem exchange {A B : Finset V} (odd : Odd (A ∩ B).card) (joint : Joint H A B)
    {e d} (he : e ∈ band H A B) (hd : d ∈ band H A B) :
    point (endpoint H B e) - point (endpoint H B d) ∈ internal H (A ∩ B) := by
  have entry (g) (hg : g ∈ band H A B) :
      (fun v => (if v ∈ A ∩ B then (1:ℝ) else 0)) - point (endpoint H B g) ∈ internal H (A ∩ B) := by
    obtain ⟨M,a,b,hit⟩ := joint g
    obtain ⟨l,r,c⟩ := (band_mem H).mp hg
    apply hole H (single_cross H odd a b) hit _ (endpoint_mem H hg)
    · unfold endpoint Incident; split <;> simp
    · simpa [Crosses,l,r] using c
  convert (internal H (A ∩ B)).sub_mem (entry d hd) (entry e he) using 1
  abel

theorem cancel_endpoints {A B : Finset V} (odd : Odd (A ∩ B).card) (joint : Joint H A B)
    {M N : H.Matching} {p : E} (m : M ∈ onCut H A) (n : N ∈ onCut H A)
    (pm : p ∈ M.val) (pn : p ∈ N.val) (pc : H.Crosses A p)
    (diff : (M.val ∩ band H A B).card ≠ (N.val ∩ band H A B).card) :
    ∃ e ∈ band H A B, ∃ d ∈ band H A B,
      point (endpoint H B e) + point (endpoint H B d) ∈ internal H (A ∩ B) ∧
      point (endpoint H Bᶜ e) + point (endpoint H Bᶜ d) ∈ internal H (A ∩ Bᶜ) := by
  obtain ⟨u,hu,v,hv,pair⟩ := some_pair H m n pm pn pc diff
  obtain ⟨e,h,d,k,both⟩ := some_pair H (B:=Bᶜ) m n pm pn pc (by rwa [band_compl])
  rw [band_compl] at h k
  refine ⟨e,h,d,k,?_,both⟩
  let W := internal H (A ∩ B)
  convert W.add_mem (W.add_mem (exchange H odd joint h hu) (exchange H odd joint k hv)) pair using 1
  abel

def castZ (z : E → ℤ) : E → ℝ := fun e => (z e : ℝ)
def edgeUnit (e : E) : E → ℤ := Pi.single e 1

@[simp] theorem castZ_add (z w : E → ℤ) : castZ (z+w) = castZ z + castZ w := by
  funext e; simp [castZ]
@[simp] theorem castZ_sub (z w : E → ℤ) : castZ (z-w) = castZ z - castZ w := by
  funext e; simp [castZ]
@[simp] theorem castZ_smul (k : ℤ) (z : E → ℤ) : castZ (k • z) = (k:ℝ) • castZ z := by
  funext e; simp [castZ]
@[simp] theorem castZ_edge (e : E) : castZ (edgeUnit e) = Pi.single e 1 := by
  funext d; simp [castZ,edgeUnit,Pi.single_apply]

def mass (A : Finset V) : (E → ℝ) →ₗ[ℝ] ℝ where
  toFun x := H.cutMass x A
  map_add' x y := by simp [cutMass,Finset.sum_add_distrib]
  map_smul' k x := by simp [cutMass,Finset.mul_sum]

theorem degree_unit (e) : degrees H (castZ (edgeUnit e)) = column H e := by
  funext v
  rw [col_val,castZ_edge]
  change (∑ d, if H.Incident v d then (Pi.single e (1:ℝ) : E → ℝ) d else 0) = _
  rw [← Finset.sum_filter]
  simp [Pi.single_apply]

theorem mass_unit (A) (e) : mass H A (castZ (edgeUnit e)) = if H.Crosses A e then 1 else 0 := by
  rw [castZ_edge]
  change (∑ d ∈ H.cut A, (Pi.single e (1:ℝ) : E → ℝ) d) = _
  simp [Pi.single_apply]

theorem realize_internal {X A B : Finset V}
    (within : ∀ e, H.left e ∈ X → H.right e ∈ X → ¬H.Crosses A e ∧ ¬H.Crosses B e)
    {x} (mem : x ∈ internal H X) :
    ∃ z : E → ℤ, degrees H (castZ z) = x ∧ mass H A (castZ z) = 0 ∧ mass H B (castZ z) = 0 := by
  unfold internal at mem
  induction mem using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,l,r,rfl⟩ := h
    exact ⟨edgeUnit e,degree_unit H _,by rw [mass_unit,if_neg (within _ l r).1],
      by rw [mass_unit,if_neg (within _ l r).2]⟩
  | zero =>
    have z : castZ (0 : E → ℤ) = 0 := by funext e; simp [castZ]
    exact ⟨0,by rw [z,map_zero],by rw [z,map_zero],by rw [z,map_zero]⟩
  | add _ _ _ _ i j =>
    obtain ⟨z,d,a,b⟩ := i
    obtain ⟨w,f,c,e⟩ := j
    exact ⟨z+w,by simp [d,f],by simp [a,c],by simp [b,e]⟩
  | smul c _ _ i =>
    obtain ⟨z,d,a,b⟩ := i
    refine ⟨c • z,?_,?_,?_⟩
    · rw [castZ_smul,map_smul,d,Int.cast_smul_eq_zsmul]
    · rw [castZ_smul,map_smul,a,smul_zero]
    · rw [castZ_smul,map_smul,b,smul_zero]

def Direction (A B : Finset V) :=
  ∃ z : E → ℤ, degrees H (castZ z) = 0 ∧ mass H A (castZ z) = 0 ∧ mass H B (castZ z) = 2

theorem direction_of_odd {A B : Finset V} (odd : Odd (A ∩ B).card) (joint : Joint H A B)
    {M N : H.Matching} {p : E} (m : M ∈ onCut H A) (n : N ∈ onCut H A)
    (pm : p ∈ M.val) (pn : p ∈ N.val) (pc : H.Crosses A p)
    (diff : (M.val ∩ band H A B).card ≠ (N.val ∩ band H A B).card) : Direction H A B := by
  obtain ⟨e,he,d,hd,i,j⟩ := cancel_endpoints H odd joint m n pm pn pc diff
  obtain ⟨x,dx,ax,bx⟩ := realize_internal H (A:=A) (B:=B)
    (fun _ l r => by simp only [Finset.mem_inter] at l r; simp [Crosses,l,r]) i
  obtain ⟨y,dy,ay,by'⟩ := realize_internal H (A:=A) (B:=B)
    (fun _ l r => by simp only [Finset.mem_inter,Finset.mem_compl] at l r; simp [Crosses,l,r]) j
  obtain ⟨le,re,ce⟩ := (band_mem H).mp he
  obtain ⟨ld,rd,cd⟩ := (band_mem H).mp hd
  refine ⟨edgeUnit e + edgeUnit d - (x+y),?_,?_,?_⟩
  · simp only [castZ_sub,castZ_add,map_sub,map_add,degree_unit,dx,dy,endpoint_split H B]
    abel
  · simp only [castZ_sub,castZ_add,map_sub,map_add,mass_unit,ax,ay]; simp [Crosses,le,re,ld,rd]
  · simp only [castZ_sub,castZ_add,map_sub,map_add,mass_unit,bx,by',if_pos ce,if_pos cd]; norm_num


theorem of_disagreement {A B : Finset V} (odd : Odd A.card) (joint : Joint H A B)
    {M N : H.Matching} {p : E} (m : M ∈ onCut H A) (n : N ∈ onCut H A)
    (pm : p ∈ M.val) (pn : p ∈ N.val) (pc : H.Crosses A p)
    (diff : (M.val ∩ band H A B).card ≠ (N.val ∩ band H A B).card) : Direction H A B := by
  by_cases h : Odd (A ∩ B).card
  · exact direction_of_odd H h joint m n pm pn pc diff
  have alt : Odd (A ∩ Bᶜ).card := by
    have count : (A ∩ B).card + (A ∩ Bᶜ).card = A.card := by
      rw [← Finset.card_union_of_disjoint (by simp [Finset.disjoint_left]; grind)]
      congr 1
      ext x
      simp
    rw [Nat.odd_iff] at odd h ⊢
    omega
  have j : Joint H A Bᶜ := by unfold Joint; rw [on_comp]; exact joint
  obtain ⟨z,d,a,b⟩ := direction_of_odd H alt j m n pm pn pc (by rwa [band_compl])
  exact ⟨z,d,a,by simpa [mass,cutMass] using b⟩

theorem split_count {A : Finset V} (B : Finset V) {M : H.Matching} {p : E}
    (m : M ∈ onCut H A) (pm : p ∈ M.val) (pc : H.Crosses A p) :
    (M.val ∩ H.cut B).card = (M.val ∩ band H A B).card + (M.val ∩ band H Aᶜ B).card +
      if H.Crosses B p then 1 else 0 := by
  let count (D : Finset E) (e : E) := if e ∈ D then (1:ℕ) else 0
  have eq (D) : ∑ e ∈ M.val, count D e = (M.val ∩ D).card := by
    simp only [count,Finset.sum_boole,Nat.cast_id]
    congr 1
  have total : ∑ e ∈ M.val, (if e = p then (if H.Crosses B p then 1 else 0) else 0) =
      (if H.Crosses B p then (1:ℕ) else 0) := by simp [pm]
  rw [← eq,← eq,← eq,← total,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have h : H.Crosses A e ↔ e = p :=
    ⟨fun c => ((one_port H A M).mp m).unique ⟨he,c⟩ ⟨pm,pc⟩,fun a => a.symm ▸ pc⟩
  by_cases same : e = p
  · subst e
    have f : p ∉ band H A B := by rw [band_mem]; unfold Crosses at pc; grind
    have g : p ∉ band H Aᶜ B := by rw [band_mem]; simp only [Finset.mem_compl]; unfold Crosses at pc; grind
    simp only [count,mem_cut,if_neg f,if_neg g,ite_true,zero_add,eq_self]
  · have both : H.left e ∈ A ↔ H.right e ∈ A := by unfold Crosses at h; tauto
    by_cases l : H.left e ∈ A <;> simp [count,← both,l,same]

/-- Two different maximal separating faces meeting in full support
supply a primitive integral direction, even without a triple crossing. -/
theorem direction {A B : Finset V} (even : Even (Fintype.card V))
    (a : MaximalCut H A) (b : MaximalCut H B)
    (ne : onCut H A ≠ onCut H B) (joint : Joint H A B) : Direction H A B := by
  have non : ¬ onCut H A ⊆ onCut H B := fun sub => ne
    (Finset.Subset.antisymm sub (a.largest B b.odd b.proper sub))
  obtain ⟨M,m,out⟩ := Finset.not_subset.mp non
  obtain ⟨p,⟨pm,pc⟩,_⟩ := (one_port H A M).mp m
  obtain ⟨N,n,k,pn⟩ := joint p
  have diff : (M.val ∩ H.cut B).card ≠ (N.val ∩ H.cut B).card := by
    rw [onCut_iff,cut_number,Nat.cast_eq_one] at k out
    rwa [k]
  rw [split_count H B m pm pc,split_count H B n pn pc] at diff
  by_cases h : (M.val ∩ band H A B).card = (N.val ∩ band H A B).card
  · have other : Odd Aᶜ.card := by
      have q := Finset.card_add_card_compl A
      obtain ⟨j,hj⟩ := a.odd
      obtain ⟨i,hi⟩ := even
      rw [Nat.odd_iff]; omega
    have j : Joint H Aᶜ B := by unfold Joint; rw [on_comp]; exact joint
    have c := (H.crosses_compl A p).mpr pc
    obtain ⟨z,d,x,y⟩ := of_disagreement H other j (by rwa [on_comp]) (by rwa [on_comp])
      pm pn c (by omega)
    exact ⟨z,d,by simpa [mass,cutMass] using x,y⟩
  · exact of_disagreement H a.odd joint m n pm pn pc h

end PortPairs

end HomologicalSnark.ActiveEdmonds
end
