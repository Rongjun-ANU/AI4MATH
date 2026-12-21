import HomologicalSnark.RidgeSaturation

/-! Descent through a coordinate facet, retaining exactly the edge labels
covered on the facet. No assertion about a deleted graph is assumed.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

def FullDirections : Prop :=
  ∀ x : E → ℝ, (∀ v, H.degree x v = 0) → x ∈ realSpace H

def Coordinate (e : E) : Prop :=
  ∀ x ∈ realSpace H, x e = 0 →
    x ∈ Submodule.span ℝ {y | ∃ M : H.Matching, e ∉ M.val ∧ H.indicator M = y}

def allowed (e : E) := Finset.univ.filter fun d => ∃ M : H.Matching, e ∉ M.val ∧ d ∈ M.val

@[simp] theorem allowed_iff {e d} : d ∈ allowed H e ↔
    ∃ M : H.Matching, e ∉ M.val ∧ d ∈ M.val := by simp [allowed]

@[simp] theorem dropped (e) : e ∉ allowed H e := by
  rintro h
  obtain ⟨M,a,b⟩ := (allowed_iff H).mp h
  exact a b

def restrictEdges (A : Finset E) : LooplessGraph V ↥A where
  left e := H.left e.val
  right e := H.right e.val
  loopless e := H.loopless e.val

abbrev deletion (e : E) := restrictEdges H (allowed H e)

theorem matching_restrict {A : Finset E} {M : H.Matching} (sub : M.val ⊆ A) :
    ∃ N : (restrictEdges H A).Matching, ∀ d : ↥A, d ∈ N.val ↔ d.val ∈ M.val := by
  let T := Finset.univ.filter (fun d : ↥A => d.val ∈ M.val)
  have eq (d : ↥A) : d ∈ T ↔ d.val ∈ M.val := by simp [T]
  refine ⟨⟨T,?_⟩,eq⟩
  intro v
  obtain ⟨e,⟨he,hit⟩,uniq⟩ := M.property v
  exact ⟨⟨e,sub he⟩,⟨(eq _).mpr he,hit⟩,fun d h => Subtype.ext
    (uniq _ ⟨(eq d).mp h.1,h.2⟩)⟩

def zeroExtend {R : Type} [Zero R] (A : Finset E) (z : ↥A → R) (d : E) : R :=
  if h : d ∈ A then z ⟨d,h⟩ else 0

@[simp] theorem zeroExtend_mem {R : Type} [Zero R] (A : Finset E) (z : ↥A → R) (d : ↥A) :
    zeroExtend A z d.val = z d := by simp [zeroExtend,d.property]

theorem zeroExtend_degree (A : Finset E) (x : ↥A → ℝ) (v : V) :
    H.degree (zeroExtend A x) v = (restrictEdges H A).degree x v := by
  have t : (fun e : ↥A => zeroExtend A x e.val) = x := funext (zeroExtend_mem A x)
  conv_rhs => rw [← t]
  unfold degree
  convert! (sum_subtype_supported (fun e => e ∈ A)
    (fun e => if H.Incident v e then zeroExtend A x e else 0)
    (by intro e he; simp [zeroExtend,he])).symm using 3
  all_goals first | rfl | apply Subsingleton.elim

theorem matching_extend {A : Finset E} (N : (restrictEdges H A).Matching) :
    ∃ M : H.Matching, imatch H M = zeroExtend A (imatch (restrictEdges H A) N) := by
  let T := N.val.image Subtype.val
  have eq (e) : e ∈ T ↔ ∃ d ∈ N.val, d.val = e := Finset.mem_image
  have perfect : H.IsPerfectMatching T := by
    intro v
    obtain ⟨a,⟨ha,hit⟩,uniq⟩ := N.property v
    refine ⟨a.val,⟨(eq _).mpr ⟨a,ha,rfl⟩,hit⟩,?_⟩
    rintro e ⟨he,h⟩
    obtain ⟨d,hd,rfl⟩ := (eq _).mp he
    exact congrArg Subtype.val (uniq d ⟨hd,h⟩)
  refine ⟨⟨T,perfect⟩,?_⟩
  funext e
  by_cases he : e ∈ A
  · have iff : e ∈ T ↔ (⟨e,he⟩ : ↥A) ∈ N.val := by
      rw [eq]
      exact ⟨by rintro ⟨d,hd,rfl⟩; exact hd,fun h => ⟨_,h,rfl⟩⟩
    simp only [imatch,zeroExtend,dite_eq_left he,iff]
  · have off : e ∉ T := by
      intro h
      obtain ⟨d,_,rfl⟩ := (eq _).mp h
      exact he d.property
    simp [imatch,off,zeroExtend,he]

theorem deletion_covered (e : E) : Covered (deletion H e) := by
  intro d
  obtain ⟨M,avoid,hit⟩ := (allowed_iff H).mp d.property
  have sub : M.val ⊆ allowed H e := fun a h => (allowed_iff H).mpr ⟨M,avoid,h⟩
  obtain ⟨N,eq⟩ := matching_restrict H sub
  exact ⟨N,(eq d).mpr hit⟩

theorem projection_of_face {e} (coord : Coordinate H e) {x} (mem : x ∈ realSpace H)
    (zero : x e = 0) :
    (∀ d ∉ allowed H e, x d = 0) ∧
    (fun d : ↥(allowed H e) => x d.val) ∈ realSpace (deletion H e) := by
  have m := coord x mem zero
  let W := realSpace (deletion H e)
  clear mem zero
  induction m using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨M,avoid,rfl⟩ := h
    have sub : M.val ⊆ allowed H e := fun a h => (allowed_iff H).mpr ⟨M,avoid,h⟩
    obtain ⟨N,eq⟩ := matching_restrict H sub
    exact ⟨fun d hd => if_neg (fun h => hd (sub h)),
      Submodule.subset_span ⟨N,by funext a; simp only [indicator,eq]⟩⟩
  | zero => exact ⟨fun _ _ => rfl,W.zero_mem⟩
  | add _ _ _ _ a b =>
    exact ⟨fun d hd => by rw [Pi.add_apply,a.1 d hd,b.1 d hd,zero_add],W.add_mem a.2 b.2⟩
  | smul c _ _ a =>
    exact ⟨fun d hd => by rw [Pi.smul_apply,a.1 d hd,smul_zero],W.smul_mem c a.2⟩

theorem deletion_directions {e} (coord : Coordinate H e) (full : FullDirections H) :
    FullDirections (deletion H e) := by
  intro x deg
  let A := allowed H e
  have mem := full (zeroExtend A x) (fun v => (zeroExtend_degree H _ _ _).trans (deg v))
  have t := (projection_of_face H coord mem (by simp [A,zeroExtend])).2
  simpa only [A,zeroExtend_mem] using t

theorem extend_integral {A : Finset E} {z} (hz : z ∈ integralSpace (restrictEdges H A)) :
    zeroExtend A z ∈ integralSpace H := by
  change z ∈ Submodule.span ℤ (Set.range (imatch (restrictEdges H A))) at hz
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨M,rfl⟩ := h
    obtain ⟨N,eq⟩ := matching_extend H M
    exact Submodule.subset_span ⟨N,eq⟩
  | zero =>
    convert (integralSpace H).zero_mem using 1
    funext e; simp [zeroExtend]
  | add _ _ _ _ i j =>
    convert (integralSpace H).add_mem i j using 1
    funext e; by_cases h : e ∈ A <;> simp [zeroExtend,h]
  | smul c _ _ i =>
    convert (integralSpace H).smul_mem c i using 1
    funext e; by_cases h : e ∈ A <;> simp [zeroExtend,h]

theorem saturate_coordinate {e} (hit : ∃ M : H.Matching, e ∈ M.val) (coord : Coordinate H e)
    (sat : Saturated (deletion H e)) : Saturated H := by
  obtain ⟨M,mem⟩ := hit
  intro z real
  let y := z - z e • imatch H M
  have eq : castZ (imatch H M) = H.indicator M := by funext d; simp [castZ,imatch,indicator]
  have ry : castZ y ∈ realSpace H := by
    unfold y
    rw [castZ_sub,castZ_smul,eq]
    exact (realSpace H).sub_mem real ((realSpace H).smul_mem _ (Submodule.subset_span ⟨M,rfl⟩))
  have zero : castZ y e = 0 := by simp [castZ,y,imatch,mem]
  obtain ⟨off,proj⟩ := projection_of_face H coord ry zero
  have sub := extend_integral H (A:=allowed H e)
    (sat (fun d => y d.val) proj)
  have lift : zeroExtend (allowed H e) (fun d => y d.val) = y := by
    funext d
    by_cases h : d ∈ allowed H e
    · simp [zeroExtend,h]
    · have a : (y d : ℝ) = 0 := off d h
      simp [zeroExtend,h,show y d = 0 by exact_mod_cast a]
  rw [lift] at sub
  have t : imatch H M ∈ integralSpace H := Submodule.subset_span ⟨M,rfl⟩
  simpa only [y,sub_add_cancel] using (integralSpace H).add_mem sub ((integralSpace H).smul_mem (z e) t)

theorem coordinate_descent {e} (fail : Failure H) (coord : Coordinate H e) :
    Fintype.card ↥(allowed H e) < Fintype.card E ∧ Failure (deletion H e) := by
  have small : Fintype.card ↥(allowed H e) < Fintype.card E := by
    rw [Fintype.card_coe]
    exact Finset.card_lt_univ_of_notMem (dropped H e)
  have bad : ¬ Saturated (deletion H e) :=
    fun sat => fail.fails (saturate_coordinate H (fail.covered e) coord sat)
  have edge : Nonempty ↥(allowed H e) := by
    by_contra none
    apply bad
    intro z _
    have zero : z = 0 := funext fun d => False.elim (none ⟨d⟩)
    rw [zero]
    exact Submodule.zero_mem _
  exact ⟨small,edge,fail.even,deletion_covered H _,bad⟩

end HomologicalSnark.ActiveEdmonds
end
