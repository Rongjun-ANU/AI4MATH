import HomologicalSnark.BrickSpan

/-! A local incidence argument for two separating cuts. A signed sum of
edges internal to a region can cancel two boundary endpoints. If no
such pair exists, a potential on the region counts the ports used by
every matching with a prescribed exit.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

namespace PortPairs

def point (v : V) : V → ℝ := Pi.single v 1
def column (e : E) := point (H.left e) + point (H.right e)

def internal (X : Finset V) : Submodule ℤ (V → ℝ) :=
  Submodule.span ℤ {u | ∃ e, H.left e ∈ X ∧ H.right e ∈ X ∧ column H e = u}

theorem col_in {X : Finset V} {e : E} (l : H.left e ∈ X) (r : H.right e ∈ X) :
    column H e ∈ internal H X := Submodule.subset_span ⟨e,l,r,rfl⟩

theorem col_val (e : E) (v : V) :
    column H e v = if H.Incident v e then 1 else 0 := by
  have h := H.loopless e
  simp only [column,point,Pi.add_apply,Pi.single_apply,Incident]
  split_ifs <;> first | norm_num; done | grind

def band (A B : Finset V) :=
  Finset.univ.filter fun e => H.left e ∈ A ∧ H.right e ∈ A ∧ H.Crosses B e

@[simp] theorem band_mem {A B : Finset V} {e} : e ∈ band H A B ↔
    H.left e ∈ A ∧ H.right e ∈ A ∧ H.Crosses B e := by simp [band]

@[simp] theorem band_compl (A B) : band H A Bᶜ = band H A B := by
  ext e
  simp [crosses_compl]

def endpoint (B : Finset V) (e : E) := if H.left e ∈ B then H.left e else H.right e

theorem endpoint_mem {A B : Finset V} {e} (h : e ∈ band H A B) :
    endpoint H B e ∈ A ∩ B := by
  obtain ⟨l,r,c⟩ := (band_mem H).mp h
  simp only [endpoint,Finset.mem_inter]
  unfold Crosses at c
  split <;> grind

theorem endpoint_split (B : Finset V) (e) :
    column H e = point (endpoint H B e) + point (endpoint H Bᶜ e) := by
  by_cases h : H.left e ∈ B <;> simp [column,endpoint,h,add_comm]

/-- In the absence of a pair, the classes of all the specified endpoints
modulo the integer incidence columns can be consistently given sign +1. -/
theorem potential (X : Finset V) (P : V → Prop) (sub : ∀ u, P u → u ∈ X)
    (none : ∀ u, P u → ∀ v, P v → point u + point v ∉ internal H X) :
    ∃ f : V → ℤ, (∀ v, v ∉ X → f v = 0) ∧ (∀ v, P v → f v = 1) ∧
      ∀ e, H.left e ∈ X → H.right e ∈ X → f (H.left e) + f (H.right e) = 0 := by
  let W := internal H X
  let pos (v : V) := ∃ u, P u ∧ point u - point v ∈ W
  let neg (v : V) := ∃ u, P u ∧ point u + point v ∈ W
  have sep (v) (p : pos v) (n : neg v) : False := by
    obtain ⟨a,ha,h⟩ := p
    obtain ⟨b,hb,k⟩ := n
    apply none a ha b hb
    convert W.add_mem h k using 1
    abel
  let f (v) : ℤ := if v ∈ X then (if pos v then 1 else if neg v then -1 else 0) else 0
  refine ⟨f,fun v hv => by simp [f,hv],fun v hv => ?_,fun e l r => ?_⟩
  · have p : pos v := ⟨v,hv,by simp⟩
    simp [f,sub v hv,p]
  have change (a b : V) (eq : point a + point b ∈ W) : pos a ↔ neg b := by
    constructor
    · rintro ⟨c,hc,k⟩
      exact ⟨c,hc,by convert W.add_mem k eq using 1; abel⟩
    · rintro ⟨c,hc,k⟩
      exact ⟨c,hc,by convert W.sub_mem k eq using 1; abel⟩
  have h : point (H.left e) + point (H.right e) ∈ W := col_in H l r
  have x := change _ _ h
  have y := change (H.right e) (H.left e) (by rwa [add_comm])
  by_cases p : pos (H.left e)
  · have n := x.mp p
    have q : ¬pos (H.right e) := fun h => sep _ h n
    simp [f,l,r,p,q,n]
  · by_cases q : pos (H.right e)
    · simp [f,l,r,p,q,y.mp q]
    · simp [f,l,r,p,q,← x,← y]

theorem sum_potential (M : H.Matching) (f : V → ℤ) :
    ∑ e ∈ M.val, (f (H.left e) + f (H.right e)) = ∑ v, f v := by
  let z (e : E) (v : V) := if H.Incident v e then f v else 0
  have doubleCount (e) : f (H.left e) + f (H.right e) = ∑ v, z e v := by
    have eq (v) : z e v = (if v = H.left e then f v else 0) +
        (if v = H.right e then f v else 0) := by
      have loop := H.loopless e
      simp only [z,Incident]
      split_ifs <;> first | simp; done | grind
    simp [eq,Finset.sum_add_distrib]
  simp_rw [doubleCount]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  obtain ⟨e,⟨mem,hit⟩,uniq⟩ := M.property v
  rw [Finset.sum_eq_single_of_mem e mem]
  · simp [z,hit]
  · exact fun d hd h => if_neg (fun he => h (uniq _ ⟨hd,he⟩))

/-- Under a fixed exit through A the potential counts just the edges
from A ∩ B to A ∖ B, up to the constant contribution of the exit. -/
theorem count_potential {A B : Finset V} (M : H.Matching) {p : E} (pm : p ∈ M.val)
    (pc : H.Crosses A p) (unique : ∀ e, e ∈ M.val → H.Crosses A e → e = p)
    (f : V → ℤ) (off : ∀ v, v ∉ A ∩ B → f v = 0)
    (one : ∀ e ∈ band H A B, f (endpoint H B e) = 1)
    (inside : ∀ e, H.left e ∈ A ∩ B → H.right e ∈ A ∩ B → f (H.left e) + f (H.right e) = 0) :
    ∑ v, f v = ((M.val ∩ band H A B).card : ℤ) + (f (H.left p) + f (H.right p)) := by
  have eq (e) (mem : e ∈ M.val) :
      f (H.left e) + f (H.right e) = (if e ∈ band H A B then (1:ℤ) else 0) +
        (if e = p then f (H.left p) + f (H.right p) else 0) := by
    by_cases ep : e = p
    · subst e
      have out : p ∉ band H A B := by rw [band_mem]; unfold Crosses at pc; grind
      rw [if_neg out, if_pos rfl,zero_add]
    rw [if_neg ep,add_zero]
    have same : H.left e ∈ A ↔ H.right e ∈ A := by
      have no : ¬ H.Crosses A e := fun h => ep (unique e mem h)
      unfold Crosses at no
      tauto
    by_cases l : H.left e ∈ A
    · have r := same.mp l
      by_cases c : H.Crosses B e
      · have he := (band_mem H).mpr ⟨l,r,c⟩
        rw [if_pos he]
        have k := one e he
        rcases c with ⟨a,b⟩|⟨a,b⟩
        · rw [off (H.right e) (by simp [b]),add_zero]; simpa [endpoint,a] using k
        · rw [off (H.left e) (by simp [a]),zero_add]; simpa [endpoint,a] using k
      · have both : H.left e ∈ B ↔ H.right e ∈ B := by unfold Crosses at c; tauto
        rw [if_neg (fun h => c ((band_mem H).mp h).2.2)]
        by_cases a : H.left e ∈ B
        · exact inside e (Finset.mem_inter.mpr ⟨l,a⟩) (Finset.mem_inter.mpr ⟨r,both.mp a⟩)
        · rw [off (H.left e) (by simp [a]),off (H.right e) (by simp [mt both.mpr a]),add_zero]
    · rw [off (H.left e) (by simp [l]),off (H.right e) (by simp [mt same.mpr l])]
      simp [l]
  rw [← sum_potential H M f,Finset.sum_congr rfl eq,Finset.sum_add_distrib,Finset.sum_boole,
    Finset.sum_ite_eq',if_pos pm]
  rw [show M.val.filter (· ∈ band H A B) = M.val ∩ band H A B by ext; simp]

theorem some_pair {A B : Finset V} {M N : H.Matching} {p : E}
    (mem : M ∈ onCut H A) (other : N ∈ onCut H A)
    (pm : p ∈ M.val) (pn : p ∈ N.val) (pc : H.Crosses A p)
    (diff : (M.val ∩ band H A B).card ≠ (N.val ∩ band H A B).card) :
    ∃ e ∈ band H A B, ∃ d ∈ band H A B,
      point (endpoint H B e) + point (endpoint H B d) ∈ internal H (A ∩ B) := by
  let P (v) := ∃ e ∈ band H A B, endpoint H B e = v
  by_contra! none
  obtain ⟨f,off,ones,inside⟩ := potential H (A ∩ B) P
    (by rintro _ ⟨e,h,rfl⟩; exact endpoint_mem H h)
    (by rintro _ ⟨e,h,rfl⟩ _ ⟨d,k,rfl⟩; exact none e h d k)
  have eq (L : H.Matching) (l : L ∈ onCut H A) (hl : p ∈ L.val) :=
    count_potential H L hl pc (fun e he cross =>
      ((one_port H A L).mp l).unique ⟨he,cross⟩ ⟨hl,pc⟩) f off
      (fun e he => ones _ ⟨e,he,rfl⟩) inside
  have c := add_right_cancel ((eq M mem pm).symm.trans (eq N other pn))
  exact diff (by exact_mod_cast c)

end PortPairs

end HomologicalSnark.ActiveEdmonds
end
