/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PointCheck
import JFlat.OrdinaryStack
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Interpret the witness products in the ordinary vector space. The
restriction to even columns is nondegenerate in characteristic two.
The rank at y needs both its left inverse and its factorization. -/
namespace JFlat.Disk.Points
noncomputable section
open Matrix Submodule Module Spherical.Fixed

variable {m n : ℕ} {A : M m n} {L : M n m}

theorem rank_of_left (h : L * A = 1) : A.rank = n := by
  have k := rank_mul_le_right L A
  rw [h,rank_one,Fintype.card_fin] at k
  exact Nat.le_antisymm A.rank_le_width k

theorem col_rank (h : full A = true) : A.rank = n := by
  simp only [full,equal_iff,times_eq,tabulate_eq] at h
  exact rank_of_left h

abbrev space (A : M 180 n) := span K (Set.range A.col)

theorem gram (A : M 180 n) (h : full (times Aᵀ A) = true) :
    finrank K (space A) = n ∧
      ∀ v ∈ space A, (∀ w ∈ space A, dotProduct v w = 0) → v = 0 := by
  simp only [times_eq,full,equal_iff,tabulate_eq] at h
  constructor
  · rw [space,← rank_eq_finrank_span_cols]
    exact rank_of_left (L:=matrix (proposal (Aᵀ * A)) * Aᵀ) (by rw [Matrix.mul_assoc,h])
  · intro v hv test
    have z : Aᵀ.mulVec v = 0 := by
      funext i
      change dotProduct (A.col i) v = 0
      rw [dotProduct_comm]
      exact test _ (subset_span ⟨i,rfl⟩)
    rw [space,← range_mulVecLin] at hv
    obtain ⟨u,rfl⟩ := hv
    change Aᵀ.mulVec (A.mulVec u) = 0 at z
    have eq := congrArg (matrix (proposal (Aᵀ * A))).mulVec z
    rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,h,one_mulVec,mulVec_zero] at eq
    rw [eq,map_zero]

theorem compressed {Y : M 180 30} {p : Fin 29 → Fin 30} {L : M 29 180}
    (inv : L * Y.submatrix id p = 1)
    (fac : Y.submatrix id p * (L * Y) = Y) : Y.rank = 29 := by
  have a := rank_mul_le_left (Y.submatrix id p) (L * Y)
  have b := Y.rank_submatrix_le id p
  rw [fac,rank_of_left inv] at a
  rw [rank_of_left inv] at b
  exact Nat.le_antisymm a b

structure Ranks (E : M 180 120) (X Y : M 180 30) : Prop where
  even : finrank K (space E) = 120
  regular : ∀ v ∈ space E, (∀ w ∈ space E, dotProduct v w = 0) → v = 0
  nx : finrank K (space X) = 30
  ny : finrank K (space Y) = 29
  low : finrank K (space (Y.submatrix id firstTen)) = 10

theorem sound {E : M 180 120} {X Y : M 180 30} {p : Fin 29 → Fin 30}
    (h : evidence E X Y p = true) : Ranks E X Y := by
  simp only [evidence,Bool.and_eq_true,equal_iff,tabulate_eq] at h
  obtain ⟨⟨⟨⟨hE,hX⟩,inv⟩,fac⟩,low⟩ := h
  simp only [times_eq] at inv fac
  obtain ⟨a,b⟩ := gram E hE
  exact ⟨a,b,X.rank_eq_finrank_span_cols.symm.trans (col_rank hX),
    Y.rank_eq_finrank_span_cols.symm.trans (compressed inv fac),
    (Y.submatrix id firstTen).rank_eq_finrank_span_cols.symm.trans (col_rank low)⟩

def one (u : Word) : Expression := ⟨[u],false⟩
def token (u : Word) : Supported.Index (one u) := ⟨u,List.mem_singleton_self u⟩

theorem support {w : Web} {u : Word} (hw : (w,true) ∈ marked)
    (h : valid w (paths w true) u = true) : Supported w true (one u) := by
  obtain ⟨v,f⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨hw,?_,?_⟩
  · intro a ha
    have e : a = u := List.mem_singleton.mp ha
    rw [e]
    exact (appears_iff _ _).mp f
  · simp [Expression.valid,one,v]

structure Data (a : Input) (s : Sample) : Prop where
  size : a.colors[0]!.size = 180
  colors : a.colors[0]! = enumerate a.web[0]!
  even : ∀ i, Supported a.web[0]! true (one (s.even i))
  neg : ∀ i, Supported a.web[0]! true (one (s.neg i))
  parity : ∀ i, (s.even i).deg % 2 = 0
  negative : ∀ i, (s.neg i).deg < 0 ∧ (s.neg i).deg % 2 = 1
  low : ∀ i, (s.neg (firstTen i)).deg = -3
  ranks : Ranks (vectors a.colors[0]! x s.even) (vectors a.colors[0]! x s.neg)
    (vectors a.colors[0]! y s.neg)

theorem of_check {a : Input} {s : Sample} (h : check a s = true) : Data a s := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,List.all_eq_true,
    List.mem_finRange,forall_const,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨sz,c⟩,m⟩,e⟩,n⟩,u⟩,r⟩ := h
  exact ⟨sz,c,fun i => support m (e i).1,fun i => support m (n i).1,
    fun i => (e i).2,fun i => (n i).2,u,sound r⟩

theorem actual {t b c : Frame} (trace : wFrames = some (t,b,c)) :
    Data t.input (sample t.input) := by
  have h := checked
  rw [trace] at h
  exact of_check h

end
end JFlat.Disk.Points
