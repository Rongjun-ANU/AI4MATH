/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PathPoly
import JFlat.PathSquare

/-! Closed embeddings for all the bicolored sections. Each map has the
induced topology on exactly the union of retained closed pages. -/
namespace JFlat.PL
noncomputable section
open Set Topology

namespace Triod
theorem fold_embedded (i j : Arm) (ne : i ≠ j) : IsClosedEmbedding (fold (K:=ℝ) i j) := by
  let _ : CompactSpace {x : ℝ // -1 ≤ x ∧ x ≤ 1} :=
    inferInstanceAs (CompactSpace (Icc (-1:ℝ) 1))
  apply Continuous.isClosedEmbedding _ (injective ne)
  unfold fold
  apply Continuous.if_le
  · cases i <;> simp only [theta] <;> fun_prop
  · cases j <;> simp only [theta] <;> fun_prop
  · fun_prop
  · fun_prop
  · intro x e
    rw [theta_contact]
    exact ⟨rfl,.inr ⟨e.symm,by simp [← e]⟩⟩
end Triod

namespace Tetra
theorem diamond_embedded (σ : Equiv.Perm Corner) :
    IsClosedEmbedding (diamondMap (K:=ℝ) σ) := by
  have h : IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have compact : IsCompact {p : Plane | |p.1| + |p.2| ≤ 1} := by
    apply h.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const)
    intro p e
    change |p.1| + |p.2| ≤ 1 at e
    exact ⟨abs_le.mp (by linarith [abs_nonneg p.2]),abs_le.mp (by linarith [abs_nonneg p.1])⟩
  let _ : CompactSpace (Diamond ℝ) := isCompact_iff_compactSpace.mp compact
  apply Continuous.isClosedEmbedding _ (diamond_injective σ)
  have wt : Continuous (weights (K:=ℝ) σ) := by
    apply continuous_pi
    intro i
    unfold weights mass
    split_ifs <;> fun_prop
  have hc : Continuous (cone (K:=ℝ)) := by
    apply continuous_pi
    intro i
    unfold cone depth
    fun_prop
  have hq : Continuous (xyz (K:=ℝ)) := by unfold xyz; fun_prop
  exact hq.comp (hc.comp (wt.comp
      (show Continuous (fun p : Diamond ℝ => p.val) from continuous_subtype_val)))
end Tetra

namespace Forks
theorem pair_embedded : IsClosedEmbedding (pair (K:=ℝ)) := by
  let _ : CompactSpace {x : ℝ // -1 ≤ x ∧ x ≤ 1} :=
    inferInstanceAs (CompactSpace (Icc (-1:ℝ) 1))
  apply Continuous.isClosedEmbedding _ pair_injective
  rw [continuous_prod_of_discrete_left]
  intro b
  have eq (x : Triod.Strip ℝ) : pair (b,x) =
      (if b then 1 + |x.1.val| else -1 - |x.1.val|,x.1.val,x.2.val) := by
    refine Prod.ext ?_ (Prod.mk.inj (pair_axes (b,x))).2
    cases b <;> by_cases h : 0 ≤ x.1.val <;> simp [pair,arm,h,square]
  simp only [eq]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem chain_embedded (l r : Bool) : IsClosedEmbedding (chain (K:=ℝ) l r) := by
  let _ : CompactSpace {x : ℝ // -2 ≤ x ∧ x ≤ 2} :=
    inferInstanceAs (CompactSpace (Icc (-2:ℝ) 2))
  apply Continuous.isClosedEmbedding _ (chain_injective l r)
  let adjust (b : Bool) (s : ℝ) := if b then max s 0 else -max s 0
  have eq (x : Wide ℝ) : chain l r x =
      (x.1.val,adjust l (-1-x.1.val) + adjust r (x.1.val-1),x.2.val) := by
    simp only [chain]
    split
    next h =>
      have u : 0 ≤ -1-x.1.val := by linarith
      have v : x.1.val-1 ≤ 0 := by linarith
      cases l <;> cases r <;> simp [arm,square,adjust,max_eq_left u,max_eq_right v]
    next h =>
      split
      next k =>
        have u : -1-x.1.val ≤ 0 := by linarith
        have v : 0 ≤ x.1.val-1 := by linarith
        cases l <;> cases r <;> simp [arm,square,adjust,max_eq_right u,max_eq_left v]
      next k =>
        have u : -1-x.1.val ≤ 0 := by linarith
        have v : x.1.val-1 ≤ 0 := by linarith
        cases l <;> cases r <;> simp [adjust,max_eq_right u,max_eq_right v]
  rw [show chain (K:=ℝ) l r = _ from funext eq]
  cases l <;> cases r <;> simp only [adjust,Bool.false_eq_true,↓reduceIte] <;> fun_prop
end Forks
end
end JFlat.PL

namespace JFlat.Disk.Unbounded
noncomputable section
open PL Topology Cells Exhaust

def ChartOf (D : Type) [TopologicalSpace D] (U : Space → Prop) :=
  ∃ F : D → Space, IsClosedEmbedding F ∧ ∀ p, (∃ x, F x = p) ↔ U p

def pigment (c : Paint) (e : ℕ) : Fin 3 := ⟨hue c e % 3,Nat.mod_lt _ (by decide)⟩

/-- A triod, a bicolored square, or a tetrahedral cone. The six tetrahedral
pages in edge order 01,02,03,12,13,23 carry labels e,g,a,f,b,d. -/
def Section (c : Paint) (k : Fin 3) : Tile → Prop
  | .triod a b d =>
    (Tile.triod a b d).chi c k.val = 1 ∧
    ChartOf (Triod.Strip ℝ) (fun p =>
      (hue c a ≠ k.val ∧ Triod.page .east p) ∨ (hue c b ≠ k.val ∧ Triod.page .north p) ∨
        (hue c d ≠ k.val ∧ Triod.page .south p))
  | .double a e f g d =>
    if hue c f = k.val then
      (Tile.double a e f g d).chi c k.val = 2 ∧
      ChartOf (Bool × Triod.Strip ℝ) (retainedSquare c k.val a e f g d)
    else
      (Tile.double a e f g d).chi c k.val = 1 ∧
      ChartOf (Forks.Wide ℝ) (retainedSquare c k.val a e f g d)
  | .tetra a b d e f g =>
    (Tile.tetra a b d e f g).chi c k.val = 1 ∧
    ChartOf (Tetra.Diamond ℝ) (fun y => ∃ p, Tetra.valid p ∧
      Tetra.retain (pigment c e) (pigment c g) (pigment c a) (pigment c f) (pigment c b)
        (pigment c d) k p ∧ Tetra.xyz (Tetra.cone p) = y)
  | .disk _ => False

variable {a b d e f g : ℕ} {c : Paint} (k : Fin 3)

theorem triod_section (t : Tait [(a,b,d)] (hue c)) : Section c k (.triod a b d) := by
  have h := two_kept k.isLt t (a:=a) (b:=b) (d:=d) (by simp)
  constructor
  · change kept c k.val [a,b,d] - 1 + 0 = 1
    simp only [kept_cons,kept_nil]
    omega
  simp [Tait] at t
  rcases (show hue c a = k.val ∨ hue c b = k.val ∨ hue c d = k.val by omega) with u|u|u
  · refine ⟨_,Triod.fold_embedded .north .south (by decide),fun p => ?_⟩
    simpa [u,show hue c b ≠ k.val by omega,show hue c d ≠ k.val by omega]
      using Triod.image .north .south p
  · refine ⟨_,Triod.fold_embedded .east .south (by decide),fun p => ?_⟩
    simpa [u,show hue c a ≠ k.val by omega,show hue c d ≠ k.val by omega]
      using Triod.image .east .south p
  · refine ⟨_,Triod.fold_embedded .east .north (by decide),fun p => ?_⟩
    simpa [u,show hue c a ≠ k.val by omega,show hue c b ≠ k.val by omega]
      using Triod.image .east .north p

theorem double_section (t : Tait [(a,e,f),(d,g,f)] (hue c)) :
    Section c k (.double a e f g d) := by
  have m := square_section ℝ k.isLt t
  simp [Tait] at t
  rw [Section]
  by_cases j : hue c f = k.val
  · rw [ite_eq_left j] at m ⊢
    refine ⟨m.1,_,Forks.pair_embedded,fun p => ?_⟩
    simpa [retainedSquare,j,show hue c a ≠ k.val by omega,show hue c e ≠ k.val by omega,
      show hue c d ≠ k.val by omega,show hue c g ≠ k.val by omega] using Forks.pair_image p
  · rw [ite_eq_right j] at m ⊢
    let l := decide (hue c a ≠ k.val)
    let r := decide (hue c d ≠ k.val)
    refine ⟨m.1,_,Forks.chain_embedded l r,fun p => ?_⟩
    have left : hue c e = k.val ↔ hue c a ≠ k.val := by omega
    have right : hue c g = k.val ↔ hue c d ≠ k.val := by omega
    rw [Forks.chain_image]
    by_cases x : hue c a = k.val <;> by_cases y : hue c d = k.val <;>
      simp [l,r,Forks.arm,retainedSquare,j,left,right,x,y]

theorem tetra_section (t : Tait [(g,a,e),(e,b,f),(f,d,g),(a,b,d)] (hue c)) :
    Section c k (.tetra a b d e f g) := by
  constructor
  · have t₀ := two_kept k.isLt t (a:=g) (b:=a) (d:=e) (by simp)
    have t₁ := two_kept k.isLt t (a:=e) (b:=b) (d:=f) (by simp)
    have t₂ := two_kept k.isLt t (a:=f) (b:=d) (d:=g) (by simp)
    have t₃ := two_kept k.isLt t (a:=a) (b:=b) (d:=d) (by simp)
    change kept c k.val [a,b,d,e,f,g] - 4 + 1 = 1
    simp only [kept_cons,kept_nil]
    omega
  let C := pigment c
  have ok : Tetra.tri (C e) (C g) (C a) ∧ Tetra.tri (C e) (C f) (C b) ∧
      Tetra.tri (C g) (C f) (C d) ∧ Tetra.tri (C a) (C b) (C d) := by
    simp [Tait] at t
    simp only [C,pigment,Tetra.tri,ne_eq,Fin.mk.injEq]
    omega
  obtain ⟨σ,u⟩ := Tetra.retained_pages ℝ (C e) (C g) (C a) (C f) (C b) (C d) k
    ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  refine ⟨_,Tetra.diamond_embedded σ,fun y => ?_⟩
  simp only [C] at u
  simp only [u]
  exact Tetra.diamond_range σ y

theorem Complete.sections {w : Web} {first : Bool} {p : Path}
    (m : Complete w first p) (t : Tait w (hue c)) (u : Passes p (hue c)) :
    ∀ z ∈ p, ∃ q, model z = some q ∧ ∀ k : Fin 3, Section c k q.tile := by
  intro z hz
  obtain ⟨q,h,r⟩ := (m.propagate t u z hz).2
  refine ⟨q,h,fun j => ?_⟩
  unfold model at h
  split at h
  · cases Option.some.inj h
    exact triod_section j r
  · cases Option.some.inj h
    exact triod_section j r
  · cases Option.some.inj h
    exact tetra_section j r
  · cases Option.some.inj h
    exact double_section j r
  · contradiction

end
end JFlat.Disk.Unbounded
