/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Stars
import JFlat.PointLaw

/-! Identify the one possible direction at the unit specialization.
This calculation uses the full disk Gram determinant before reduction. -/
namespace JFlat.Disk.W4Index.Stars
noncomputable section
open Spherical.Fixed Matrix Scalar64
variable {t : Frame} {z : WResult}

def rows (t : Frame) : Points.M 180 180 :=
  Matrix.of fun i j => roots.entries (t.v 0 i.val) j.val

theorem dot {K : Type} [Field K] (n : ℕ) (x y : ℕ → K) :
    Roots.scalar n x y = dotProduct (fun i : Fin n => x i.val) (fun i => y i.val) := by
  rw [Roots.scalar,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range]
  rfl

theorem pair (R : Rows t 0 180) (card : t.input.colors[0]!.size = 180)
    (i j : Fin 180) :
    dotProduct (rows t i) (rows t j) = roots.val (pairing (t.v 0 i.val) (t.v 0 j.val)) := by
  have clean (k : Fin 180) : Roots.clean 180 (t.v 0 k.val) := by
    rw [R.observe]
    have h := (roots.observe t 0 (t.original 0 k.val)).1
    rw [card] at h
    exact h
  rw [(roots.dot _ _ (Roots.compatible (clean i) (clean j))).2,
    roots.full_eq (clean i).1,dot]
  rfl

theorem invertible (R : Rows t 0 180) (card : t.input.colors[0]!.size = 180)
    (d : Data t z) (cert : W4Certificate z) :
    Function.Injective (rows t).mulVec := by
  have prod : rows t * (rows t)ᵀ = (decode 180 180 z.unit.g[0]!).map Points.bits := by
    ext i j
    change dotProduct (rows t i) (rows t j) = Points.bits (digit (bitsAt z.unit.g[0]! j.val) i.val)
    rw [dotProduct_comm,pair R card,(entry d.a i j).2.1,digit]
    split <;> simp [Roots.val]
  have u : (rows t * (rows t)ᵀ).det = 1 := by
    rw [prod,← (block d.a).2.2]
    refine (Points.bits.map_det _).symm.trans ?_
    have eq : ((rawGram t z).map (Polynomial.evalRingHom (1 : F))).det =
        Polynomial.evalRingHom (1 : F) (rawGram t z).det :=
      ((Polynomial.evalRingHom (1 : F)).map_det _).symm
    rw [eq,(determinants d cert).1]
    simp
  rw [det_mul] at u
  apply mulVec_injective_of_det_mem_nonZeroDivisors
  have z : IsUnit ((rows t).det * (rows t)ᵀ.det) := by rw [u]; exact isUnit_one
  exact (isUnit_of_mul_isUnit_left z).mem_nonZeroDivisors

theorem line (R : Rows t 0 180) (card : t.input.colors[0]!.size = 180)
    (d : Data t z) (cert : W4Certificate z) (h : Facts t) (v : Points.V)
    (off : ∀ i : Fin 180, i ≠ last → dotProduct v (rows t i) = 0) :
    v = dotProduct v (rows t last) • rows t first := by
  apply invertible R card d cert
  funext i
  rw [mulVec_smul,Pi.smul_apply,mulVec,mulVec,smul_eq_mul,dotProduct_comm (rows t i),
    dotProduct_comm (rows t i),pair R card,h.dual]
  by_cases eq : i = last
  · subst i
    simp [Roots.val]
  · simp [eq,off i eq,Roots.val]

theorem nz (j : ℕ) (h : j ≠ 0) : roots.val j ≠ 0 := by
  match j with
  | 0 => contradiction
  | 1 => exact one_ne_zero
  | 2 => exact roots.nonzero
  | _ + 3 =>
    change roots.w + 1 ≠ 0
    rw [← roots.square]
    exact mul_ne_zero roots.nonzero roots.nonzero

theorem forced (R : Rows t 0 180) (card : t.input.colors[0]!.size = 180)
    (d : Data t z) (cert : W4Certificate z) (h : Facts t) (v : Points.V) (ne : v ≠ 0)
    (off : ∀ i : Fin 180, i ≠ last → dotProduct v (rows t i) = 0) :
    v a ≠ 0 ∧ v b ≠ 0 ∧ v c ≠ 0 := by
  have u := line R card d cert h v off
  have p : dotProduct v (rows t last) ≠ 0 := fun z => ne (by rw [u,z,zero_smul])
  have q (i : Fin 180) (k : (t.v 0 first.val).entries[i.val]! ≠ 0) : v i ≠ 0 := by
    rw [u,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero p (nz _ k)
  exact ⟨q a h.support.1,q b h.support.2.1,q c h.support.2.2⟩

end
end JFlat.Disk.W4Index.Stars
