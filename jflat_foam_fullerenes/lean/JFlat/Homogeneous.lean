/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Grading
import JFlat.Cycles

namespace JFlat.Disk
noncomputable section
open Module Submodule

variable {X Y Z : Boundary}
abbrev Homology (f : X.State →ₗ[F] Y.State) (g : Y.State →ₗ[F] Z.State) :=
  LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype

/-- A basis in the actual quotient of cycles by boundaries, with a
homogeneous cycle for each basis vector in the specified order. -/
def DegreesAt (χ : Character Y) (f : X.State →ₗ[F] Y.State)
    (g : Y.State →ₗ[F] Z.State) (ds : Array ℤ) : Prop :=
  ∃ e : Vec ds.size ≃ₗ[F] Homology f g, ∀ j : Fin ds.size,
    ∃ z : LinearMap.ker g, z.val ∈ piece χ ds[j.val]! ∧
      ((LinearMap.range f).comap (LinearMap.ker g).subtype).mkQ z =
        e ((Pi.basisFun F (Fin ds.size)) j)

theorem quotient_basis {χ : Character Y} {f : X.State →ₗ[F] Y.State}
    {g : Y.State →ₗ[F] Z.State} {ds : Array ℤ}
    [FiniteDimensional F Y.State]
    (C : Vec ds.size →ₗ[F] Y.State) (L : Y.State →ₗ[F] Vec ds.size)
    (cycles : ∀ v, g (C v) = 0) (kill : ∀ x, L (f x) = 0)
    (pair : ∀ v, L (C v) = v)
    (tag : ∀ j : Fin ds.size, C ((Pi.basisFun F (Fin ds.size)) j) ∈ piece χ ds[j.val]!)
    (dim : quotientDim f g = ds.size) : DegreesAt χ f g ds := by
  let B := (LinearMap.range f).comap (LinearMap.ker g).subtype
  let into := C.codRestrict (LinearMap.ker g) (fun v => LinearMap.mem_ker.mpr (cycles v))
  let Q := B.mkQ.comp into
  have inj : Function.Injective Q := by
    apply (injective_iff_map_eq_zero Q).mpr
    intro u hu
    have mem : into u ∈ B := (Submodule.Quotient.mk_eq_zero B).mp hu
    change C u ∈ LinearMap.range f at mem
    obtain ⟨x,hx⟩ := mem
    rw [← pair u,← hx,kill]
  have dims : finrank F (Vec ds.size) = finrank F (Homology f g) := by
    rw [finrank_pi,Fintype.card_fin]
    exact dim.symm
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj
  exact ⟨LinearEquiv.ofBijective Q ⟨inj,surj⟩,fun j =>
    ⟨into ((Pi.basisFun F (Fin ds.size)) j),tag j,rfl⟩⟩

variable {a b c : ℕ} {ds : Array ℤ} {cs : Array Column} {m n : Bits}

theorem homogeneous_cycle {χ : Character Y} {s : Fin b → Y.Free}
    (repr : ∀ i, χ.represents (s i) cs[i.val]!) {r : Representatives}
    (check : r.check a b m n cs ds = true) (j : Fin ds.size) :
    Y.sample s ((decode b ds.size r.cycles).mulVecLin ((Pi.basisFun F (Fin ds.size)) j)) ∈
      piece χ ds[j.val]! := by
  let z := (decode b ds.size r.cycles).mulVecLin ((Pi.basisFun F (Fin ds.size)) j)
  change Y.sample s z ∈ _
  rw [← (Pi.basisFun F (Fin b)).sum_repr z,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [Pi.basisFun_repr,map_smul,Y.sample_apply]
  by_cases h : cs[i.val]!.degree = ds[j.val]!
  · exact Submodule.smul_mem _ _ (subset_span ⟨_,_,repr i,h,rfl⟩)
  have q := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 j (List.mem_finRange j)
  have p := List.all_eq_true.mp q i (List.mem_finRange i)
  simp only [Bool.or_eq_true,beq_iff_eq,h,or_false] at p
  have bit : (bitsAt r.cycles j.val).testBit i.val = false := by simpa using p
  have zero : z i = 0 := by
    unfold z
    rw [Pi.basisFun_apply]
    change ((decode b ds.size r.cycles).mulVec (Pi.single j 1)) i = 0
    rw [Matrix.mulVec_single_one]
    simp [decode,digit,bit]
  rw [zero,zero_smul]
  exact Submodule.zero_mem _

theorem graded_corner {f : X.State →ₗ[F] Y.State} {g : Y.State →ₗ[F] Z.State}
    {χ : Character Y} {s : Fin b → Y.Free} {u : Vec a →ₗ[F] X.State} {w : Vec c →ₗ[F] Z.State}
    {i k h : ℕ}
    (hu : Function.Bijective u) (hv : Function.Bijective (Y.sample s)) (hw : Function.Bijective w)
    (repr : ∀ j, χ.represents (s j) cs[j.val]!)
    (l : f.comp u = (Y.sample s).comp (decode b a m).mulVecLin)
    (r : g.comp (Y.sample s) = w.comp (decode c b n).mulVecLin)
    (corner : Corner a b c i k h m n) (len : ds.size = h)
    (witness : cornerWitness a b c m n cs ds = true) : DegreesAt χ f g ds := by
  let rep := propose b c m n cs ds
  have check : rep.check a b m n cs ds = true := witness
  have dim := (transport_corner hu hv hw l r corner).2.2.2.2
  have parts := check
  simp only [Representatives.check,Bool.and_eq_true] at parts
  obtain ⟨⟨⟨cy,kill⟩,pair⟩,_⟩ := parts
  have iden : decode ds.size b rep.tests * decode b ds.size rep.cycles = 1 := by
    refine (product_sound pair ds.size).trans ?_
    ext p q
    simp [digit,unitBit,Nat.testBit_two_pow,Matrix.one_apply,Fin.ext_iff,eq_comm]
  let e := LinearEquiv.ofBijective (Y.sample s) hv
  let _ : FiniteDimensional F Y.State := Module.Finite.equiv e
  apply quotient_basis ((Y.sample s).comp (decode b ds.size rep.cycles).mulVecLin)
    ((decode ds.size b rep.tests).mulVecLin.comp e.symm.toLinearMap)
    _ _ _ (homogeneous_cycle repr check) (dim.trans len.symm)
  · intro v
    change (g.comp (Y.sample s)) ((decode b ds.size rep.cycles).mulVecLin v) = 0
    rw [r,LinearMap.comp_apply]
    change w (((decode c b n).mulVecLin.comp (decode b ds.size rep.cycles).mulVecLin) v) = 0
    rw [← Matrix.mulVecLin_mul,zero_sound cy,Matrix.mulVecLin_zero,LinearMap.zero_apply,map_zero]
  · intro x
    obtain ⟨v,rfl⟩ := hu.2 x
    change (decode ds.size b rep.tests).mulVecLin (e.symm ((f.comp u) v)) = 0
    rw [l,LinearMap.comp_apply]
    change (decode ds.size b rep.tests).mulVecLin (e.symm (e ((decode b a m).mulVecLin v))) = 0
    rw [e.symm_apply_apply,← LinearMap.comp_apply,← Matrix.mulVecLin_mul,
      zero_sound kill,Matrix.mulVecLin_zero,LinearMap.zero_apply]
  · intro v
    change (decode ds.size b rep.tests).mulVecLin
      (e.symm (e ((decode b ds.size rep.cycles).mulVecLin v))) = v
    rw [e.symm_apply_apply,← LinearMap.comp_apply,← Matrix.mulVecLin_mul,iden]
    simp

end
end JFlat.Disk
