/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StateDegree

/-! A homogeneous basis of cycles modulo boundaries, with a completeness
statement for each degree. The degree of a representative is determined by
its pairings with all test foams. This works for a divided column too. -/
namespace JFlat.Disk.StateDegree
noncomputable section
open Submodule Module Spherical.Fixed Spherical.Fixed.Ordinary
variable {t : Frame} {j n : ℕ} {V : View t.input.web[j]!} {C : Ordinary.Family V}
  {K : Type} [Field K] {r : Roots K}

theorem placed (L : C.ClosedLaw r) (R : Rows t j n)
    (m : Family.ClosedLaw.Contains C R) (h : (L.place R m).Lifts) (i : Fin n) :
    L.boundary.classOf ((L.place R m).reps h i) ∈ (ofLaw L).piece (t.v j i.val).degree := by
  let P := L.place R m
  let q := Rows.delay i.val t j
  let d := (t.v j i.val).degree
  have all : ∀ a ∈ P.pieces i, (a : C.Generator).val.degree = d + 6 * (q : ℤ) := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    change ((R.supported i).exhibit V u).degree = (t.v j i.val).degree + _
    rw [Supported.exhibit_degree,R.observe,(valid_terms (R.supported i).valid u.property).2.2]
    change (t.original j i.val).terms.head!.deg = (t.original j i.val).deg + _
    simp only [q,Rows.delay,offset,Expression.deg]
    split <;> simp
  apply member
  intro y hy
  by_contra ne
  have vanish (l : List L.boundary.Foam)
      (hl : ∀ a ∈ l, (a : C.Generator).val.degree = d + 6 * (q : ℤ)) :
      (L.form (Family.ClosedLaw.size_eq R)).Q q (Form.sum L.boundary l) (L.boundary.gen y) = 0 := by
    induction l with
    | nil => simp [Form.sum]
    | cons a l ih =>
      have add : Form.sum L.boundary (a::l) = L.boundary.gen a + Form.sum L.boundary l := by
        simp [Form.sum]
      rw [add,map_add,LinearMap.add_apply,ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)),add_zero]
      change coeffForm (L.cuts _) _ _ _ = _
      rw [coeff_gen]
      by_contra bad
      have f := L.homogeneous a y q bad
      have e := hl a (List.mem_cons_self ..)
      change d + (y : C.Generator).val.degree ≠ 0 at ne
      omega
  have eq := (P.available h i).choose_spec (L.boundary.gen y) q
  rw [ite_eq_left (le_refl q),Nat.sub_self,(L.form _).zero,vanish _ all] at eq
  apply hy
  have ev (x : L.boundary.State) : L.boundary.testing (L.boundary.gen y) x =
      L.boundary.inspect x y := by
    simp [Boundary.testing,Boundary.gen,Finsupp.linearCombination_single]
  rw [ev] at eq
  exact eq.symm

variable {X Y Z : Boundary} (g : StateDegree Y) (D : Saddle X Y) (E : Saddle Y Z)

abbrev edges :=
  (LinearMap.range D.induced).comap (LinearMap.ker E.induced).subtype

def Cycles (ds : Array ℤ) : Prop :=
  ∃ l : Vec ds.size →ₗ[F] LinearMap.ker E.induced,
    Function.Bijective ((edges D E).mkQ.comp l) ∧
    ∀ j : Fin ds.size, (l ((Pi.basisFun F (Fin ds.size)) j)).val ∈ g.piece ds[j.val]!

variable {g D E} {ds : Array ℤ}

theorem Cycles.exact {u : StateDegree X} {s d : ℤ} (h : Cycles g D E ds)
    (move : u.Shifts g D s) (missing : ∀ j : Fin ds.size, ds[j.val]! ≠ d)
    {v : Y.State} (grade : v ∈ g.piece d) (cycle : E.induced v = 0) :
    v ∈ LinearMap.range D.induced := by
  obtain ⟨l,hq,tags⟩ := h
  let b := Pi.basisFun F (Fin ds.size)
  let z : LinearMap.ker E.induced := ⟨v,cycle⟩
  obtain ⟨x,hx⟩ := hq.2 ((edges D E).mkQ z)
  have mem : z - l x ∈ edges D E := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    exact (Submodule.Quotient.mk_sub _).trans (sub_eq_zero.mpr hx.symm)
  obtain ⟨y,hy⟩ := (show v - (l x).val ∈ LinearMap.range D.induced from mem)
  have vanish : g.project d (l x).val = 0 := by
    rw [← b.sum_repr x,map_sum]
    simp only [Submodule.coe_sum,map_smul,Submodule.coe_smul]
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_smul,g.projection d (tags j),ite_eq_right (missing j),smul_zero]
  refine ⟨u.project (d-s) y,?_⟩
  rw [← u.commute d g D s move,hy,map_sub,vanish,sub_zero,g.projection d grade,ite_eq_left rfl]

variable {a b c : ℕ} {cs : Array Column} {m n : Bits}

theorem represented {s : Fin b → Y.Free} {u : Vec a →ₗ[F] X.State} {w : Vec c →ₗ[F] Z.State}
    {i k h : ℕ}
    (hu : Function.Bijective u) (hv : Function.Bijective (Y.sample s)) (hw : Function.Bijective w)
    (repr : ∀ j, Y.classOf (s j) ∈ g.piece cs[j.val]!.degree)
    (l : D.induced.comp u = (Y.sample s).comp (decode b a m).mulVecLin)
    (r : E.induced.comp (Y.sample s) = w.comp (decode c b n).mulVecLin)
    (corner : Corner a b c i k h m n) (len : ds.size = h)
    (witness : cornerWitness a b c m n cs ds = true) : Cycles g D E ds := by
  let rep := propose b c m n cs ds
  have check : rep.check a b m n cs ds = true := witness
  let T := (decode b ds.size rep.cycles).mulVecLin
  let A := (decode ds.size b rep.tests).mulVecLin
  have dim := (transport_corner hu hv hw l r corner).2.2.2.2
  simp only [Representatives.check,Bool.and_eq_true] at check
  obtain ⟨⟨⟨cy,kill⟩,pair⟩,tags⟩ := check
  have iden : decode ds.size b rep.tests * decode b ds.size rep.cycles = 1 := by
    refine (product_sound pair ds.size).trans ?_
    ext p q
    simp [digit,unitBit,Nat.testBit_two_pow,Matrix.one_apply,Fin.ext_iff,eq_comm]
  have step (x : Vec ds.size) : E.induced (Y.sample s (T x)) = 0 := by
    change (E.induced.comp (Y.sample s)) _ = _
    rw [r,LinearMap.comp_apply]
    change w (((decode c b n).mulVecLin.comp (decode b ds.size rep.cycles).mulVecLin) x) = 0
    rw [← Matrix.mulVecLin_mul,zero_sound cy,
      Matrix.mulVecLin_zero,LinearMap.zero_apply,map_zero]
  let L := ((Y.sample s).comp T).codRestrict (LinearMap.ker E.induced) step
  let Q := (edges D E).mkQ.comp L
  have inj : Function.Injective Q := by
    apply (injective_iff_map_eq_zero Q).mpr
    intro x hx
    have mem : L x ∈ edges D E := (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨y,hy⟩ := (show Y.sample s (T x) ∈ LinearMap.range D.induced from mem)
    obtain ⟨v,rfl⟩ := hu.2 y
    change (D.induced.comp u) v = _ at hy
    rw [l,LinearMap.comp_apply] at hy
    have f := congrArg A (hv.1 hy)
    unfold A T at f
    rw [← LinearMap.comp_apply,← Matrix.mulVecLin_mul,zero_sound kill,Matrix.mulVecLin_zero,
      LinearMap.zero_apply,← LinearMap.comp_apply,← Matrix.mulVecLin_mul,iden] at f
    simpa using f.symm
  let _ : FiniteDimensional F Y.State := Module.Finite.equiv (LinearEquiv.ofBijective _ hv)
  have eq : finrank F (Vec ds.size) = finrank F (Homology D.induced E.induced) := by
    rw [finrank_pi,Fintype.card_fin]
    exact len.trans dim.symm
  refine ⟨L,⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj⟩,?_⟩
  intro j
  let z := T ((Pi.basisFun F (Fin ds.size)) j)
  change Y.sample s z ∈ _
  rw [← (Pi.basisFun F (Fin b)).sum_repr z,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [Pi.basisFun_repr,map_smul,Y.sample_apply]
  by_cases deg : cs[i.val]!.degree = ds[j.val]!
  · exact smul_mem _ _ (deg ▸ repr i)
  have p := List.all_eq_true.mp (List.all_eq_true.mp tags j (List.mem_finRange j)) i
    (List.mem_finRange i)
  simp only [Bool.or_eq_true,beq_iff_eq,deg,or_false] at p
  have bit : (bitsAt rep.cycles j.val).testBit i.val = false := by simpa using p
  have zero : z i = 0 := by
    unfold z T
    rw [Pi.basisFun_apply]
    change ((decode b ds.size rep.cycles).mulVec (Pi.single j 1)) i = 0
    rw [Matrix.mulVec_single_one]
    simp [decode,digit,bit]
  rw [zero,zero_smul]
  exact Submodule.zero_mem _

end
end JFlat.Disk.StateDegree
