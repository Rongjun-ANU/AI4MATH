import HomologicalSnark.FlowerFaces

/-! The three-face obstruction in the cellular quotient of the graph cycle space.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerCells.Cellular

private def atPetal (x : Space k) (i : Fin k) := x.val[i.val]'(x.property.1.symm ▸ i.isLt)
private def facePetal (M : FaceMap k F) (i : Fin k) := M.petals[i.val]'(M.count.symm ▸ i.isLt)

private theorem at_add (a b : Space k) (i : Fin k) :
    atPetal (addCycles a b) i = cellXor (atPetal a i) (atPetal b i) := by
  simp [atPetal,addCycles,edgeXor]

def homologous (M : FaceMap k F) (a b : Space k) := ∃ u : F → Bool,
  ∀ i : Fin k, cellXor (atPetal a i) (atPetal b i) = (facePetal M i).eval u

private theorem cell_comm (x y : Cell) : cellXor x y = cellXor y x := by
  simp [cellXor,BitVec.xor_comm]

private theorem cell_cancel (x y z : Cell) :
    cellXor (cellXor x y) (cellXor y z) = cellXor x z := by
  have drop (a b : Link) : a ^^^ (a ^^^ b) = b := by rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  simp [cellXor,BitVec.xor_assoc,drop]

def faceSetoid (M : FaceMap k F) : Setoid (Space k) where
  r := homologous M
  iseqv := ⟨by
    intro a
    refine ⟨fun _ => false,fun i => ?_⟩
    simp [cellXor,Petal.eval,Sides.eval,cut,pack] <;> rfl,
    by rintro a b ⟨u,h⟩; exact ⟨u,fun i => (cell_comm _ _).trans (h i)⟩,
    by
      rintro a b c ⟨u,hu⟩ ⟨v,hv⟩
      refine ⟨fun f => u f ^^ v f,fun i => ?_⟩
      rw [eval_add,← hu i,← hv i,cell_cancel]⟩

/-- Mod-two cellular homology in degree one: vertex-even edge chains modulo face boundaries. -/
def H1 (M : FaceMap k F) := Quotient (faceSetoid M)
def faceClass (M : FaceMap k F) (a : Space k) : H1 M := Quotient.mk _ a

theorem class_eq_iff (M : FaceMap k F) (a b : Space k) :
    faceClass M a = faceClass M b ↔ homologous M a b :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := faceSetoid M) h⟩

def HasSumFreeImage (M : FaceMap k F) := ∀ a b c : Space k, Factor a.val → Factor b.val →
    Factor c.val → faceClass M (addCycles a b) ≠ faceClass M c

theorem forbidden_boundary (M : FaceMap k F) (u : F → Bool) (hf : Forbidden (M.boundary u)) :
    ¬ HasSumFreeImage M := by
  rintro sf
  obtain ⟨x,y,z,hx,hy,hz,hs⟩ := hf
  have len : (M.boundary u).length = k := (List.length_map _).trans M.count
  obtain ⟨lx,ly,lz⟩ := sum3_lengths hs
  let a : Space k := ⟨x,lx.trans len,factor_cycle hx⟩
  let b : Space k := ⟨y,ly.trans len,factor_cycle hy⟩
  let c : Space k := ⟨z,lz.trans len,factor_cycle hz⟩
  let bd : Space k := ⟨M.boundary u,len,boundary_cycle M u⟩
  have eq : addCycles (addCycles a b) c = bd := Subtype.ext (add_three hs)
  apply sf a b c hx hy hz
  apply (class_eq_iff M _ _).mpr
  refine ⟨u,fun i => ?_⟩
  have point := congrArg (fun v => atPetal v i) eq
  rw [at_add] at point
  simpa [bd,atPetal,facePetal,FaceMap.boundary] using point

/-- Saturation tests the parity of every nonzero facial boundary. -/
theorem sum_free_iff_boundary_odd (M : FaceMap k F) (large : 5 ≤ k) (odd : k%2 = 1) :
    HasSumFreeImage M ↔ ∀ u, Nonzero (M.boundary u) → totalParity (M.boundary u) = true := by
  have len (u : F → Bool) : (M.boundary u).length = k := (List.length_map _).trans M.count
  constructor
  · intro sf u nz
    cases h : totalParity (M.boundary u)
    · exact ((forbidden_boundary M u ((flower_saturation _ (by rw [len]; exact large)
        (by rw [len]; exact odd)).mpr ⟨boundary_cycle M u,nz,h⟩)) sf).elim
    · rfl
  · intro allOdd a b c ha hb hc eq
    obtain ⟨u,atEnds⟩ := (class_eq_iff M _ _).mp eq
    let t := addCycles (addCycles a b) c
    have listEq : t.val = M.boundary u := by
      apply List.ext_getElem (t.property.1.trans (len u).symm)
      intro i hi _
      let j : Fin k := ⟨i,t.property.1 ▸ hi⟩
      have point : atPetal t j = (facePetal M j).eval u := (at_add _ _ j).trans (atEnds j)
      simpa [atPetal,facePetal,j,FaceMap.boundary] using point
    have forbidden : Forbidden (M.boundary u) := listEq ▸
      ⟨a.val,b.val,c.val,ha,hb,hc,three_add (a.property.1.trans b.property.1.symm)
        (a.property.1.trans c.property.1.symm)⟩
    obtain ⟨_,nz,even⟩ := (flower_saturation _ (by rw [len]; exact large)
      (by rw [len]; exact odd)).mp forbidden
    exact Bool.noConfusion ((allOdd u nz).symm.trans even)

/-- With precisely two faces the one nonzero boundary decides sum-freeness. -/
theorem two_faces_sum_free_iff [DecidableEq F] (M : FaceMap k F) (large : 5 ≤ k) (odd : k%2 = 1)
    (a b : F) (ab : a ≠ b) (two : ∀ f, f = a ∨ f = b) :
    HasSumFreeImage M ↔ totalParity (M.boundary (fun f => decide (f = a))) = true := by
  let single (f : F) := decide (f = a)
  rw [sum_free_iff_boundary_odd M large odd]
  constructor
  · intro h
    apply h
    apply Classical.byContradiction
    intro zero
    have same := (boundary_zero_iff_constant M single).mp zero a b
    simp [single,ab.symm] at same
  · intro parity u nz
    have ne : u a ≠ u b := by
      intro eq
      apply (boundary_zero_iff_constant M u).mpr _ nz
      intro x y
      rcases two x with rfl|rfl <;> rcases two y with rfl|rfl <;> simp [eq]
    have edge (p : Side F) : cut u p = cut single p := by
      obtain ⟨x,y⟩ := p
      rcases two x with hx|hx <;> rcases two y with hy|hy <;> rw [hx,hy] <;>
        cases ha : u a <;> cases hb : u b <;> simp_all [cut,single,Ne.symm ab]
    have same : M.boundary u = M.boundary single := by
      apply List.map_congr_left
      intro p _
      simp only [Petal.eval,Sides.eval,edge]
    exact same ▸ parity

/-- For any three distinct faces either one of the first two singleton faces, or their
union, has a nonzero even boundary. All three face chains have nonconstant coefficients. -/
theorem three_faces_even_boundary (M : FaceMap k F) (a b c : F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ u : F → Bool, Nonzero (M.boundary u) ∧ totalParity (M.boundary u) = false := by
  classical
  let u (f : F) := decide (f = a)
  let v (f : F) := decide (f = b)
  let both (f : F) := u f ^^ v f
  have nz (w : F → Bool) (i j : F) (ne : w i ≠ w j) : Nonzero (M.boundary w) :=
    Classical.byContradiction (fun h => ne ((boundary_zero_iff_constant M w).mp h i j))
  cases hu : totalParity (M.boundary u) with
  | false => exact ⟨u,nz u a c (by simp [u,Ne.symm ac]),hu⟩
  | true =>
    cases hv : totalParity (M.boundary v) with
    | false => exact ⟨v,nz v b c (by simp [v,Ne.symm bc]),hv⟩
    | true =>
      refine ⟨both,nz both a c (by simp [both,u,v,ab,Ne.symm ac,Ne.symm bc]),?_⟩
      change totalParity (M.boundary (fun f => u f ^^ v f)) = false
      rw [boundary_add,total_xor (by simp [FaceMap.boundary]),hu,hv]
      rfl

/-- Theorem 4.1(b) for arbitrary (possibly twisted) cellular face incidences, using
the quotient map itself. No Betti number, Euler equation or linear map is supplied. -/
theorem flower_cellular_obstruction (M : FaceMap k F) (large : 5 ≤ k) (odd : k%2 = 1)
    (a b c : F) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ¬ HasSumFreeImage M := by
  obtain ⟨u,nz,even⟩ := three_faces_even_boundary M a b c ab ac bc
  have len : (M.boundary u).length = k := (List.length_map _).trans M.count
  exact forbidden_boundary M u ((flower_saturation _ (by omega) (by omega)).mpr
    ⟨boundary_cycle M u,nz,even⟩)

theorem flower_face_bound (M : FaceMap k (Fin f)) (large : 5 ≤ k) (odd : k%2 = 1)
    (sf : HasSumFreeImage M) : f ≤ 2 := by
  apply Nat.le_of_not_gt
  intro h
  exact flower_cellular_obstruction M large odd ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩
    (fun e => (by decide : (0:Nat) ≠ 1) (congrArg Fin.val e))
    (fun e => (by decide : (0:Nat) ≠ 2) (congrArg Fin.val e))
    (fun e => (by decide : (1:Nat) ≠ 2) (congrArg Fin.val e)) sf

/-- For an orientable cellular embedding the Euler formula computes its genus from its
face count. The face bound and nonemptiness both follow from the same incidence map. -/
theorem flower_orientable_genus (M : FaceMap k (Fin f)) (large : 5 ≤ k) (odd : k%2 = 1)
    (sf : HasSumFreeImage M) (euler : 2*g + f = 2*k+2) : f = 2 ∧ g = k := by
  have faces := flower_face_bound M large odd sf
  have existsFace := M.start.b.1.isLt
  omega

end HomologicalSnark.FlowerCells.Cellular
