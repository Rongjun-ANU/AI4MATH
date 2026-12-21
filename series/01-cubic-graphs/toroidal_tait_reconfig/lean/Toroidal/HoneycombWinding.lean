import Toroidal.HoneycombParity
import Toroidal.MarkedPeriodIdentity
import Toroidal.IntersectionTrace

/-! Winding of the actual bicolored singular cycles of the physical honeycomb
torus. Its determinant is the usual oriented-torus intersection formula. -/
namespace Toroidal.HoneycombWinding
open CategoryTheory Dir Cellular Cellular.Rotation SingularCurves SingularCup
open HoneycombParity TorusCover EmbeddedHoneycomb IntegralRayTransfer
open CoveringHomology TorusSingularBasis FlatHexagons Convexity Topology
open scoped Simplicial
noncomputable section
variable {a b : ℤ}

private def arc (e : TorusCell a b × Dir) : Path (EmbeddedHoneycomb.point (false,e.1))
    (EmbeddedHoneycomb.point (true,e.1+project a b (offset e.2))) :=
  ⟨⟨edgePath e.1 e.2,continuous_segment _ _ _ _⟩,(endpoints e.1 e.2).1,(endpoints e.1 e.2).2⟩

def drawing (a b : ℤ) : Drawing (rotation a b) (original a b) :=
  Drawing.ofPaths _ _ EmbeddedHoneycomb.point arc

/-- The three outward vectors of the lifted physical edge paths occur in
the same clockwise cyclic order at both sublattices. -/
theorem physical_rotation (s : Bool) (d : Dir) :
    let ray (k : Dir) := if s then -(physB+integerGrid (offset k)-physA)
      else physB+integerGrid (offset k)-physA
    (ray d).1*(ray (Cellular.next d)).2-(ray d).2*(ray (Cellular.next d)).1= -(1/3:ℝ) := by
  cases s <;> cases d <;> norm_num [Cellular.next,physA,physB,integerGrid,offset]

private def projectionMap (a b : ℤ) : original a b ⟶ base := TopCat.ofHom
  ⟨projection integerGrid (lattice a b),(quotient_map _ _).continuous⟩

private def chart (a b : ℤ) (hn : normSq a b≠0) : base ≃ₜ original a b :=
  (PhysicalPeriodCover.W a b).quotientChart (by rwa [PhysicalPeriodCover.W_det]) _
    (by rw [PhysicalPeriodCover.W_periods]; rfl)

private theorem projection_periods (hn : normSq a b≠0) (z : H₁Z (original a b)) :
    coordinates (push (projectionMap a b) z)=periodMap a b (MarkedPeriodIdentity.periodCoordinates a b hn z) := by
  let W := PhysicalPeriodCover.W a b
  let g := chart a b hn
  let f := (TopCat.isoOfHomeo g).hom ≫ projectionMap a b
  have acts (p : Plane) : f (TorusWindingZ.q p)=TorusWindingZ.q (W.R p) := rfl
  let u := (byHomeo g).symm z
  have action := linear_action W f acts u
  rw [show push f=push (TopCat.isoOfHomeo g).hom ≫ push (projectionMap a b) from F.map_comp _ _] at action
  change coordinates (push (projectionMap a b) (byHomeo g ((byHomeo g).symm z)))=W.Z (coordinates u) at action
  rw [LinearEquiv.apply_symm_apply,show W.Z=periodMap a b from PhysicalPeriodCover.W_periods _ _] at action
  exact action

variable [Fintype (TorusCell a b)] (c : Labels a b) (hc : Proper c)

private def weight (j : Dir → Dir → ℤ) (e : TorusCell a b × Dir) := j e.2 (c e.1 e.2)

def signedChain (j : Dir → Dir → ℤ) : coeff ⟶ (chains (original a b)).X 1 :=
  ∑ e,weight c j e • edgeZ (S:=original a b) (arc e)

private theorem dir_sum {A : Type*} [AddCommMonoid A] (f : Dir → A) :
    ∑ d,f d=f flat+f left+f up := by
  change (∑ d ∈ ({flat,left,up}:Finset Dir),f d)=_
  simp [add_assoc]

include hc in
theorem signed_closed (j : Dir → Dir → ℤ) (hj : Chains.LocalCycle j) :
    signedChain c j ≫ (chains (original a b)).d 1 0=0 := by
  let A (x : TorusCell a b) := vertexZ (S:=original a b) (EmbeddedHoneycomb.point (false,x))
  let B (x : TorusCell a b) := vertexZ (S:=original a b) (EmbeddedHoneycomb.point (true,x))
  have zero (f : TorusCell a b → Dir → Dir) (p : ∀ x,Function.Bijective (f x))
      (v : TorusCell a b → (coeff ⟶ (chains (original a b)).X 0)) :
      ∑ x,∑ d,j d (f x d) • v x=0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [←Finset.sum_smul,dir_sum,hj _ (p x),zero_smul]
  have shift (d : Dir) :
      (∑ x,j d (c x d) • B (x+project a b (offset d)))=∑ x,j d (atB c x d) • B x := by
    simpa only [atB,add_sub_cancel_right] using
      Flux.shift_sum (fun x => j d (atB c x d) • B x) (project a b (offset d))
  simp only [signedChain,Preadditive.sum_comp,Preadditive.zsmul_comp,ends,smul_sub,
    Finset.sum_sub_distrib,Fintype.sum_prod_type]
  change (∑ x,∑ d,j d (c x d) • B (x+project a b (offset d)))-(∑ x,∑ d,j d (c x d) • A x)=0
  rw [Finset.sum_comm]; simp_rw [shift]
  rw [Finset.sum_comm,zero _ hc.B B,zero _ hc.A A,sub_self]

def signedClass (j : Dir → Dir → ℤ) (hj : Chains.LocalCycle j) : H₁Z (original a b) :=
  cycleClass _ (signed_closed c hc j hj) 1

private abbrev pushed {S : TopCat.{0}} (f : S ⟶ base) (s : (Sing S) _⦋1⦌) :=
  (TopCat.toSSet.map f).app _ s

/-- Evaluate both integer singular winding cocycles on a signed physical chain. -/
theorem winding_sum (f : original a b ⟶ base) (j : Dir → Dir → ℤ) (hj : Chains.LocalCycle j)
    (s : Bool) :
    TorusWindingZ.coordinate s (coordinates (push f (signedClass c hc j hj)))=
      ∑ e,weight c j e*TorusWindingZ.coordinate s (TorusWindingZ.jump (pushed f ((drawing a b).path e))) := by
  have each (e : TorusCell a b × Dir) : edgeZ (S:=original a b) (arc e) ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) coeff).f 1 ≫ TorusWindingZ.evaluate s=
      TorusWindingZ.coordinate s (TorusWindingZ.jump (pushed f ((drawing a b).path e))) • 𝟙 coeff := by
    unfold edgeZ
    rw [←Category.assoc,SSet.ι_chainComplexMap_f,TorusWindingZ.on_edge]
    rfl
  have h := cycle_winding f (signedChain c j) (signed_closed c hc j hj) s
  simp only [signedChain,Preadditive.sum_comp,Preadditive.zsmul_comp,each,smul_smul,←Finset.sum_smul] at h
  have v := ConcreteCategory.congr_hom h (1:ℤ)
  change TorusWindingZ.winding s (push f (signedClass c hc j hj))=_ at v
  have e : TorusWindingZ.coordinate s (coordinates (push f (signedClass c hc j hj)))=
      TorusWindingZ.winding s (push f (signedClass c hc j hj)) := by cases s <;> rfl
  rw [e]; simpa using v

omit [Fintype (TorusCell a b)] in
private theorem project_line (x : TorusCell a b) (d : Dir) (t : unitInterval) :
    projection integerGrid (lattice a b) (edgePath x d t)=
      TorusWindingZ.q (physA+t.val • (physB+integerGrid (offset d)-physA)) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (lattice a b) x
  unfold edgePath EmbeddedHoneycomb.segment
  rw [map_add,projection_mk]
  change TorusWindingZ.q (integerGrid z)+_ = _
  rw [show TorusWindingZ.q (integerGrid z)=0 from (QuotientAddGroup.eq_zero_iff _).2 ⟨z,rfl⟩,zero_add]

omit [Fintype (TorusCell a b)] in
private theorem projected_edge (x : TorusCell a b) (d : Dir) :
    TorusWindingZ.jump (pushed (projectionMap a b) ((drawing a b).path (x,d)))=offset d := by
  let s := pushed (projectionMap a b) ((drawing a b).path (x,d))
  let L : C(TorusWindingZ.Δ 1,Plane) := ⟨fun t =>
    physA+(StdSimplex.homeomorphI t).val • (physB+integerGrid (offset d)-physA),by fun_prop⟩
  have lift (t) : TorusWindingZ.q (L t)=TorusWindingZ.point s t :=
    (project_line x d (StdSimplex.homeomorphI t)).symm
  have start : L (.single 0)=physA := by
    change physA+(StdSimplex.homeomorphI (.single 0)).val • _=physA
    rw [StdSimplex.homeomorphI_single_zero]
    change physA+(0:ℝ) • _=physA; simp
  have finish : L (.single 1)=physB+integerGrid (offset d) := by
    change physA+(StdSimplex.homeomorphI (.single 1)).val • _=_
    rw [StdSimplex.homeomorphI_single_one]
    change physA+(1:ℝ) • _=_; rw [one_smul]; abel
  have same : TorusWindingZ.level physB=TorusWindingZ.level physA := by
    ext <;> norm_num [TorusWindingZ.level,physA,physB]
  rw [TorusWindingZ.jump_on_lift s L lift,start,finish,TorusWindingZ.level_shift,same]; abel

theorem physical_column (hn : normSq a b≠0) (j : Dir → Dir → ℤ) (hj : Chains.LocalCycle j) :
    periodMap a b (MarkedPeriodIdentity.periodCoordinates a b hn (signedClass c hc j hj))=
      PhysicalPeriodCover.total c j := by
  rw [←projection_periods]
  have each (s : Bool) := winding_sum c hc (projectionMap a b) j hj s
  simp only [Fintype.sum_prod_type,projected_edge,dir_sum,weight] at each
  apply Prod.ext
  · simpa [TorusWindingZ.coordinate,offset,PhysicalPeriodCover.total] using each false
  · simpa [TorusWindingZ.coordinate,offset,PhysicalPeriodCover.total] using each true

private def modWinding {S : TopCat.{0}} (f : S ⟶ base) (s : Bool) : Cochain S 1 := fun t =>
  (TorusWindingZ.coordinate s (TorusWindingZ.jump (pushed f t)) : ℤ)

private theorem modWinding_closed {S : TopCat.{0}} (f : S ⟶ base) (s : Bool) :
    Closed (modWinding f s) := by
  intro t
  let g := TopCat.toSSet.map f
  have side (i : Fin 3) : g.app _ ((Sing S).δ i t)=(Sing base).δ i (g.app _ t) :=
    ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ i).op) t
  have h := congrArg (TorusWindingZ.coordinate s) (TorusWindingZ.closed_jump (g.app _ t))
  simp only [map_add,map_sub,map_zero] at h
  have mapped (i : Fin 3) : pushed f ((Sing S).δ i t)=(Sing base).δ i (g.app _ t) := side i
  simp only [modWinding,mapped]
  simpa only [Int.coe_castRingHom,Int.cast_add,Int.cast_sub,Int.cast_zero] using congrArg (Int.castRingHom F₂) h

/-- The two coordinate evaluations on mod-two singular homology in the W basis. -/
def periodFunctional (hn : normSq a b≠0) (s : Bool) : H₁ (original a b) ⟶ R :=
  let f := (TopCat.isoOfHomeo (chart a b hn)).inv
  IntersectionTrace.functional _ (modWinding_closed f s)

def intersection (hn : normSq a b≠0) : Surface.Pairing (H₁ (original a b)) where
  form x y := periodFunctional hn false x*periodFunctional hn true y-
    periodFunctional hn true x*periodFunctional hn false y
  addL x y z := by simp only [map_add]; ring
  addR x y z := by simp only [map_add]; ring
  alt x := by ring

private def periodVector (hn : normSq a b≠0) (j : Dir → Dir → ℤ) (hj : Chains.LocalCycle j) :=
  MarkedPeriodIdentity.periodCoordinates a b hn (signedClass c hc j hj)

private theorem mod_period (hn : normSq a b≠0) (j : Dir → Dir → ℤ) (hj : Chains.LocalCycle j)
    (k : Dir) (support : ∀ e, ((paint c hc).bicolored k).val e=(weight c j e:F₂)) (s : Bool) :
    periodFunctional hn s ((drawing a b).curveClass ((paint c hc).bicolored k))=
      (TorusWindingZ.coordinate s (periodVector c hc hn j hj):ℤ) := by
  let f := (TopCat.isoOfHomeo (chart a b hn)).inv
  have wind := winding_sum c hc f j hj s
  change TorusWindingZ.coordinate s (periodVector c hc hn j hj)=_ at wind
  unfold periodFunctional
  rw [IntersectionTrace.eval_curve,wind,Int.cast_sum]
  exact Finset.sum_congr rfl (fun e _ => by rw [support,Int.cast_mul]; rfl)

/-- In the actual physical drawing the signed singular classes reduce to the
two bicolored classes, and their winding determinant gives the vertex parity
for every admissible pair of periods and every proper coloring. -/
theorem physical_signature (ha : b<a) (hb : 0<b) (cop : IsCoprime a b) (hn : normSq a b≠0) :
    (intersection hn).form ((drawing a b).curveClass ((paint c hc).bicolored left))
      ((drawing a b).curveClass ((paint c hc).bicolored flat))=(paint c hc).parity := by
  have first (e) : ((paint c hc).bicolored left).val e=(weight c (flow flat) e:F₂) := by
    change (if c e.1 e.2=left then (0:F₂) else 1)=(flow flat e.2 (c e.1 e.2):F₂)
    unfold flow; cases c e.1 e.2 <;> decide
  have second (e) : ((paint c hc).bicolored flat).val e=(weight c (flow left) e:F₂) := by
    change (if c e.1 e.2=flat then (0:F₂) else 1)=(flow left e.2 (c e.1 e.2):F₂)
    unfold flow; cases c e.1 e.2 <;> decide
  let u := periodVector c hc hn (flow flat) closed_flat
  let v := periodVector c hc hn (flow left) closed_left
  have equality := signed_signature c hc ha hb cop u v
    (physical_column c hc hn _ closed_flat) (physical_column c hc hn _ closed_left)
  have parity := congrArg (Int.castRingHom F₂) equality
  simp only [Int.coe_castRingHom,Int.cast_sub,Int.cast_sum,Int.cast_natCast] at parity
  change _*_-_*_=(paint c hc).parity
  rw [mod_period c hc hn _ closed_flat left first,mod_period c hc hn _ closed_left flat second,
    mod_period c hc hn _ closed_flat left first,mod_period c hc hn _ closed_left flat second]
  change (u.1:F₂)*v.2-(u.2:F₂)*v.1=_
  rw [←Int.cast_mul,←Int.cast_mul,←Int.cast_sub,show u.1*v.2-u.2*v.1=det u v from rfl,parity,
    Tait.formula,Fintype.card_prod,Fintype.card_bool]
  have sign (p : Equiv.Perm Dir) : (reversal p:F₂)=(if Ribbon.reverseBit p then 1 else 0) := by
    unfold reversal; split <;> simp_all
  simp_rw [sign]
  rw [show 2*Fintype.card (TorusCell a b)/2=Fintype.card (TorusCell a b) by omega]
  exact (by decide : ∀ x y : F₂, x-y=y+x) _ _

def invariant (hn : normSq a b≠0) :=
  (intersection hn).form ((drawing a b).curveClass ((paint c hc).bicolored left))
    ((drawing a b).curveClass ((paint c hc).bicolored flat))

theorem physical_kempe (ha : b<a) (hb : 0<b) (cop : IsCoprime a b) (hn : normSq a b≠0)
    (c' : Labels a b) (hc' : Proper c') (r s : Dir) (inside : Bool × TorusCell a b → Bool)
    (sw : (paint c hc).switchOn (paint c' hc') r s inside) :
    invariant c hc hn=invariant c' hc' hn := by
  unfold invariant
  rw [physical_signature c hc ha hb cop hn,physical_signature c' hc' ha hb cop hn]
  exact (paint c hc).kempe_invariant _ r s inside sw

theorem physical_relative_signature (ha : b<a) (hb : 0<b) (cop : IsCoprime a b) (hn : normSq a b≠0)
    (c' : Labels a b) (hc' : Proper c') :
    (if invariant c hc hn+invariant c' hc' hn=0 then (1:ℤ) else -1)=
      ∏ t, ((Equiv.Perm.sign ((paint c' hc').frame t*((paint c hc).frame t)⁻¹):ℤˣ):ℤ) := by
  unfold invariant
  rw [physical_signature c hc ha hb cop hn,physical_signature c' hc' ha hb cop hn]
  exact (paint c hc).relative_signature _

theorem physical_symmetry (hn : normSq a b≠0) :
    let D := drawing a b
    let C := paint c hc
    invariant c hc hn=(intersection hn).form (D.curveClass (C.bicolored left)) (D.curveClass (C.bicolored up)) ∧
    invariant c hc hn=(intersection hn).form (D.curveClass (C.bicolored flat)) (D.curveClass (C.bicolored up)) :=
  (drawing a b).singular_symmetry (intersection hn) (paint c hc)

/-- The canonical lattice coloring has nonzero intersection on every
admissible physical torus. Both its vertex frames are the identity and
the number of cells is odd. -/
theorem canonical_intersection (ha : b<a) (hb : 0<b) (cop : IsCoprime a b) (hn : normSq a b≠0) :
    invariant (a:=a) (b:=b) (global 1)
      ⟨fun _ => (Equiv.refl Dir).bijective,fun _ => (Equiv.refl Dir).bijective⟩ hn=1 := by
  let proper : Proper (a:=a) (b:=b) (global 1) :=
    ⟨fun _ => (Equiv.refl Dir).bijective,fun _ => (Equiv.refl Dir).bijective⟩
  have bit (t : Bool × TorusCell a b) : Ribbon.reverseBit ((paint (global 1) proper).frame t)=false := by
    rcases t with ⟨s,x⟩; cases s <;> rfl
  have index := cell_order ha hb cop
  rw [Nat.card_eq_fintype_card] at index
  obtain ⟨j,k,bez⟩ := cop
  have modBez := congrArg (Int.castRingHom F₂) bez
  simp only [map_add,map_mul,map_one,Int.coe_castRingHom] at modBez
  have odd : (normSq a b:F₂)=1 := by
    simp only [normSq,Int.cast_add,Int.cast_mul]
    exact (by decide : ∀ a b j k : F₂, j*a+k*b=1 → a*a+a*b+b*b=1) _ _ _ _ modBez
  change invariant (global 1) proper hn=1
  rw [invariant,physical_signature _ proper ha hb ⟨j,k,bez⟩ hn,Tait.formula]
  simp only [bit,Bool.false_eq_true,ite_false,Finset.sum_const_zero,add_zero,Fintype.card_prod,Fintype.card_bool]
  rw [show 2*Fintype.card (TorusCell a b)/2=Fintype.card (TorusCell a b) by omega]
  exact (show (Fintype.card (TorusCell a b):F₂)=(normSq a b:F₂) by exact_mod_cast congrArg (Int.castRingHom F₂) index).trans odd

end
end Toroidal.HoneycombWinding
