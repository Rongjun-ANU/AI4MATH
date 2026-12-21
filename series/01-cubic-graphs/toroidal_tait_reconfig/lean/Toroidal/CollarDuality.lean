import Toroidal.RelativeIntersection

/-! The cup characterization of the dual of an embedded multicurve.
An actual singular surface cycle is decomposed into the two triangles of
each collar rectangle and triangles off the core. The normalized cocycle
pairs with every closed test cochain by evaluation on the central curve. -/
namespace Toroidal.CollarDuality
open CategoryTheory Limits Cellular SingularCurves SingularCup CollarIntersection Convexity Topology Set
open scoped Simplicial
noncomputable section
private abbrev I := unitInterval
private abbrev Δ (n : ℕ) := StdSimplex ℝ (Fin (n+1))
variable {S : TopCat.{0}}
def edge (f : C(I,S)) : (Sing S) _⦋1⦌ := (S.toSSetObjEquiv _).symm (f.comp (↑StdSimplex.homeomorphI))
private def par {n : ℕ} (f : Fin (n+1) → Fin 2) : C(Δ n,I) :=
  (↑StdSimplex.homeomorphI : C(Δ 1,I)).comp ⟨StdSimplex.map f,StdSimplex.continuous_map _ _⟩
private def early : Fin 3 → Fin 2 := ![0,1,1]
private def late : Fin 3 → Fin 2 := ![0,0,1]

private def triangle (F : C(I×I,S)) (upper : Bool) : (Sing S) _⦋2⦌ :=
  (S.toSSetObjEquiv _).symm (F.comp ((par (if upper then late else early)).prodMk (par (if upper then early else late))))

private def route : Fin 5 → C(I,I×I) := ![
  ⟨fun t => (1,t),by fun_prop⟩, ⟨fun t => (t,t),by fun_prop⟩, ⟨fun t => (t,0),by fun_prop⟩,
  ⟨fun t => (t,1),by fun_prop⟩, ⟨fun t => (0,t),by fun_prop⟩]
private def which (upper : Bool) : Fin 3 → Fin 5 := if upper then ![3,1,4] else ![0,1,2]

private theorem par_id (f : Fin 3 → Fin 2) (i : Fin 3) (h : f ∘ i.succAbove=id) (s : Δ 1) :
    par f (StdSimplex.map i.succAbove s)=StdSimplex.homeomorphI s := by
  change StdSimplex.homeomorphI ((_ : Δ 2).map f)=_
  rw [←StdSimplex.map_comp,h,StdSimplex.map_id]
private theorem par_k (f : Fin 3 → Fin 2) (i : Fin 3) (k : Fin 2) (h : f ∘ i.succAbove=fun _ => k) (s : Δ 1) :
    par f (StdSimplex.map i.succAbove s)=StdSimplex.homeomorphI (.single k) := by
  change StdSimplex.homeomorphI ((_ : Δ 2).map f)=_
  rw [←StdSimplex.map_comp,h,StdSimplex.map_const]

private theorem faces (F : C(I×I,S)) (upper : Bool) (i : Fin 3) :
    (Sing S).δ i (triangle F upper)=edge (F.comp (route (which upper i))) := by
  apply (S.toSSetObjEquiv _).injective; apply ContinuousMap.ext; intro s
  change F (par (if upper then late else early) (StdSimplex.map i.succAbove s),
    par (if upper then early else late) (StdSimplex.map i.succAbove s))=F (route (which upper i) (StdSimplex.homeomorphI s))
  apply congrArg F; cases upper <;> fin_cases i <;> apply Prod.ext
  all_goals first
    | exact par_id _ _ (by decide) s
    | exact (par_k _ _ 0 (by decide) s).trans StdSimplex.homeomorphI_single_zero
    | exact (par_k _ _ 1 (by decide) s).trans StdSimplex.homeomorphI_single_one

/-- Evaluating a closed singular one-cochain on the two triangles of any
continuous square equates the differences of its opposite sides. -/
theorem square_boundary (α : Cochain S 1) (ha : Closed α) (F : C(I×I,S)) :
    α (edge ⟨fun t => F (t,1),by fun_prop⟩) - α (edge ⟨fun t => F (t,0),by fun_prop⟩) =
    α (edge ⟨fun t => F (1,t),by fun_prop⟩) - α (edge ⟨fun t => F (0,t),by fun_prop⟩) := by
  have a := ha (triangle F false)
  have b := ha (triangle F true)
  simp only [faces] at a b
  change α (edge (F.comp (route 3))) - α (edge (F.comp (route 2))) =
    α (edge (F.comp (route 0))) - α (edge (F.comp (route 4)))
  change α (edge (F.comp (route 0)))-α (edge (F.comp (route 1)))+α (edge (F.comp (route 2)))=0 at a
  change α (edge (F.comp (route 3)))-α (edge (F.comp (route 1)))+α (edge (F.comp (route 4)))=0 at b
  linear_combination b-a

variable {B : Type} [TopologicalSpace B] (C : Collar B S)
variable {J : Type} [Fintype J] (v : J → B) (next : Equiv.Perm J) (P : ∀ j, Path (v j) (v (next j)))

def sweep (h : C(I,I)) (j : J) : C(I×I,S) :=
  ⟨fun p => C.chart (P j p.1,h p.2),C.embedded.continuous.comp (((P j).continuous.comp continuous_fst).prodMk (h.continuous.comp continuous_snd))⟩
def layer (t : I) (j : J) : (Sing S) _⦋1⦌ :=
  edge ⟨fun u => C.chart (P j u,t),C.embedded.continuous.comp ((P j).continuous.prodMk continuous_const)⟩
private def transverse (h : C(I,I)) (b : B) : (Sing S) _⦋1⦌ :=
  edge ⟨fun t => C.chart (b,h t),C.embedded.continuous.comp (continuous_const.prodMk h.continuous)⟩

omit [Fintype J] in
private theorem right (h : C(I,I)) (j : J) :
    edge ((sweep C v next P h j).comp (route 0))=transverse C h (v (next j)) := by
  apply (S.toSSetObjEquiv _).injective; apply ContinuousMap.ext; intro t
  change C.chart (P j 1,_)=C.chart (_, _)
  rw [(P j).target]; rfl
omit [Fintype J] in
private theorem left (h : C(I,I)) (j : J) :
    edge ((sweep C v next P h j).comp (route 4))=transverse C h (v j) := by
  apply (S.toSSetObjEquiv _).injective; apply ContinuousMap.ext; intro t
  change C.chart (P j 0,_)=C.chart (_, _)
  rw [(P j).source]; rfl

/-- Cancellation of the two triangle boundaries identifies the values of
every closed test cochain along any two levels of the parametrized strip. -/
private theorem levels (β : Cochain S 1) (hb : Closed β) (h : C(I,I)) :
    (∑ j,β (layer C v next P (h 1) j))=∑ j,β (layer C v next P (h 0) j) := by
  have each (j : J) :
      β (layer C v next P (h 1) j)-β (layer C v next P (h 0) j)=
      β (transverse C h (v (next j)))-β (transverse C h (v j)) := by
    let F := sweep C v next P h j
    have a := hb (triangle F false)
    have b := hb (triangle F true)
    simp only [faces] at a b
    change β (edge (F.comp (route 0)))-β (edge (F.comp (route 1)))+β (layer C v next P (h 0) j)=0 at a
    change β (layer C v next P (h 1) j)-β (edge (F.comp (route 1)))+β (edge (F.comp (route 4)))=0 at b
    rw [right] at a; rw [left] at b
    linear_combination b-a
  apply sub_eq_zero.mp
  rw [←Finset.sum_sub_distrib]
  simp_rw [each]; rw [Finset.sum_sub_distrib,Equiv.sum_comp next (fun j => β (transverse C h (v j))),sub_self]

def center : I := ⟨1/2,by constructor <;> norm_num⟩
private def upperHalf : C(I,I) :=
  ⟨fun t => ⟨(1+t.val)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩,by fun_prop⟩

/-- The two singular triangles swept out by one actual parametrized edge
of the central curve, in its original direction. -/
def rectangle (q : C(I,B)) : R ⟶ (K S).X 2 :=
  let F : C(I×I,S) := ⟨fun z => C.chart (q z.1,z.2),
    C.embedded.continuous.comp ((q.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  (Sing S).ιChainComplex (triangle F false) + (Sing S).ιChainComplex (triangle F true)

/-- The value of a normalized normal cochain cupped with a test cochain
on one rectangle is the test cochain on its upper edge. -/
theorem rectangle_cup (q : C(I,B)) (τ β : Cochain S 1)
    (off : ∀ s, (∀ t, S.toSSetObjEquiv _ s t ∉ C.core) → τ s = 0)
    (normal : ∀ b s, (∀ t, S.toSSetObjEquiv _ s t = C.chart (b,StdSimplex.homeomorphI t)) → τ s = 1) :
    rectangle C q ≫ evaluate (aw τ β) =
      β (edge ⟨fun t => C.chart (q t,1), C.embedded.continuous.comp
        (q.continuous.prodMk continuous_const)⟩) • 𝟙 R := by
  let F : C(I×I,S) := ⟨fun z => C.chart (q z.1,z.2),
    C.embedded.continuous.comp ((q.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have lower : aw τ β (triangle F false) = 0 := by
    unfold aw; rw [faces, off, zero_mul]
    intro t; rintro ⟨b, eq⟩
    have bad := congrArg (fun p : B×I => p.2.val) (C.embedded.injective eq)
    change (1/2 : ℝ) = 0 at bad
    norm_num at bad
  have upper : aw τ β (triangle F true) = β (edge (F.comp (route 3))) := by
    unfold aw; rw [faces, faces, normal (q 0) _ (fun _ => rfl), one_mul]; rfl
  change (_ + _) ≫ _ = _
  rw [Preadditive.add_comp, simplex_evaluate, simplex_evaluate, lower, upper, zero_smul, zero_add]
  rfl

def surfaceChain {A : Type} [Fintype A] (exterior : A → (Sing S) _⦋2⦌) : R ⟶ (K S).X 2 :=
  (∑ j, ((Sing S).ιChainComplex (triangle (sweep C v next P (ContinuousMap.id I) j) false)+
        (Sing S).ιChainComplex (triangle (sweep C v next P (ContinuousMap.id I) j) true)))+
    ∑ a, (Sing S).ιChainComplex (exterior a)

def surfaceClass {A : Type} [Fintype A] (exterior : A → (Sing S) _⦋2⦌)
    (cycle : surfaceChain C v next P exterior ≫ (K S).d 2 1=0) : R ⟶ (K S).homology 2 :=
  (K S).liftCycles _ 1 ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)) cycle ≫ (K S).homologyπ 2

/-- A chain-level duality calculation on a collar-compatible singular
surface cycle. The inputs describe its triangles; no intersection pairing,
cohomology equality, or specified values of either cochain are assumed. -/
theorem cup_on_collar_surface {A : Type} [Fintype A] (exterior : A → (Sing S) _⦋2⦌)
    (off : ∀ a t, S.toSSetObjEquiv _ (exterior a) t∉C.core)
    (cycle : surfaceChain C v next P exterior ≫ (K S).d 2 1=0) :
    ∃ (τ : Cochain S 1) (hτ : Closed τ),
      IntersectionTrace.functional τ hτ=IntersectionTrace.functional _ (closed_winding C.normalMap) ∧
      ∀ (β : Cochain S 1) (hb : Closed β),
        surfaceClass C v next P exterior cycle ≫ homologyCup τ β hτ hb=
          (∑ j, β (layer C v next P center j)) • 𝟙 R := by
  obtain ⟨τ,hτ,avoid,normal,same⟩ := RelativeIntersection.normalized_cocycle C
  refine ⟨τ,hτ,same,fun β hb => ?_⟩
  let h := ContinuousMap.id I
  have exteriorZero (a : A) : aw τ β (exterior a)=0 := by
    unfold aw; rw [avoid _ (fun t => off a (StdSimplex.map (2:Fin 3).succAbove t)),zero_mul]
  have lower (j : J) : aw τ β (triangle (sweep C v next P h j) false)=0 := by
    unfold aw; rw [faces]
    change τ (layer C v next P 0 j)*_=0
    rw [avoid _ (fun t => ?_),zero_mul]
    change C.chart (P j (StdSimplex.homeomorphI t),0)∉C.core
    rintro ⟨b,eq⟩
    have bad := congrArg (fun p : B×I => p.2.val) (C.embedded.injective eq)
    change (1/2:ℝ)=0 at bad; norm_num at bad
  have upper (j : J) : aw τ β (triangle (sweep C v next P h j) true)=β (layer C v next P 1 j) := by
    unfold aw; rw [faces,faces]
    change τ (edge ((sweep C v next P h j).comp (route 4)))*β (layer C v next P 1 j)=_
    rw [left,normal (v j) _ (fun _ => rfl),one_mul]
  have eq : (∑ j,β (layer C v next P 1 j))=∑ j,β (layer C v next P center j) := by
    have high : upperHalf 1=1 := Subtype.ext (by norm_num [upperHalf])
    have low : upperHalf 0=center := Subtype.ext (by norm_num [upperHalf,center])
    simpa only [high,low] using levels C v next P β hb upperHalf
  change (_ ≫ (K S).homologyπ 2) ≫ ((K S).homologyι 2 ≫ _) = _
  rw [Category.assoc,←Category.assoc ((K S).homologyπ 2),HomologicalComplex.homology_π_ι]
  simp only [HomologicalComplex.descOpcycles',←Category.assoc,HomologicalComplex.liftCycles_i]
  rw [Category.assoc,HomologicalComplex.p_descOpcycles]
  dsimp only [h] at lower upper
  simp only [surfaceChain,Preadditive.add_comp,Preadditive.sum_comp,simplex_evaluate,
    lower,upper,exteriorZero,zero_smul,zero_add,Finset.sum_const_zero,add_zero]
  rw [←Finset.sum_smul,eq]

def centralChain : R ⟶ (K S).X 1 := ∑ j, (Sing S).ιChainComplex (layer C v next P center j)

private theorem central_closed : centralChain C v next P ≫ (K S).d 1 0=0 := by
  let w (j : J) : R ⟶ (K S).X 0 := (Sing S).ιChainComplex (TopCat.toSSetObj₀Equiv.symm (C.chart (v j,center)))
  have boundary (j : J) : (Sing S).ιChainComplex (layer C v next P center j) ≫ (K S).d 1 0=w (next j)-w j := by
    let p := (P j).map (f:=fun b => C.chart (b,center)) (C.embedded.continuous.comp (continuous_id.prodMk continuous_const))
    change (Sing S).ιChainComplex (Drawing.oneSimplex S p) ≫ (K S).d 1 0=_
    rw [SSet.ιChainComplex_d]
    change (∑ i : Fin 2,(-1:ℤ)^i.val • (Sing S).ιChainComplex ((Sing S).δ i (Drawing.oneSimplex S p)))=_
    rw [Fin.sum_univ_two,Drawing.endpoint S p 0,Drawing.endpoint S p 1]
    simp [w,sub_eq_add_neg]
  simp only [centralChain,Preadditive.sum_comp,boundary,Finset.sum_sub_distrib,Equiv.sum_comp next w,sub_self]

def centralClass : R ⟶ (K S).homology 1 :=
  (K S).liftCycles _ 0 ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)) (central_closed C v next P) ≫ (K S).homologyπ 1

private theorem evaluate_center (β : Cochain S 1) (hb : Closed β) :
    centralClass C v next P ≫ IntersectionTrace.functional β hb=(∑ j,β (layer C v next P center j)) • 𝟙 R := by
  change (_ ≫ (K S).homologyπ 1) ≫ ((K S).homologyι 1 ≫ _) = _
  rw [Category.assoc,←Category.assoc ((K S).homologyπ 1),HomologicalComplex.homology_π_ι]
  simp only [HomologicalComplex.descOpcycles',←Category.assoc,HomologicalComplex.liftCycles_i]
  rw [Category.assoc,HomologicalComplex.p_descOpcycles]
  simp only [centralChain,Preadditive.sum_comp,simplex_evaluate,Finset.sum_smul]

/-- The cup characterization of the dual curve class on actual singular
H₂ and H₁. The only surface input is the closed chain of collar rectangles
and exterior triangles. It may be used on a fundamental cycle when a
compatible triangulation representing that cycle has been constructed. -/
theorem dual_curve_class {A : Type} [Fintype A] (exterior : A → (Sing S) _⦋2⦌)
    (off : ∀ a t, S.toSSetObjEquiv _ (exterior a) t∉C.core)
    (cycle : surfaceChain C v next P exterior ≫ (K S).d 2 1=0) :
    ∃ (τ : Cochain S 1) (hτ : Closed τ),
      IntersectionTrace.functional τ hτ=IntersectionTrace.functional _ (closed_winding C.normalMap) ∧
      ∀ (β : Cochain S 1) (hb : Closed β), surfaceClass C v next P exterior cycle ≫ homologyCup τ β hτ hb =
        centralClass C v next P ≫ IntersectionTrace.functional β hb := by
  obtain ⟨τ,hτ,same,cu⟩ := cup_on_collar_surface C v next P exterior off cycle
  exact ⟨τ,hτ,same,fun β hb => (cu β hb).trans (evaluate_center C v next P β hb).symm⟩

end
end Toroidal.CollarDuality
