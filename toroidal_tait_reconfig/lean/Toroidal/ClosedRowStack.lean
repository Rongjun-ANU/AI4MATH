import Toroidal.PortalSquare

/-! A constructive closed-disk chart for a finite stack of horizontal
rectangles. Every pair of consecutive rows may have different widths. The
common interval must have positive length, and may touch any corners. -/
namespace Toroidal.ClosedRowStack
open PortalSquare Set Topology
open Toroidal.FlatHexagons
noncomputable section

structure Row where
  l : ℝ
  r : ℝ
  y : ℝ
  width : l<r

def Row.rect (A : Row) : Set Plane := Icc (A.l,A.y) (A.r,A.y+1)
def Row.edge (A : Row) (s : I) : Plane := (mix A.l A.r s,A.y+1)

structure Panel (U : Set Plane) (A : Row) where
  map : C(Square,Plane)
  inj : Function.Injective map
  image : range map=U
  top : ∀ s, map (s,1)=A.edge s
  below : ∀ p∈U, p.2≤A.y+1
  crest : ∀ p∈U, p.2=A.y+1 → p.1∈Icc A.l A.r
  lastRow : A.rect⊆U
  inside : ∀ p, Inside p → map p∈interior U

private def param {l r : ℝ} (w : l<r) (z : ℝ) (h : z∈Icc l r) : I :=
  ⟨(z-l)/(r-l),div_nonneg (sub_nonneg.mpr h.1) (sub_pos.mpr w).le,
    (div_le_one (sub_pos.mpr w)).2 (by linarith [h.2])⟩

private theorem eval_param {l r : ℝ} (w : l<r) (z : ℝ) (h : z∈Icc l r) :
    mix l r (param w z h)=z := by
  dsimp [mix,param]; field_simp [ne_of_gt (sub_pos.mpr w)]; ring

private theorem mix_bounds {l r : ℝ} (w : l<r) (s : I) : mix l r s∈Icc l r := by
  unfold mix
  have v := (sub_pos.mpr w).le
  constructor <;> linarith [mul_nonneg v s.property.1,mul_le_mul_of_nonneg_left s.property.2 v]

private def rectangle (A : Row) : Panel A.rect A where
  map := ⟨fun p => (mix A.l A.r p.1,A.y+p.2.val),by unfold mix; fun_prop⟩
  inj := by
    intro p q eq
    have x : A.l+(A.r-A.l)*p.1.val=A.l+(A.r-A.l)*q.1.val := congrArg Prod.fst eq
    have y : A.y+p.2.val=A.y+q.2.val := congrArg Prod.snd eq
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ (sub_pos.mpr A.width).ne' (add_left_cancel x))) (Subtype.ext (add_left_cancel y))
  image := by
    ext z; constructor
    · rintro ⟨p,rfl⟩
      have ht := mix_bounds A.width p.1
      exact ⟨⟨ht.1,by dsimp; linarith [p.2.property.1]⟩,⟨ht.2,by dsimp; linarith [p.2.property.2]⟩⟩
    · rintro ⟨⟨l,lo⟩,r,hi⟩
      let t : I := ⟨z.2-A.y,by constructor <;> linarith⟩
      exact ⟨(param A.width z.1 ⟨l,r⟩,t),Prod.ext (eval_param A.width z.1 ⟨l,r⟩) (by change A.y+(z.2-A.y)=z.2; ring)⟩
  top := fun _ => rfl
  below := fun _ hz => hz.2.2
  crest := fun _ hz _ => ⟨hz.1.1,hz.2.1⟩
  lastRow := Subset.rfl
  inside := by
    intro p hp
    have x := mix_strict A.width p.1 hp.1 hp.2.1
    have cover : Ioo A.l A.r ×ˢ Ioo A.y (A.y+1) ⊆ A.rect := fun _ h =>
      ⟨⟨h.1.1.le,h.2.1.le⟩,⟨h.1.2.le,h.2.2.le⟩⟩
    exact interior_maximal cover (isOpen_Ioo.prod isOpen_Ioo) ⟨x,by
      change A.y < A.y+p.2.val ∧ A.y+p.2.val < A.y+1
      constructor <;> linarith [hp.2.2.1,hp.2.2.2]⟩

private def reflect : Square ≃ₜ Square :=
  (Homeomorph.refl I).prodCongr unitInterval.symmHomeomorph

private theorem reflect_inside (p : Square) (h : Inside p) : Inside (reflect p) := by
  refine ⟨h.1,h.2.1,?_,?_⟩
  · change 0<1-p.2.val; linarith [h.2.2.2]
  · change 1-p.2.val<1; linarith [h.2.2.1]

/-- Affine parametrization of a prescribed portal in physical coordinates. -/
private theorem portal {L R l r : ℝ} (w : L<R) (hl : l∈Icc L R) (hr : r∈Icc L R) (h : l<r) :
    ∃ H : Square ≃ₜ Square, (∀ s : I, H (s,0)=(s,0)) ∧
      (∀ s : I, mix L R (H (s,1)).1=mix l r s ∧ (H (s,1)).2=1) ∧ ∀ p, Inside p → Inside (H p) := by
  let a := param w l hl
  let b := param w r hr
  have lt : a<b := (div_lt_div_iff_of_pos_right (sub_pos.mpr w)).2 (by linarith)
  refine ⟨chart a b lt,bottom a b lt,fun s => ⟨?_,(top a b lt s).2⟩,chart_inside a b lt⟩
  rw [(top a b lt s).1]
  have l₁ := eval_param w l hl
  have r₁ := eval_param w r hr
  change mix L R a=l at l₁; change mix L R b=r at r₁
  calc mix L R (mix a b s) = mix (mix L R a) (mix L R b) s := by unfold mix; ring
       _ = mix l r s := by rw [l₁,r₁]

private def lowerHalf (y : I) : I := ⟨min (2*y.val) 1,le_min (by linarith [y.property.1]) zero_le_one,min_le_right _ _⟩
private def upperHalf (y : I) : I := ⟨max (2*y.val-1) 0,le_max_right _ _,max_le (by linarith [y.property.2]) zero_le_one⟩

private def paste {Y : Type*} [TopologicalSpace Y] (F G : C(Square,Y)) (matchEdge : ∀ s : I, F (s,1)=G (s,0)) :
    C(Square,Y) where
  toFun p := if p.2.val≤1/2 then F (p.1,lowerHalf p.2) else G (p.1,upperHalf p.2)
  continuous_toFun := by
    apply Continuous.if_le
    · exact F.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _))
    · exact G.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _))
    · fun_prop
    · exact continuous_const
    · intro p hp
      have l : lowerHalf p.2=1 := Subtype.ext (by change min (2*p.2.val) 1=1; rw [hp]; norm_num)
      have u : upperHalf p.2=0 := Subtype.ext (by change max (2*p.2.val-1) 0=0; rw [hp]; norm_num)
      rw [l,u,matchEdge]

private theorem paste_range {Y : Type*} [TopologicalSpace Y] (F G : C(Square,Y)) (h : ∀ s : I, F (s,1)=G (s,0)) :
    range (paste F G h)=range F ∪ range G := by
  ext z; constructor
  · rintro ⟨p,rfl⟩; change (if _ then _ else _)∈_
    split_ifs <;> first | exact Or.inl (mem_range_self _) | exact Or.inr (mem_range_self _)
  · rintro (⟨⟨s,t⟩,rfl⟩|⟨⟨s,t⟩,rfl⟩)
    · let y : I := ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
      refine ⟨(s,y),?_⟩
      change (if y.val≤_ then _ else _)=_; rw [ite_eq_left (show y.val≤1/2 by dsimp [y]; linarith [t.property.2])]
      have ht : lowerHalf y=t := Subtype.ext (by change min (2*(t.val/2)) 1=t.val; rw [show 2*(t.val/2)=t.val by ring,min_eq_left t.property.2])
      rw [ht]
    · by_cases zero : t=0
      · subst t; refine ⟨(s,⟨1/2,by constructor <;> norm_num⟩),?_⟩
        change (if (1/2:ℝ)≤1/2 then _ else _)=_; rw [ite_eq_left le_rfl]
        have ht : lowerHalf ⟨1/2,by constructor <;> norm_num⟩=1 := Subtype.ext (by norm_num [lowerHalf])
        rw [ht,h]
      · have pos : 0<t.val := lt_of_le_of_ne t.property.1 (fun eq => zero (Subtype.ext eq.symm))
        let y : I := ⟨(t.val+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
        refine ⟨(s,y),?_⟩
        change (if y.val≤_ then _ else _)=_; rw [ite_eq_right (show ¬y.val≤1/2 by dsimp [y]; linarith)]
        have ht : upperHalf y=t := Subtype.ext (by change max (2*((t.val+1)/2)-1) 0=t.val; rw [show 2*((t.val+1)/2)-1=t.val by ring,max_eq_left pos.le])
        rw [ht]

private theorem paste_injective {Y : Type*} [TopologicalSpace Y] (F G : C(Square,Y)) (h : ∀ s : I, F (s,1)=G (s,0))
    (fi : Function.Injective F) (gi : Function.Injective G) (seam : ∀ p q, F p=G q → q.2=0) :
    Function.Injective (paste F G h) := by
  rintro ⟨s,y⟩ ⟨t,z⟩ eq
  change (if y.val≤_ then _ else _)=(if z.val≤_ then _ else _) at eq
  split_ifs at eq with hy hz hz
  · have same := fi eq
    have yy := congrArg (fun p : Square => p.2.val) same
    change min (2*y.val) 1=min (2*z.val) 1 at yy
    rw [min_eq_left (by linarith),min_eq_left (by linarith)] at yy
    have st : s=t := congrArg (fun p : Square => p.1) same
    exact Prod.ext st (Subtype.ext (by linarith))
  · have q := congrArg Subtype.val (seam _ _ eq)
    change max (2*z.val-1) 0=0 at q
    rw [max_eq_left (by linarith)] at q; exfalso; linarith
  · have p := congrArg Subtype.val (seam _ _ eq.symm)
    change max (2*y.val-1) 0=0 at p
    rw [max_eq_left (by linarith)] at p; exfalso; linarith
  · have same := gi eq
    have yy := congrArg (fun p : Square => p.2.val) same
    change max (2*y.val-1) 0=max (2*z.val-1) 0 at yy
    rw [max_eq_left (by linarith),max_eq_left (by linarith)] at yy
    have st : s=t := congrArg (fun p : Square => p.1) same
    exact Prod.ext st (Subtype.ext (by linarith))

private def extend {U : Set Plane} {A : Row} (P : Panel U A) (B : Row) (above : A.y+1=B.y)
    (nonempty : max A.l B.l<min A.r B.r) : Panel (U ∪ B.rect) B := by
  classical
  let l := max A.l B.l
  let r := min A.r B.r
  have a₁ : l∈Icc A.l A.r := ⟨le_max_left _ _,nonempty.le.trans (min_le_left _ _)⟩
  have a₂ : r∈Icc A.l A.r := ⟨(le_max_left _ _).trans nonempty.le,min_le_left _ _⟩
  have b₁ : l∈Icc B.l B.r := ⟨le_max_right _ _,nonempty.le.trans (min_le_right _ _)⟩
  have b₂ : r∈Icc B.l B.r := ⟨(le_max_right _ _).trans nonempty.le,min_le_right _ _⟩
  let HA := (portal A.width a₁ a₂ nonempty).choose
  let HB := (portal B.width b₁ b₂ nonempty).choose
  have atA := (portal A.width a₁ a₂ nonempty).choose_spec.2.1
  have atB := (portal B.width b₁ b₂ nonempty).choose_spec.2.1
  have innerA := (portal A.width a₁ a₂ nonempty).choose_spec.2.2
  have innerB := (portal B.width b₁ b₂ nonempty).choose_spec.2.2
  have bottomB := (portal B.width b₁ b₂ nonempty).choose_spec.1
  let F := P.map.comp (HA : C(Square,Square))
  let flipB := reflect.trans (HB.trans reflect)
  let G := (rectangle B).map.comp (flipB : C(Square,Square))
  have ftop (s : I) : F (s,1)=(mix l r s,B.y) := by
    have eq : HA (s,1)=((HA (s,1)).1,1) := Prod.ext rfl (atA s).2
    change P.map (HA (s,1))=_; rw [eq,P.top]; exact Prod.ext (atA s).1 above
  have gbottom (s : I) : G (s,0)=(mix l r s,B.y) := by
    have e : unitInterval.symm 0=1 := by simp
    change (mix B.l B.r (HB (s,unitInterval.symm 0)).1,B.y+(unitInterval.symm (HB (s,unitInterval.symm 0)).2).val)=_
    rw [e,(atB s).1,(atB s).2]; simp
  have gtop (s : I) : G (s,1)=B.edge s := by
    change (mix B.l B.r (HB (s,unitInterval.symm 1)).1,B.y+(unitInterval.symm (HB (s,unitInterval.symm 1)).2).val)=_
    rw [unitInterval.symm_one,(show HB (s,0)=(s,0) from bottomB s)]
    simp [Row.edge]
  have fr : range F=U := by change range (P.map ∘ HA)=U; rw [HA.surjective.range_comp,P.image]
  have gr : range G=B.rect := by change range ((rectangle B).map ∘ flipB)=B.rect; rw [flipB.surjective.range_comp,(rectangle B).image]
  have seam (p q : Square) (eq : F p=G q) : q.2=0 := by
    have hu : F p∈U := fr ▸ mem_range_self p
    have hv : F p∈B.rect := eq.symm ▸ (gr ▸ mem_range_self q)
    have y : (F p).2=B.y := le_antisymm ((P.below _ hu).trans_eq above) hv.1.2
    have ha := P.crest _ hu (y.trans above.symm)
    let x := (F p).1
    have hx : x∈Icc l r := ⟨max_le ha.1 hv.1.1,le_min ha.2 hv.2.1⟩
    let t := param nonempty x hx
    have atSeam : G (t,0)=F p := (gbottom t).trans (Prod.ext (eval_param nonempty x hx) y.symm)
    exact (congrArg Prod.snd (((rectangle B).inj.comp flipB.injective) (atSeam.trans eq))).symm
  let matchEdge (s : I) := (ftop s).trans (gbottom s).symm
  refine ⟨paste F G matchEdge,paste_injective F G matchEdge (P.inj.comp HA.injective)
    ((rectangle B).inj.comp flipB.injective) seam,by rw [paste_range,fr,gr],?_,?_,?_,subset_union_right,?_⟩
  · intro s
    change (if (1:ℝ)≤1/2 then _ else _)=_
    rw [ite_eq_right (by norm_num : ¬(1:ℝ)≤1/2)]
    have hi : upperHalf 1=1 := Subtype.ext (by norm_num [upperHalf])
    rw [hi,gtop]
  · rintro p (p₁|p₂)
    · linarith [P.below p p₁]
    · exact p₂.2.2
  · rintro p (p₁|p₂) y
    · exfalso; linarith [P.below p p₁]
    · exact ⟨p₂.1.1,p₂.2.1⟩
  · rintro ⟨x,y⟩ hp
    change (if y.val≤1/2 then F (x,lowerHalf y) else G (x,upperHalf y))∈_
    rcases lt_trichotomy y.val (1/2) with lower|mid|upper
    · rw [ite_eq_left lower.le]
      have inner : Inside (x,lowerHalf y) := by
        refine ⟨hp.1,hp.2.1,?_,?_⟩ <;> simp only [lowerHalf,min_eq_left (show 2*y.val≤1 by linarith)] <;> linarith [hp.2.2.1]
      exact interior_mono subset_union_left (P.inside _ (innerA _ inner))
    · rw [ite_eq_left mid.le]
      have one : lowerHalf y=1 := Subtype.ext (by change min (2*y.val) 1=1; rw [mid]; norm_num)
      rw [one,ftop]
      have xinter := mix_strict nonempty x hp.1 hp.2.1
      have covers : Ioo l r ×ˢ Ioo A.y (B.y+1) ⊆ U ∪ B.rect := by
        intro q hq
        by_cases low : q.2≤B.y
        · apply Or.inl; apply P.lastRow
          exact ⟨⟨(le_max_left _ _).trans hq.1.1.le,hq.2.1.le⟩,⟨hq.1.2.le.trans (min_le_left _ _),above ▸ low⟩⟩
        · exact Or.inr ⟨⟨(le_max_right _ _).trans hq.1.1.le,le_of_not_ge low⟩,
            ⟨hq.1.2.le.trans (min_le_right _ _),hq.2.2.le⟩⟩
      exact interior_maximal covers (isOpen_Ioo.prod isOpen_Ioo) ⟨xinter,by dsimp; constructor <;> linarith⟩
    · rw [ite_eq_right upper.not_ge]
      have inner : Inside (x,upperHalf y) := by
        refine ⟨hp.1,hp.2.1,?_,?_⟩ <;> simp only [upperHalf,max_eq_left (show 0≤2*y.val-1 by linarith)] <;> linarith [hp.2.2.2]
      exact interior_mono subset_union_right ((rectangle B).inside _ (reflect_inside _ (innerB _ (reflect_inside _ inner))))

/-- Glue any positive finite stack of rows. The resulting closed square maps
bijectively onto their union with an affine parametrization of its top edge. -/
theorem closed_stack (A : ℕ → Row) (n : ℕ) (step : ∀ j<n, (A j).y+1=(A (j+1)).y)
    (overlap : ∀ j<n, max (A j).l (A (j+1)).l<min (A j).r (A (j+1)).r) :
    Nonempty (Panel (⋃ j : Fin (n+1), (A j.val).rect) (A n)) := by
  induction n with
  | zero =>
    have eq : (⋃ j : Fin (0+1), (A j.val).rect)=(A 0).rect := by
      ext p; simp only [mem_iUnion]; exact ⟨fun ⟨j,h⟩ => (show j.val=0 by omega) ▸ h,fun h => ⟨0,h⟩⟩
    rw [eq]; exact ⟨rectangle _⟩
  | succ n ih =>
    obtain ⟨P⟩ := ih (fun j hj => step j (by omega)) (fun j hj => overlap j (by omega))
    have E := extend P _ (step n (by omega)) (overlap n (by omega))
    have eq : (⋃ j : Fin (n+2), (A j.val).rect)=(⋃ j : Fin (n+1), (A j.val).rect) ∪ (A (n+1)).rect := by
      ext p; simp only [mem_iUnion,mem_union]; constructor
      · rintro ⟨j,h⟩; by_cases last : j.val=n+1
        · exact Or.inr (last ▸ h)
        · exact Or.inl ⟨⟨j.val,by omega⟩,h⟩
      · rintro (⟨j,h⟩|h)
        · exact ⟨j.castSucc,h⟩
        · exact ⟨Fin.last _,h⟩
    rw [eq]; exact ⟨E⟩

end
end Toroidal.ClosedRowStack
