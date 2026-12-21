/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.HalfResults

/-! The rear envelope subdivides a compact convex source into closed
convex domains. On each domain the camera takes segments onto segments
after a fractional change of parameter. Tied domains are counted by
the same inclusion-exclusion in the source and in the image. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Rays Sweep Sewn.Film

namespace Perspective
variable {w : Web} {V : View w} {S T : Piece}

theorem weighted {f : XYZ → ℝ} (h : Tri.Linear f) (x y : XYZ) (t : ℝ) :
    f (mix x y t) = Sewn.Film.weight (f x) (f y) t := by
  simpa only [mix,Tri.bary,zero_smul,zero_mul,add_zero,Sewn.Film.weight] using
    h x y y (1-t) t 0 (by ring)

theorem lower (V : View w) (x : XYZ) : 0 ≤ V.floor x := by
  unfold View.floor
  induction V.rear with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans (le_max_right _ _)

theorem convex (V : View w) (x y : XYZ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    V.floor (mix x y t) ≤ Sewn.Film.weight (V.floor x) (V.floor y) t := by
  have u := sub_nonneg.mpr ht.2
  apply envelope_le (add_nonneg (mul_nonneg u (lower V x)) (mul_nonneg ht.1 (lower V y)))
  intro q hq
  rw [View.score_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left (score_le hq _) u)
    (mul_le_mul_of_nonneg_left (score_le hq _) ht.1)

/-- Restricting a domain to a smaller block preserves its active plane. -/
def Domain (V : View w) (S : Piece) :=
  Block S ∧ ∃ f, Tri.Linear f ∧ ∀ x ∈ S, V.floor x = f x

theorem domain (B : Block S) {f : XYZ → ℝ} (c : Continuous f) (l : Tri.Linear f)
    (b : ∀ x, f x ≤ V.floor x) : Domain V (S ∩ {x | V.floor x = f x}) := by
  refine ⟨⟨B.1.inter_right (isClosed_eq (envelope_cont V.rear) c),?_⟩,f,l,fun _ h => h.2⟩
  rintro x ⟨hx,h⟩ y ⟨hy,k⟩ t ht
  refine ⟨B.2 _ hx _ hy _ ht,le_antisymm ?_ (b _)⟩
  change V.floor x = f x at h
  change V.floor y = f y at k
  change V.floor (mix x y t) ≤ f (mix x y t)
  rw [weighted l,← h,← k]
  exact convex V _ _ ht

theorem domains (V : View w) (B : Block S) : Pieces (Domain V) S := by
  have aux (l : List Plane) (sub : l ⊆ V.rear) :
      Pieces (Domain V) (S ∩ {x | V.floor x = envelope l x}) := by
    induction l with
    | nil => exact Pieces.single (domain B continuous_const (Tri.const 0) (lower V))
    | cons q l ih =>
      have h : q ∈ V.rear := sub List.mem_cons_self
      have k : l ⊆ V.rear := fun _ a => sub (List.mem_cons_of_mem _ a)
      have e : {x | V.floor x = envelope (q::l) x} =
          {x | V.floor x = score q x} ∪ {x | V.floor x = envelope l x} := by
        ext x
        have a : score q x ≤ V.floor x := score_le h x
        have b : envelope l x ≤ V.floor x :=
          envelope_le (lower V x) fun p hp => score_le (k hp) x
        simp only [mem_ofPred_eq,mem_union,envelope]
        rcases le_total (score q x) (envelope l x) with t|t
        · rw [max_eq_right t]
          exact ⟨Or.inr,fun z => z.elim (fun r => le_antisymm (r.le.trans t) b) id⟩
        · rw [max_eq_left t]
          exact ⟨Or.inl,fun z => z.elim id (fun r => le_antisymm (r.le.trans t) a)⟩
      have c : Continuous (score q) := by
        change Continuous fun x => score q x
        by_cases u : 0 < q.k
        · simp only [score,u,ite_true,proj]
          fun_prop
        · simp only [score,u,ite_false]
          exact continuous_const
      rw [e,inter_union_distrib_left]
      exact .cons (domain B c (Tri.ratings q) (score_le h)) (ih k)
  have d := aux V.rear (fun _ h => h)
  rwa [show {x | V.floor x = envelope V.rear x} = univ from
    eq_univ_of_forall (fun _ => rfl),inter_univ] at d

theorem Domain.image (d : Domain V S) (pos : ∀ x ∈ S, 0 < V.gap x) :
    Block (V.project '' S) := by
  obtain ⟨B,f,l,m⟩ := d
  have c : ContinuousOn V.project S :=
    continuousOn_iff_continuous_domRestrict.mpr
      (V.cont continuous_subtype_val fun x => pos _ x.property)
  refine ⟨B.1.image_of_continuousOn c,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ u hu
  have a := pos x hx
  have b := pos y hy
  let t := ratio (V.gap y) (V.gap x) u
  have ht : t ∈ Icc (0:ℝ) 1 := Ratio.range b a hu.1 hu.2
  have z : mix x y t ∈ S := B.2 _ hx _ hy _ ht
  refine ⟨_,z,?_⟩
  have recov : ratio (V.gap x) (V.gap y) t = u := Ratio.recover a b hu.1 hu.2
  have frac {g : XYZ → ℝ} (lin : Tri.Linear g) :
      g (mix x y t) / V.gap (mix x y t) =
        Sewn.Film.weight (g x / V.gap x) (g y / V.gap y) u := by
    rw [weighted lin,weighted V.horizontal.2.2,Ratio.scale a b ht.1 ht.2,recov]
  rw [View.project,View.project,View.project,m _ z,m _ hx,m _ hy]
  exact Prod.ext (frac V.horizontal.1)
    (Prod.ext (frac V.horizontal.2.1) (frac (Tri.linear_sub l (Tri.const 64))))

def Paired (V : View w) (S : Piece) :=
  Covered (V.project '' S) ∧ ∃ z, Measure 3 (char S) z ∧ Measure 3 (char (V.project '' S)) z

theorem Paired.nil (V : View w) : Paired V ∅ := by
  rw [Paired,image_empty]
  exact ⟨.nil,0,blank _,blank _⟩

theorem Paired.one (d : Domain V S) (pos : ∀ x ∈ S, 0 < V.gap x) : Paired V S := by
  rcases S.eq_empty_or_nonempty with rfl|n
  · exact .nil _
  have k := d.image pos
  exact ⟨Pieces.single k,1,solid d.1.1 d.1.2 n,solid k.1 k.2 (n.image _)⟩

theorem Paired.join (pos : ∀ x ∈ S ∪ T, 0 < V.gap x)
    (a : Paired V S) (b : Paired V T) (c : Paired V (S ∩ T)) : Paired V (S ∪ T) := by
  have inj : InjOn V.project (S ∪ T) := fun x hx y hy => V.faithful (pos x hx) (pos y hy)
  obtain ⟨i,_,p,q⟩ := a
  obtain ⟨j,_,r,s⟩ := b
  obtain ⟨_,_,t,u⟩ := c
  rw [inj.image_inter subset_union_left subset_union_right] at u
  rw [Paired,image_union]
  exact ⟨i.join j,_,p.union r t,q.union s u⟩

theorem slice (d : Pieces (Domain V) S) (pos : ∀ x ∈ S, 0 < V.gap x)
    (k : Straight T) (l : IsClosed T) : Paired V (S ∩ T) := by
  induction d generalizing T with
  | nil => rw [empty_inter]; exact .nil _
  | @cons A B p _ ih =>
    rw [union_inter_distrib_right]
    have a : ∀ x ∈ B, 0 < V.gap x := fun x h => pos x (.inr h)
    have t : Domain V (A ∩ T) := by
      obtain ⟨r,f,e,q⟩ := p
      exact ⟨⟨r.1.inter_right l,r.2.inter k⟩,f,e,fun x hx => q x hx.1⟩
    refine Paired.join ?_ (.one t fun x h => pos x (.inl h.1)) (ih a k l) ?_
    · rintro x (h|h)
      · exact pos x (.inl h.1)
      · exact pos x (.inr h.1)
    · rw [show (A ∩ T) ∩ (B ∩ T) = B ∩ (A ∩ T) by ext; simp; tauto]
      exact ih a t.1.2 t.1.1.isClosed

end Perspective

theorem perspective_count {w : Web} (V : View w) {S : Piece} (B : Sweep.Block S)
    (n : S.Nonempty) (pos : ∀ x ∈ S, 0 < V.gap x) :
    Sweep.Covered (V.project '' S) ∧ Sweep.Measure 3 (Sweep.char (V.project '' S)) 1 := by
  have h := Perspective.slice (Perspective.domains V B) pos
    (T := univ) (fun _ _ _ _ _ _ => trivial) isClosed_univ
  rw [inter_univ] at h
  obtain ⟨i,_,p,q⟩ := h
  exact ⟨i,p.unique (solid B.1 B.2 n) ▸ q⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
