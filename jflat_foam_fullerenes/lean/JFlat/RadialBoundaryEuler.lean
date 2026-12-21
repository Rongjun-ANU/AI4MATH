/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialBoundary

/-! A branch plane cuts a convex block into two convex blocks with a
convex intersection. Count the three sets in both coordinates. -/
namespace JFlat.Disk.Unbounded.Shell.Boundary
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane xy up atLevel)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space} {r : ℝ}

open Spherical.Fixed.Tri

theorem affine_cont {f : Space → ℝ} (h : Linear f) : Continuous f := by
  have add (x y : Space) : f (x+y) = f x + f y - f 0 := by
    simpa [bary,sub_eq_add_neg] using h x y 0 1 1 (-1) (by norm_num)
  have scale (x : Space) (u : ℝ) : f (u • x) = u * f x + (1-u)*f 0 := by
    simpa [bary] using h x 0 0 u (1-u) 0 (by ring)
  have eq : f = fun x => (x.1 * f (1,0,0) + (1-x.1) * f 0) +
      (x.2.1 * f (0,1,0) + (1-x.2.1) * f 0) - f 0 +
      (x.2.2 * f (0,0,1) + (1-x.2.2) * f 0) - f 0 := by
    funext x
    have e : x = x.1 • (1,0,0) + x.2.1 • (0,1,0) + x.2.2 • (0,0,1) := by
      ext <;> simp
    conv => lhs; rw [e,add,add,scale,scale,scale]
  rw [eq]
  fun_prop

private theorem positive_block {f : Space → ℝ} (h : Linear f) (p : Block S) :
    Block (S ∩ {x | 0 ≤ f x}) := by
  refine ⟨p.1.inter_right (isClosed_le continuous_const (affine_cont h)),p.2.inter ?_⟩
  intro x hx y hy u hu
  have t := h x y y (1-u) u 0 (by ring)
  rw [bary, zero_smul, add_zero,zero_mul,add_zero] at t
  change 0 ≤ f ((1-u) • x + u • y)
  rw [t]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) hx) (mul_nonneg hu.1 hy)

private theorem segment_page (x y : Space) : page x y y = Between x y :=
  Spherical.Fixed.Tri.edge _ _

namespace Camera
variable (C : Camera r)

private theorem mapped_block {h d : Space → ℝ} (p : Block S) (s : S ⊆ solid r)
    (l : Linear h) (m : Linear d) (pos : ∀ x ∈ S, 0 < d x)
    (eq : EqOn C.map (frac C.u C.v h d) S) : Block (C.map '' S) := by
  refine ⟨p.1.image_of_continuousOn (C.cont.mono s),?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ u hu
  have ss : page x y y ⊆ S := by
    rw [segment_page]
    rintro _ ⟨t,ht,rfl⟩
    exact p.2 _ hx _ hy _ ht
  apply image_mono ss
  rw [(eq.mono ss).image_eq, Spherical.Fixed.Tri.triangle C.horizontal.1 C.horizontal.2
    l m (fun _ b => pos _ (ss b)),segment_page,eq hx,eq hy]
  exact ⟨u,hu,rfl⟩

def Preserves (S : Set Space) := Covered (C.map '' S) ∧ Sweep.euler (C.map '' S) = Sweep.euler S

private theorem merge (s : S ∪ T ⊆ solid r) (a : Covered S) (b : Covered T)
    (p : C.Preserves S) (q : C.Preserves T) (i : C.Preserves (S ∩ T)) :
    C.Preserves (S ∪ T) := by
  rw [Preserves,image_union]
  refine ⟨p.1.join q.1,?_⟩
  rw [p.1.add q.1,← C.inj.image_inter (subset_union_left.trans s) (subset_union_right.trans s),
    p.2,q.2,i.2,a.add b]

private theorem split_block : Splits Block (fun S => S ⊆ solid r → C.Preserves S) := by
  intro S p f h k s
  let A := S ∩ {x | 0 ≤ f x}
  let B := S ∩ {x | f x ≤ 0}
  have a : Block A := positive_block h p
  have b : Block B := by simpa only [neg_nonneg] using positive_block (neg h) p
  have u : A ⊆ S := inter_subset_left
  have v : B ⊆ S := inter_subset_left
  have t : A ∩ B ⊆ S := inter_subset_left.trans u
  have e : S = A ∪ B := by
    refine Subset.antisymm ?_ (union_subset u v)
    exact fun x hx => (le_total 0 (f x)).elim (fun w => .inl ⟨hx,w⟩) (fun w => .inr ⟨hx,w⟩)
  rw [e]
  exact C.merge (e ▸ s) (.single a) (.single b)
    (k _ u a (.inl (fun _ hx => hx.2)) (u.trans s))
    (k _ v b (.inr (fun _ hx => hx.2)) (v.trans s))
    (k _ t (a.inter b) (.inl (fun _ hx => hx.1.2)) (t.trans s))

theorem block (p : Block S) (s : S ⊆ solid r) : C.Preserves S := by
  refine C.charts C.split_block p s ?_ s
  intro T _ b h d l m pos eq t
  have a := C.mapped_block b t l m pos eq
  refine ⟨.single a,?_⟩
  rcases T.eq_empty_or_nonempty with e|n
  · rw [e,image_empty]
  · rw [read (Sweep.solid a.1 a.2 (n.image _)), read (Sweep.solid b.1 b.2 n)]

private theorem clip (p : Covered S) (s : S ⊆ solid r) (u : Straight T) (l : IsClosed T) :
    C.Preserves (S ∩ T) := by
  induction p generalizing T with
  | nil => rw [empty_inter,Preserves,image_empty]; exact ⟨.nil,rfl⟩
  | @cons A B a b ih =>
    have m : B ⊆ solid r := subset_union_right.trans s
    have t : A ∩ T ⊆ solid r := inter_subset_left.trans (subset_union_left.trans s)
    have z : Block (A ∩ T) := ⟨a.1.inter_right l,a.2.inter u⟩
    rw [union_inter_distrib_right]
    apply C.merge (union_subset t (inter_subset_left.trans m)) (.single z)
      (b.restrict fun _ g => ⟨g.1.inter_right l,g.2.inter u⟩) (C.block z t) (ih m u l)
    rw [show (A ∩ T) ∩ (B ∩ T) = B ∩ (A ∩ T) by ext; simp; tauto]
    exact ih m z.2 z.1.isClosed

theorem preserve (p : Covered S) (s : S ⊆ solid r) : C.Preserves S := by
  have q := C.clip p s (T := univ) (fun _ _ _ _ _ _ => trivial) isClosed_univ
  rwa [inter_univ] at q

theorem collar_euler (p : Covered S) (s : S ⊆ solid r) :
    Covered (C.collared S) ∧ Sweep.euler (C.collared S) = Sweep.euler S := by
  have a := C.preserve p s
  have b := Extension.preserve a.1 (C.below s)
  exact ⟨b.1,b.2.trans a.2⟩

end Camera

variable {R : Sketch} {p : Path} {A : Tape} {w : Web} {b : Bool}
  {I : Ink} {C : Camera (radius p)}

open Spherical.Fixed (Components)
variable {c : Paint} {k : ℕ} {Z : Set Space}

theorem section_count (D : Realization w b p R A)
    (H : C.Fits (region A all) (rim R p all))
    (t : Exhaust.Tait w (hue c)) (h : Passes p (hue c)) (hk : k < 3) :
    C.Fits (sectionSet A c k) (rim R p (retain c k)) ∧
    Measure 3 (char (C.collared (sectionSet A c k))) (Disk.euler p c k) := by
  obtain ⟨q,e,_⟩ := D.layers.sections c
    (fun z m => ⟨h z m,(D.path.propagate t h z m).2⟩) k hk
  have u := prepare D H.clear q e
  have j := C.collar_euler (covered u.flat) u.inside
  have l := j.2.trans (read (D.layers.integral D.path t h hk).2)
  exact ⟨u,l ▸ j.1.count⟩

theorem colored_half (D : Realization w b p R A) :
    ∃ C : Camera (radius p), C.Fits (region A all) (rim R p all) ∧
      PL.Polyhedral (C.collared (region A all)) ∧
      Sweep.euler (C.collared (region A all)) = Sweep.euler (region A all) ∧
      ∀ c, Exhaust.Tait w (hue c) → Passes p (hue c) → ∀ k < 3,
        PL.Polyhedral (C.collared (sectionSet A c k)) ∧
        (∀ t ∈ Icc (3:ℝ) 4, ∀ u, atLevel u t ∈ C.collared (sectionSet A c k) ↔
          u ∈ C.diagram (rim R p (retain c k))) ∧
        Measure 3 (char (C.collared (sectionSet A c k))) (Disk.euler p c k) := by
  obtain ⟨C,H⟩ := transfer D
  refine ⟨C,H,H.poly,(C.collar_euler (covered H.flat) H.inside).2,?_⟩
  intro c t h k hk
  obtain ⟨a,m⟩ := section_count D H t h hk
  exact ⟨a.poly,fun _ g _ => a.product g.1 g.2,m⟩

theorem collared_degree (D : Realization w b p R A) (W : Seams w p R A Z)
    (H : C.Fits (region A all) (rim R p all))
    (t : Exhaust.Tait w (hue c)) (h : Passes p (hue c)) (ds : List ℕ) :
    (Word.mk p ds).deg = 2 * (ds.sum : ℤ) - 2 * Sweep.euler (C.collared (region A all)) -
      Sweep.euler (C.collared Z) := by
  rw [(C.collar_euler (covered H.flat) H.inside).2,
    (C.collar_euler (covered W.wires.poly) ((D.inside W).trans H.inside)).2]
  exact D.degree W t h ds

end
end JFlat.Disk.Unbounded.Shell.Boundary
