/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialBoundaryMap

/-! Split triangles and segments at the branch planes of the chart,
then use the projective triangle lemma on each piece. -/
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
variable {f g : Space → ℝ} {P Q : Set Space → Prop}

/-- Subdivide a set along an affine plane and assemble the conclusions. -/
def Splits (P Q : Set Space → Prop) :=
  ∀ S, P S → ∀ f, Linear f →
    (∀ T, T ⊆ S → P T → FixedSign f T → Q T) → Q S

inductive Branch : (Space → ℝ) → Prop
  | lin {f : Space → ℝ} : Linear f → Branch f
  | sub {f g : Space → ℝ} : Branch f → Branch g → Branch (fun x => f x - g x)
  | high {f g : Space → ℝ} : Branch f → Branch g → Branch (fun x => max (f x) (g x))

namespace Branch

theorem constant (k : ℝ) : Branch (fun _ => k) := .lin (const k)

theorem minus (b : Branch f) : Branch (fun x => -f x) := by
  simpa only [zero_sub] using (constant 0).sub b

theorem add (a : Branch f) (b : Branch g) : Branch (fun x => f x + g x) := by
  simpa only [sub_neg_eq_add] using a.sub b.minus

theorem absolute (a : Branch f) : Branch (fun x => |f x|) := by
  simpa only [abs_eq_max_neg] using a.high a.minus

theorem localize (b : Branch f) (K : Splits P Q) (p : P S)
    (k : ∀ T, T ⊆ S → P T → ∀ g, Linear g → EqOn f g T → Q T) : Q S := by
  induction b generalizing S with
  | lin h => exact k _ Subset.rfl p _ h (fun _ _ => rfl)
  | sub _ _ i j =>
    apply i p
    intro U s u a m e
    apply j u
    intro V t v b n d
    exact k V (t.trans s) v _ (linear_sub m n) (fun x h => congrArg₂ (· - ·) (e (t h)) (d h))
  | high _ _ i j =>
    apply i p
    intro U s u a m e
    apply j u
    intro V t v b n d
    apply K _ v _ (linear_sub m n)
    intro W z w h
    rcases h with l|l
    · refine k W (z.trans (t.trans s)) w a m (fun x hx => ?_)
      dsimp
      rw [e (t (z hx)),d (z hx),max_eq_left (sub_nonneg.mp (l x hx))]
    · refine k W (z.trans (t.trans s)) w b n (fun x hx => ?_)
      dsimp
      rw [e (t (z hx)),d (z hx),max_eq_right (sub_nonpos.mp (l x hx))]

end Branch

private theorem fst : Linear (fun x => x.1) := by
  intro a b c r s t e
  simp [bary]

private theorem snd : Linear (fun x => x.2.1) := by
  intro a b c r s t e
  simp [bary]

private theorem thd : Linear (fun x => x.2.2) := by
  intro a b c r s t e
  simp [bary]

namespace Camera
variable (C : Camera r)

theorem horizontal : Linear C.u ∧ Linear C.v :=
  ⟨linear_sub fst (const C.a),linear_sub snd (const C.b)⟩

theorem branches : Branch C.D ∧ Branch C.F := by
  have b : Branch C.d :=
    (Branch.lin C.horizontal.1).absolute.add (Branch.lin C.horizontal.2).absolute
  have c : Branch C.cap := ((Branch.constant (2*C.δ)).sub b).high (.constant 0)
  have d : Branch size := ((Branch.lin fst).absolute.add
    (Branch.lin snd).absolute).add (Branch.lin thd).absolute
  have a := ((((Branch.constant r).sub (.lin fst)).sub (.lin snd)).sub (.lin thd)).add b
  exact ⟨(a.add c).sub (.constant _),((Branch.constant r).sub d).add c⟩

theorem charts (K : Splits P Q) (p : P S) (s : S ⊆ solid r)
    (k : ∀ T, T ⊆ S → P T → ∀ h d, Linear h → Linear d →
      (∀ x ∈ T, 0 < d x) → EqOn C.map (frac C.u C.v h d) T → Q T) : Q S := by
  apply C.branches.1.localize K p
  intro U u a d m e
  apply C.branches.2.localize K a
  intro T t b f n z
  have h : Linear (fun x => 3 * d x) := by
    intro x y z a b c eq
    dsimp
    rw [m x y z a b c eq]
    ring
  refine k T (t.trans u) b _ d (linear_sub h n) m ?_ ?_
  · intro x hx
    rw [← e (t hx)]
    exact C.positive (s (u (t hx)))
  · intro x hx
    have den := C.positive (s (u (t hx)))
    simp only [map,frac,← e (t hx),← z hx,sub_div,mul_div_cancel_right₀ _ den.ne']

theorem poly (p : PL.Polyhedral S) (s : S ⊆ solid r) : PL.Polyhedral (C.map '' S) := by
  let P := fun S : Set Space => ∃ a b c, S = page a b c
  let Q := fun S : Set Space => PL.Polyhedral (C.map '' S)
  have K : Splits P Q := by
    rintro _ ⟨a,b,c,rfl⟩ f h g
    exact subdivision h (fun x y z t => g _ t ⟨x,y,z,rfl⟩)
  apply all_pages p
  intro a b c t
  apply C.charts K ⟨a,b,c,rfl⟩ (t.trans s)
  rintro _ _ ⟨x,y,z,rfl⟩ h d l m pos eq
  change PL.Polyhedral _
  rw [eq.image_eq,Spherical.Fixed.Tri.triangle C.horizontal.1 C.horizontal.2 l m pos]
  exact Spherical.Fixed.Tri.flat _ _ _

end Camera
private theorem reverse (x y : Space) (t : ℝ) : ray x y t = ray y x (1-t) := by
  rw [ray,ray,sub_sub_cancel,add_comm]

private theorem backwards (x y : Space) : Between x y ⊆ Between y x := by
  rintro _ ⟨t,⟨lo,hi⟩,rfl⟩
  exact ⟨1-t,⟨by linarith,by linarith⟩,(reverse x y t).symm⟩

private theorem first_half (x y : Space) {t : ℝ} (lo : 0 < t) (hi : t < 1) :
    Between x (ray x y t) ⊆ Between x y := by
  rintro _ ⟨s,⟨a,b⟩,rfl⟩
  exact ⟨s*t,⟨mul_nonneg a lo.le,(mul_le_of_le_one_left lo.le b).trans hi.le⟩,
    (PL.Cone.ray_ray _ _ _ _).symm⟩

private theorem split_between (x y : Space) {t : ℝ} (lo : 0 < t) (hi : t < 1) :
    Between x y = Between x (ray x y t) ∪ Between y (ray x y t) := by
  refine Subset.antisymm ?_ (union_subset (first_half _ _ lo hi) ?_)
  · rintro _ ⟨s,⟨a,b⟩,rfl⟩
    rcases le_total s t with l|l
    · exact Or.inl ⟨s/t,⟨div_nonneg a lo.le,(div_le_one lo).mpr l⟩,
        by rw [PL.Cone.ray_ray,div_mul_cancel₀ _ lo.ne']⟩
    · rw [reverse x y t,reverse x y s]
      exact Or.inr ⟨(1-s)/(1-t),⟨div_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr hi.le),
        (div_le_one (sub_pos.mpr hi)).mpr (by linarith)⟩,
        by rw [PL.Cone.ray_ray,div_mul_cancel₀ _ (sub_pos.mpr hi).ne']⟩
  · rw [reverse x y t]
    exact (first_half y x (sub_pos.mpr hi) (by linarith)).trans (backwards y x)

private theorem as_page (x y : Space) : Between x y = page x y y :=
  (Spherical.Fixed.Tri.edge x y).symm

private def Segment (S : Set Space) := ∃ a b, S = Between a b

private theorem plane_cut (merge : ∀ S T, Q S → Q T → Q (S ∪ T))
    (h : Linear f) (a : 0 < f x) (b : f y < 0)
    (k : ∀ T, T ⊆ Between x y → Segment T → FixedSign f T → Q T) : Q (Between x y) := by
  obtain ⟨t,l,u,e⟩ := zero_at h a b
  have z : f (ray x y t) = 0 := e
  have eq := split_between x y l u
  rw [eq]
  apply merge
  · apply k _ (first_half _ _ l u) ⟨_,_,rfl⟩
    rw [as_page]
    exact Or.inl (constant_sign h a.le z.ge z.ge)
  · apply k _ (by rw [eq]; exact subset_union_right) ⟨_,_,rfl⟩
    rw [as_page]
    exact other_sign h b.le z.le z.le

private theorem cut_segments (merge : ∀ S T, Q S → Q T → Q (S ∪ T)) : Splits Segment Q := by
  rintro _ ⟨a,b,rfl⟩ f h k
  rcases le_or_gt (f a) 0 with x|x
  · rcases le_or_gt (f b) 0 with y|y
    · apply k _ Subset.rfl ⟨_,_,rfl⟩
      rw [as_page]
      exact other_sign h x y y
    · rcases x.eq_or_lt with e|e
      · apply k _ Subset.rfl ⟨_,_,rfl⟩
        rw [as_page]
        exact Or.inl (constant_sign h e.ge y.le y.le)
      · have eq := Subset.antisymm (backwards a b) (backwards b a)
        rw [eq] at k ⊢
        exact plane_cut merge h y e k
  · rcases le_or_gt 0 (f b) with y|y
    · apply k _ Subset.rfl ⟨_,_,rfl⟩
      rw [as_page]
      exact Or.inl (constant_sign h x.le y y)
    · exact plane_cut merge h x y k

theorem Camera.wires (C : Camera r) (p : Wires S) (s : S ⊆ solid r) : Wires (C.map '' S) := by
  let Q := fun S : Set Space => Wires (C.map '' S)
  have K : Splits Segment Q := by
    apply cut_segments
    intro A B a b
    unfold Q
    rw [image_union]
    exact Pieces.join a b
  induction p with
  | nil => rw [image_empty]; exact .nil
  | cons h _ ih =>
    rw [image_union]
    apply Pieces.join _ (ih (subset_union_right.trans s))
    apply C.charts K h (subset_union_left.trans s)
    rintro _ _ ⟨a,b,rfl⟩ u d l m pos eq
    unfold Q
    rw [as_page] at eq pos ⊢
    rw [eq.image_eq,Spherical.Fixed.Tri.triangle C.horizontal.1 C.horizontal.2 l m pos]
    exact Pieces.single ⟨_,_,(as_page _ _).symm⟩

theorem polygon (p : Wires S) : PL.Polygonal (xy '' S) := by
  induction p with
  | nil => rw [image_empty]; exact .empty
  | cons h _ ih =>
    obtain ⟨a,b,rfl⟩ := h
    rw [image_union,as_page]
    exact .join (polygon_edge _ _) ih

end
end JFlat.Disk.Unbounded.Shell.Boundary
