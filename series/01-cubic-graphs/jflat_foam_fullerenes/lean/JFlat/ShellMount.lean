/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellConstruction

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Prescribed
open PL (up)
variable {u v : PL.Plane} {α₀ : ℝ} {K₀ : Set PL.Plane}

/-- The inverse projection is needed only on a small planar square.
The final affine map puts every point back in the given coordinates. -/
def lens : Camera 1 where
  a := 1/4
  b := 1/4
  δ := 1/16
  ha := by norm_num
  hb := by norm_num
  pos := by norm_num
  gap := by norm_num

def sq (u : PL.Plane) := u.1 ∈ Icc (-13/16 : ℝ) (-11/16) ∧ u.2 ∈ Icc (-13/16 : ℝ) (-11/16)

def depth (u : PL.Plane) := -1-u.1-u.2
def factor (u : PL.Plane) := (1/16) / depth u

def mount (u : PL.Plane) : Space :=
  (1/4+u.1*factor u,1/4+u.2*factor u,1/2-u.1*factor u-u.2*factor u)

theorem positive (h : sq u) : 3/8 ≤ depth u ∧ depth u ≤ 5/8 := by
  unfold depth
  rcases h with ⟨⟨a,b⟩,c,d⟩
  constructor <;> linarith

theorem factor_range (h : sq u) : 1/10 ≤ factor u ∧ factor u ≤ 1/6 := by
  obtain ⟨l,r⟩ := positive h
  have j : 0 < depth u := by linarith
  rw [factor,le_div_iff₀ j,div_le_iff₀ j]
  constructor <;> linarith

theorem mount_size (h : sq u) : size (mount u) = 1 := by
  obtain ⟨l,r⟩ := factor_range h
  rcases h with ⟨⟨a,b⟩,c,d⟩
  simp only [size,mount]
  rw [abs_of_nonneg (by nlinarith : 0 ≤ 1/4+u.1*factor u),
    abs_of_nonneg (by nlinarith : 0 ≤ 1/4+u.2*factor u),abs_of_nonneg (by nlinarith)]
  ring

theorem distance (h : sq u) : lens.d (mount u) = factor u + 1/16 := by
  obtain ⟨l,r⟩ := factor_range h
  have q : depth u ≠ 0 := by linarith [(positive h).1]
  have j : depth u * factor u = 1/16 := by rw [factor,mul_div_cancel₀ _ q]
  unfold depth at j
  rcases h with ⟨⟨a,b⟩,c,d⟩
  simp only [Camera.d,Camera.u,Camera.v,lens,mount,add_sub_cancel_left]
  rw [abs_of_nonpos (by nlinarith),abs_of_nonpos (by nlinarith)]
  linarith

theorem mount_clear (h : sq u) : 2*lens.δ ≤ lens.d (mount u) := by
  rw [distance h]
  change 2*((1:ℝ)/16) ≤ _
  linarith [(factor_range h).1]

theorem recover (h : sq u) : xy (lens.map (mount u)) = u := by
  have a : lens.cap (mount u) = 0 := max_eq_right (sub_nonpos.mpr (mount_clear h))
  have b : lens.D (mount u) = factor u := by
    rw [Camera.D,distance h,a]
    simp only [lens,mount]
    ring
  have f : factor u ≠ 0 := by linarith [(factor_range h).1]
  simp only [Camera.map,xy,b]
  simp only [Camera.u,Camera.v,mount,lens,add_sub_cancel_left,
    mul_div_cancel_right₀ _ f]

end Prescribed
end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Prescribed
open PL (up)
variable {u v : PL.Plane} {α₀ : ℝ} {K₀ : Set PL.Plane}

def small (k : ℝ) (u : PL.Plane) : PL.Plane := (u.1/k-3/4,u.2/k-3/4)
def large (k : ℝ) (u : PL.Plane) : PL.Plane := ((u.1+3/4)*k,(u.2+3/4)*k)
def put (k : ℝ) (u : PL.Plane) := mount (small k u)
def FitsBox (k : ℝ) (K : Set PL.Plane) := ∀ u ∈ K, sq (small k u)

theorem bound_box (b : IsCompact K₀) : ∃ k : ℝ, 0 < k ∧ FitsBox k K₀ := by
  obtain ⟨d,q⟩ := b.bddAbove_image
    (f:=fun p => |p.1| + |p.2|) (by fun_prop)
  let k := 16 * (|d|+1)
  have a : 0 < k := by unfold k; positivity
  refine ⟨k,a,?_⟩
  intro u m
  have v : |u.1| + |u.2| ≤ d := q (mem_image_of_mem _ m)
  have r (x : ℝ) (j : |x| ≤ d) : x/k-3/4 ∈ Icc (-13/16 : ℝ) (-11/16) := by
    obtain ⟨i,l⟩ := abs_le.mp j
    have p : -1/16 ≤ x/k := (le_div_iff₀ a).mpr (by unfold k; linarith [le_abs_self d])
    have t : x/k ≤ 1/16 := (div_le_iff₀ a).mpr (by unfold k; linarith [le_abs_self d])
    constructor <;> linarith
  exact ⟨r _ (by linarith [abs_nonneg u.2]),r _ (by linarith [abs_nonneg u.1])⟩

theorem interval_wire (k : ℝ) (u v : PL.Plane) :
    (fun p => atLevel (small k p) 0) '' PL.interval u v =
    Between (atLevel (small k u) 0) (atLevel (small k (PL.line u v 1)) 0) := by
  have eq (s : ℝ) : atLevel (small k (PL.line u v s)) 0 =
      ray (atLevel (small k u) 0) (atLevel (small k (PL.line u v 1)) 0) s := by
    ext <;> simp [PL.line,small,atLevel,ray] <;> ring
  ext x
  constructor
  · rintro ⟨_,⟨s,h,rfl⟩,rfl⟩
    exact ⟨s,h,(eq s).symm⟩
  · rintro ⟨s,h,rfl⟩
    exact ⟨_,⟨s,h,rfl⟩,eq s⟩

theorem level_wires (k : ℝ) (q : PL.Polygonal K₀) :
    Wires ((fun p => atLevel (small k p) 0) '' K₀) := by
  induction q with
  | empty => rw [image_empty]; exact .nil
  | segment u v => exact .single ⟨_,_,interval_wire _ _ _⟩
  | join _ _ a b => rw [image_union]; exact a.join b

theorem compact (q : PL.Polygonal K₀) : IsCompact K₀ := by
  induction q with
  | empty => exact isCompact_empty
  | segment p v =>
    have e : PL.interval p v = PL.line p v '' Icc (0:ℝ) 1 := rfl
    rw [e]
    exact isCompact_Icc.image (by unfold PL.line; fun_prop)
  | join _ _ a b => exact a.union b

end Prescribed
end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Prescribed
open PL (up)
variable {u v : PL.Plane} {α₀ : ℝ} {K₀ : Set PL.Plane}

open Spherical.Fixed.Tri (Linear frac bary)

theorem mount_segment (a₀ b₀ : Space) (h : ∀ x ∈ Between a₀ b₀, sq (xy x)) :
    (fun x => mount (xy x)) '' Between a₀ b₀ =
      Between (mount (xy a₀)) (mount (xy b₀)) := by
  let S := Between a₀ b₀
  let d := fun x : Space => depth (xy x)
  let f := fun x : Space => d x/4 + x.1/16
  let g := fun x : Space => d x/4 + x.2.1/16
  let l := fun x : Space => d x/2 - x.1/16 - x.2.1/16
  have hd : Linear d := by
    intro x y z a b c q
    simp [d,depth,xy,bary]
    linarith
  have hf : Linear f := by
    intro x y z a b c q
    simp only [f,hd x y z a b c q]
    simp [bary]
    ring
  have hg : Linear g := by
    intro x y z a b c q
    simp only [g,hd x y z a b c q]
    simp [bary]
    ring
  have hl : Linear l := by
    intro x y z a b c q
    simp only [l,hd x y z a b c q]
    simp [bary]
    ring
  have m : ∀ x ∈ S, 0 < d x := fun x t => lt_of_lt_of_le (by norm_num) (positive (h x t)).1
  have eq : EqOn (fun x => mount (xy x)) (frac f g l d) S := by
    intro x b
    have nz := (m x b).ne'
    change depth (xy x) ≠ 0 at nz
    ext <;> simp only [mount,frac,f,g,l,d,factor] <;> field_simp <;> simp [xy]
  have t : S = Spherical.Fixed.Tri.page a₀ b₀ b₀ :=
    (Spherical.Fixed.Tri.edge a₀ b₀).symm
  have ha : a₀ ∈ S := ⟨0,by norm_num,by simp [ray]⟩
  have hb : b₀ ∈ S := ⟨1,by norm_num,by simp [ray]⟩
  have e₁ : mount (xy a₀) = frac f g l d a₀ := eq ha
  have e₂ : mount (xy b₀) = frac f g l d b₀ := eq hb
  change (fun x => mount (xy x)) '' S = _
  rw [eq.image_eq,t,Spherical.Fixed.Tri.triangle hf hg hl hd
    (fun z b => m z (t.symm ▸ b)),e₁,e₂]
  exact Spherical.Fixed.Tri.edge _ _

theorem mount_wires (p : Wires S) (h : ∀ x ∈ S, sq (xy x)) :
    Wires ((fun x => mount (xy x)) '' S) := by
  induction p with
  | nil => rw [image_empty]; exact .nil
  | @cons A B k _ ih =>
    rw [image_union]
    apply Pieces.join _ (ih (fun x b => h x (.inr b)))
    obtain ⟨x,y,rfl⟩ := k
    exact .single ⟨_,_,mount_segment x y (fun z b => h z (.inl b))⟩

theorem put_wires (q : PL.Polygonal K₀) (h : FitsBox α₀ K₀) :
    Wires (put α₀ '' K₀) := by
  have a := mount_wires (level_wires α₀ q)
    (by rintro _ ⟨x,m,rfl⟩; exact h x m)
  rw [image_image] at a
  exact a

end Prescribed
end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Prescribed
variable {u v : PL.Plane} {α₀ : ℝ} {K₀ : Set PL.Plane}

def restore (a : 0 < α₀) : Space ≃ₜ Space where
  toFun x := atLevel (large α₀ (xy x)) (PL.up x)
  invFun x := atLevel (small α₀ (xy x)) (PL.up x)
  left_inv x := by simp [atLevel,large,small,xy,PL.up,mul_div_cancel_right₀ _ a.ne']
  right_inv x := by simp [atLevel,large,small,xy,PL.up,div_mul_cancel₀ _ a.ne']
  continuous_toFun := by unfold large atLevel xy PL.up; fun_prop
  continuous_invFun := by unfold small atLevel xy PL.up; fun_prop

theorem position (a : 0 < α₀) (h : sq (small α₀ u)) :
    large α₀ (xy (lens.map (put α₀ u))) = u := by
  rw [put,recover h]
  simp [large,small,div_mul_cancel₀ _ a.ne']

theorem project (a : 0 < α₀) (h : FitsBox α₀ K₀) :
    large α₀ '' lens.diagram (put α₀ '' K₀) = K₀ := by
  rw [Camera.diagram,image_image,image_image,image_image]
  exact (EqOn.image_eq (f₂:=id) (fun _ t => position a (h _ t))).trans (image_id _)

theorem membership (a : 0 < α₀) (h : FitsBox α₀ K₀) :
    small α₀ u ∈ lens.diagram (put α₀ '' K₀) ↔ u ∈ K₀ := by
  have e : lens.diagram (put α₀ '' K₀) = small α₀ '' K₀ := by
    rw [Camera.diagram,image_image,image_image]
    exact EqOn.image_eq (fun _ t => recover (h _ t))
  have inj : Function.Injective (small α₀) := by
    apply Function.LeftInverse.injective (g:=large α₀)
    intro u
    simp [large,small,div_mul_cancel₀ _ a.ne']
  rw [e,inj.mem_set_image]

theorem restore_poly (a : 0 < α₀) (h : PL.Polyhedral S) : PL.Polyhedral (restore a '' S) := by
  induction h with
  | empty => rw [image_empty]; exact .empty
  | join _ _ x y => rw [image_union]; exact .join x y
  | page p v w c =>
    let dir := fun x : Space => (x.1*α₀,x.2.1*α₀,x.2.2)
    have eq (s t : ℝ) : restore a (PL.affinePoint p v w s t) =
        PL.affinePoint (restore a p) (dir v) (dir w) s t := by
      ext <;> simp [restore,atLevel,xy,large,PL.up,dir,PL.affinePoint] <;> ring
    have e : restore a '' PL.face p v w c =
        PL.face (restore a p) (dir v) (dir w) c := by
      ext z
      constructor
      · rintro ⟨_,⟨s,t,i,j,k,rfl⟩,rfl⟩
        exact ⟨s,t,i,j,k,(eq s t).symm⟩
      · rintro ⟨s,t,i,j,k,rfl⟩
        exact ⟨_,⟨s,t,i,j,k,rfl⟩,eq s t⟩
    rw [e]
    exact .page _ _ _ _

theorem affine (a : 0 < α₀) (x y : Space) (t : ℝ) :
    restore a (ray x y t) = ray (restore a x) (restore a y) t := by
  ext <;> simp [restore,atLevel,xy,large,PL.up,ray] <;> ring

theorem restore_euler (a : 0 < α₀) (p : Covered S) :
    Sweep.euler (restore a '' S) = Sweep.euler S := by
  have q : Charts (restore a) S := p.mono (fun _ b => ⟨b,fun x _ y _ t _ => affine a x y t⟩)
  exact q.invariant p Subset.rfl

theorem restore_wires (a : 0 < α₀) (m : Wires S) : Wires (restore a '' S) := by
  induction m with
  | nil => rw [image_empty]; exact .nil
  | cons q _ ih =>
    obtain ⟨x,y,rfl⟩ := q
    have e : restore a '' Between x y = Between (restore a x) (restore a y) := by
      rw [Between,Between,image_image]
      exact EqOn.image_eq (fun _ _ => affine a x y _)
    rw [image_union,e]
    exact .cons ⟨_,_,rfl⟩ ih

end Prescribed
end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Prescribed
variable {u v : PL.Plane} {α₀ : ℝ} {K₀ : Set PL.Plane}

abbrev Diagram := List (ℕ × Set PL.Plane)
variable {Pₐ : Diagram}

def view (P : Diagram) (I : Ink) := {u | ∃ e ∈ P, I e.1 ∧ u ∈ e.2}
def Plan (P : Diagram) := ∀ e ∈ P, PL.Polygonal e.2

def raise (k : ℝ) (P : Diagram) : Sketch := P.map fun e => (e.1,put k '' e.2)

theorem panel_trace (k : ℝ) (P : Diagram) (I : Ink) :
    showAt I (raise k P) = put k '' view P I := by
  ext x
  rw [shown]
  constructor
  · rintro ⟨e,m,j,y⟩
    obtain ⟨d,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,t,rfl⟩ := y
    exact ⟨v,⟨_,h,j,t⟩,rfl⟩
  · rintro ⟨v,⟨e,h,j,m⟩,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,j,_,m,rfl⟩

theorem Plan.whole (p : Plan Pₐ) : PL.Polygonal (view Pₐ all) := by
  induction Pₐ with
  | nil => rw [show view [] all = ∅ by ext; simp [view]]; exact .empty
  | cons t l ih =>
    rw [show view (t::l) all = t.2 ∪ view l all by ext; simp [view,all]]
    exact .join (p t (by simp)) (ih fun _ k => p _ (List.mem_cons_of_mem _ k))

def Matches (k : ℝ) (P : Diagram) (R : Sketch) :=
  ∀ I, showAt I R = put k '' view P I

structure Positioned (k : ℝ) (P : Diagram) (R : Sketch) : Prop where
  pos : 0 < k
  fits : FitsBox k (view P all)
  matching : Matches k P R

theorem Positioned.box (m : Positioned α₀ Pₐ R) (I : Ink) : FitsBox α₀ (view Pₐ I) :=
  fun x ⟨e,h,_,t⟩ => m.fits x ⟨e,h,trivial,t⟩

theorem Positioned.clear (m : Positioned α₀ Pₐ R) : Clear lens R := by
  intro x h
  rw [m.matching] at h
  obtain ⟨u,j,rfl⟩ := h
  exact mount_clear (m.fits u j)

theorem Positioned.exact (m : Positioned α₀ Pₐ R) (I : Ink) :
    large α₀ '' lens.diagram (showAt I R) = view Pₐ I := by
  rw [m.matching]
  exact project m.pos (m.box I)

theorem prepare (p : Plan Pₐ) : ∃ k, Positioned k Pₐ (raise k Pₐ) ∧ Curves (raise k Pₐ) := by
  obtain ⟨k,a,b⟩ := bound_box (compact p.whole)
  refine ⟨k,⟨a,b,panel_trace _ _⟩,?_⟩
  intro e h
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp h
  have j : FitsBox k z.2 := fun x y => b _ ⟨z,m,trivial,y⟩
  refine ⟨put_wires (p _ m) j,?_⟩
  rintro _ ⟨x,y,rfl⟩
  exact mount_size (j x y)

end Prescribed
end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Prescribed
variable {u v : PL.Plane} {α₀ : ℝ} {K₀ : Set PL.Plane}
variable {Pₐ : Diagram}
open Spherical.Fixed (Components atom transfer_at)

theorem restore_mirror (a : 0 < α₀) (S : Set Space) :
    restore a '' (mirror '' S) = mirror '' (restore a '' S) := by
  rw [image_image,image_image]
  exact EqOn.image_eq (fun _ _ => rfl)

theorem restore_joint (a : 0 < α₀) (S T : Set Space) :
    restore a '' Shell.Boundary.joint S T =
      Shell.Boundary.joint (restore a '' S) (restore a '' T) := by
  rw [Shell.Boundary.joint,image_union,restore_mirror]
  rfl

theorem restore_classes (a : 0 < α₀) (c : Classified S Z) :
    Classified (restore a '' S) (restore a '' Z) := by
  refine ⟨restore_poly a c.flat,c.compact.image (restore a).continuous,restore_wires a c.graph,
    image_mono c.inside,?_⟩
  rintro _ ⟨x,m,rfl⟩
  exact (c.charts x m).forward ((restore a).image S) m (restore a).injective.mem_set_image

theorem restore_product (a : 0 < α₀) (c : Product S K₀) :
    Product (restore a '' S) (large α₀ '' K₀) := by
  constructor
  · rintro _ ⟨x,m,rfl⟩
    exact c.bound x m
  intro x l h
  obtain ⟨y,rfl⟩ := (restore a).surjective x
  have inj : Function.Injective (large α₀) := by
    apply Function.LeftInverse.injective (g:=small α₀)
    intro u
    simp [large,small,mul_div_cancel_right₀ _ a.ne']
  change restore a y ∈ restore a '' S ↔ large α₀ (xy y) ∈ large α₀ '' K₀
  rw [(restore a).injective.mem_set_image,inj.mem_set_image]
  exact c.fiber _ l h

theorem Positioned.products (m : Positioned α₀ Pₐ R) (D : StackProof w b₀ p R A V Z) :
    Product (restore m.pos '' half lens p A) (view Pₐ all) ∧
    Product (restore m.pos '' threads lens p Z) (large α₀ '' lens.diagram V) := by
  obtain ⟨s,t⟩ := Joint.products D m.clear
  rw [← m.exact all]
  exact ⟨restore_product m.pos s,restore_product m.pos t⟩

theorem Positioned.boundary (m : Positioned α₀ Pₐ R) (D : StackProof w b₀ p R A V Z)
    (t : Charted A V Z) (E : StackProof w b₁ q₀ R N V W) (h : Charted N V W) :
    let S := restore m.pos '' half lens p A
    let T := restore m.pos '' half lens q₀ N
    S ∩ mirror '' T = lid (view Pₐ all) ∧
    Classified (Shell.Boundary.joint S T)
      (Shell.Boundary.joint (restore m.pos '' threads lens p Z)
        (restore m.pos '' threads lens q₀ W)) ∧
    (∀ y, 3 ≤ PL.up y → PL.up y ≤ 5 →
      (y ∈ Shell.Boundary.joint S T ↔ xy y ∈ view Pₐ all)) := by
  obtain ⟨j,c,_⟩ := close_pair m.clear D t E h
  have z := restore_classes m.pos c
  rw [restore_joint,restore_joint] at z
  refine ⟨?_,z,fun _ a b => middle (m.products D).1 (m.products E).1 a b⟩
  rw [← restore_mirror,← Set.image_inter (restore m.pos).injective,j.contact,← m.exact all]
  unfold lid
  rw [image_image,image_image]
  exact EqOn.image_eq (fun _ _ => rfl)

end Prescribed
end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Prescribed
variable {u v : PL.Plane} {α₀ : ℝ} {K₀ : Set PL.Plane}
variable {Pₐ : Diagram}
open Spherical.Fixed (Components atom transfer_at)

def parts (a : 0 < α₀) (S : Set Space) : Components S ≃ Components (restore a '' S) :=
  Spherical.Fixed.transfer (restore a).isEmbedding rfl

variable {a₀ : 0 < α₀} {f₀ : Components (restore a₀ '' S) → ℕ}

theorem parts_at (a : 0 < α₀) (m : x ∈ S) :
    parts a S (atom m) = atom (mem_image_of_mem (restore a) m) :=
  transfer_at (restore a).isEmbedding rfl m (mem_image_of_mem (restore a) m)

theorem transport_near (a : 0 < α₀) (f : Components (restore a '' S) → ℕ) (k : ℕ) :
    nearColor f k = restore a '' nearColor (f ∘ parts a S) k := by
  rw [nearColor,nearColor,(restore a).image_closure]
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨m,n⟩
    obtain ⟨z,h,rfl⟩ := m
    exact ⟨z,⟨h,by rw [Function.comp_apply,parts_at]; exact n⟩,rfl⟩
  · rintro ⟨z,⟨h,n⟩,rfl⟩
    rw [Function.comp_apply,parts_at] at n
    exact ⟨mem_image_of_mem _ h,n⟩

theorem transport_band (a : 0 < α₀) [Finite (Components S)]
    (f : Components (restore a '' S) → ℕ) (k : ℕ) :
    Spherical.Fixed.band f (· ≠ k) =
      restore a '' Spherical.Fixed.band (f ∘ parts a S) (· ≠ k) := by
  let _ := Finite.of_equiv _ (parts a S)
  rw [← Spherical.Fixed.closure_chosen,← Spherical.Fixed.closure_chosen,
    (restore a).image_closure,Spherical.Fixed.chosen_moved]
  rfl

def Pigment (w : Web) (P : Diagram) (S Z : Set Space) (c : Paint) (f : Components S → ℕ) :=
  (∀ i, f i < 3) ∧ (∀ y ∈ Z, ∀ k < 3, y ∈ nearColor f k) ∧
  (∀ i : Label w, ∀ u ∈ view P (· = i.val), ∀ m : atLevel u 4 ∈ S, f (atom m) = hue c i.val)

def core (p : Path) (A : Tape) (Z : Set Space) := (lens.along p).collared (openPart A Z)

theorem Positioned.paint (m : Positioned α₀ Pₐ R)
    (f : Components (restore m.pos '' core p A Z) → ℕ) :
    Pigment w Pₐ _ (restore m.pos '' threads lens p Z) c f ↔
      Painted w p R A Z (lens.along p) c (f ∘ parts m.pos _) := by
  have top (i : Label w) :
      large α₀ '' (lens.along p).diagram (rimAt R p i) = view Pₐ (· = i.val) := by
    rw [show rimAt R p i = rim R p (· = i.val) from rfl,lens.common]
    exact m.exact _
  have mv (u : PL.Plane) (x : atLevel u 4 ∈ core p A Z) :
      (f ∘ parts m.pos _) (atom x) =
        f (atom (show atLevel (large α₀ u) 4 ∈ restore m.pos '' core p A Z from
          mem_image_of_mem (restore m.pos) x)) := by
    rw [Function.comp_apply,parts_at]
    rfl
  constructor
  · rintro ⟨i,b,l⟩
    exact ⟨fun j => i _, fun y h k u =>
      (restore m.pos).injective.mem_set_image.mp
        ((transport_near m.pos f k).subset (b _ (mem_image_of_mem (restore m.pos) h) k u)),
      fun q x j a => (mv _ a).trans (l q _ ((top q).subset (mem_image_of_mem _ j)) _)⟩
  · rintro ⟨i,b,l⟩
    refine ⟨fun j => ?_,?_,?_⟩
    · obtain ⟨k,rfl⟩ := (parts m.pos _).surjective j
      exact i k
    · rintro _ ⟨y,h,rfl⟩ k u
      rw [transport_near]
      exact mem_image_of_mem _ (b y h k u)
    · intro q x j a
      obtain ⟨v,d,rfl⟩ := (top q).symm.subset j
      have k : atLevel v 4 ∈ core p A Z := (restore m.pos).injective.mem_set_image.mp a
      exact (mv _ k).symm.trans (l q v d k)

end Prescribed
end Joint
end
end JFlat.Disk.Unbounded.Shell
