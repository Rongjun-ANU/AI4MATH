/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellTangents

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

def floorStar (x : Space) (S T U : Set Space) : Set Axis :=
  {p | (p.1 ≤ 0 ∧ p.2 ∈ coneAt S x) ∨ (p.1 = 0 ∧ p.2 ∈ coneAt T x) ∨
    (0 ≤ p.1 ∧ p.2 ∈ coneAt U x)}

theorem unstack (x : Space) (d : r₀ < r) (e : r < r₁) :
    radialLift r₀ r r x (coneAt S x) ∪ radialLift r r r x (coneAt T x) ∪
      radialLift r r₁ r x (coneAt U x) = encode x '' floorStar x S T U := by
  ext v
  simp only [radialLift,mem_union,mem_ofPred_eq,mem_image,encode,floorStar,
    Moves,d.ne',e.ne,IsEmpty.forall_iff,true_implies,and_true,true_and]
  constructor
  · rintro ((⟨b,j,t,k,rfl⟩|⟨b,⟨j,h⟩,t,k,rfl⟩)|⟨b,j,t,k,rfl⟩)
    · exact ⟨(b,t),.inl ⟨j,k⟩,rfl⟩
    · exact ⟨(b,t),.inr (.inl ⟨h.antisymm j,k⟩),rfl⟩
    · exact ⟨(b,t),.inr (.inr ⟨j,k⟩),rfl⟩
  · rintro ⟨⟨b,v⟩,(⟨k,l⟩|⟨k,l⟩|⟨k,l⟩),rfl⟩
    · exact .inl (.inl ⟨b,k,v,l,rfl⟩)
    · exact .inl (.inr ⟨b,⟨k.ge,k.le⟩,v,l,rfl⟩)
    · exact .inr ⟨b,k,v,l,rfl⟩

theorem floor_zero (p : OnSphere S) (q : OnSphere T) (g : OnSphere U) (a : size x = 1)
    {y : Axis} (m : y ∈ floorStar x S T U) : speed x y.2 = 0 := by
  rcases m with h|h|h
  · exact stopped p a h.2
  · exact stopped q a h.2
  · exact stopped g a h.2

theorem recover_axis (p : OnSphere S) (q : OnSphere T) (g : OnSphere U) (a : size x = 1)
    (e : Y = encode x '' floorStar x S T U) (v : Y) : decode x v.val ∈ floorStar x S T U := by
  obtain ⟨y,b,c⟩ := e.subset v.property
  rw [← c,decode_encode a (floor_zero p q g a b)]
  exact b

/-- These maps are mutually inverse on the two actual cones, including
the apex and all rays lying on more than one sheet. -/
def chart (p : OnSphere S) (q : OnSphere T) (g : OnSphere U) (a : size x = 1)
    (e : Y = encode x '' floorStar x S T U) :
    floorStar x S T U ≃ₜ Y where
  toFun y := ⟨encode x y.val,e.symm.subset ⟨_,y.property,rfl⟩⟩
  invFun v := ⟨decode x v.val,recover_axis p q g a e v⟩
  left_inv y := Subtype.ext (decode_encode a (floor_zero p q g a y.property))
  right_inv v := Subtype.ext (encode_decode _ _)
  continuous_toFun := by exact ((encode_cont x).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by exact ((decode_cont x).comp continuous_subtype_val).subtype_mk _

theorem same_near (m : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ T) : coneAt S x = coneAt T x := by
  ext v
  have f : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t • v) by fun_prop).tendsto 0
  obtain ⟨r,a,b⟩ := short (f.eventually m)
  rw [test,test]
  constructor <;> rintro ⟨s,h,g⟩ <;> refine ⟨min r s,lt_min a h,?_⟩
  · exact fun t q => (b t ⟨q.1,q.2.trans (min_le_left _ _)⟩).mp
      (g t ⟨q.1,q.2.trans (min_le_right _ _)⟩)
  · exact fun t q => (b t ⟨q.1,q.2.trans (min_le_left _ _)⟩).mpr
      (g t ⟨q.1,q.2.trans (min_le_right _ _)⟩)

theorem wires_sweep (p : Wires S) (k : 0 ≤ r) :
    PL.Polyhedral (sweep S r (r+1)) := by
  rcases k.eq_or_lt with e|e
  · subst r; rw [zero_add]; exact (fan p).1
  · exact wall p e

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

theorem cut_near (a : 0 < r) (g : OnSphere T) (h : OnSphere U)
    (m : size x < r) : x ∈ attach r S T U ↔ x ∈ S := by
  refine ⟨?_,fun q => .inl (.inl q)⟩
  rintro ((k|⟨y,p,rfl⟩)|q)
  · exact k
  · exact (m.ne (radial (g _ p) a.le)).elim
  · exact (m.not_ge (bounds h a q).1).elim

theorem skin (f : Beam.Fit S L₀) (m : Beam.height L₀ - 1 < size y) :
    y ∈ Beam.body S L₀ ↔
      y ∈ sweep (Beam.boundary S L₀) (Beam.height L₀ - 1) (Beam.height L₀) := by
  cases f with
  | empty => simp [Beam.height,Beam.body,Beam.boundary,cone]
  | @add J L v _ g =>
    rw [Beam.height_cons,add_sub_cancel_right] at m ⊢
    rw [Beam.body,Beam.boundary,attach]
    refine ⟨fun u => u.resolve_left ?_,Or.inr⟩
    intro h
    exact m.not_ge ((g.result.1.panel v.sphere v.face).range y h).2

theorem continuous_size : Continuous size := by unfold size; fun_prop

theorem joint_formula (f : Beam.Fit S L₀) (v : J₀.Valid)
    (h : J₀.inner = Beam.boundary S L₀) (u : size x = 1) :
    coneAt (Beam.body S (J₀ :: L₀)) (Beam.height L₀ • x) =
      encode x '' floorStar x J₀.inner J₀.panel J₀.outer := by
  let r := Beam.height L₀
  have a := Beam.height_pos L₀
  have l : 0 ≤ r-1 := by simp [r,Beam.height]
  have e := f.result
  rw [h,Beam.body]
  have q : ∀ᶠ y in 𝓝 (r • x), y ∈ attach r (Beam.body S L₀) J₀.panel J₀.outer ↔
      y ∈ attach r (sweep (Beam.boundary S L₀) (r-1) r) J₀.panel J₀.outer := by
    filter_upwards [(continuous_size.tendsto (r • x)).eventually
      (lt_mem_nhds (show r-1 < size (r • x) by rw [radial u a.le]; linarith))] with y t
    simp only [attach,mem_union,skin f t,r]
  have lo : PL.Polyhedral (sweep (Beam.boundary S L₀) (r-1) r) := by
    simpa using wires_sweep e.2.1 l
  have z : r-1 < r := by linarith
  change coneAt (attach r _ _ _) (r • x) = _
  rw [same_near q,attach,cone_union (.join lo (flat_level v.face _)) (wall v.wires a),
    cone_union lo (flat_level v.face _),← at_level,
    lift e.2.1.poly e.1.rim l a ⟨z.le,le_rfl⟩ u,
    lift v.face v.sphere a.le a ⟨le_rfl,le_rfl⟩ u,
    lift v.wires.poly v.top a.le a ⟨le_rfl,(lt_add_one r).le⟩ u]
  exact unstack x z (lt_add_one _)

theorem joint_chart (f : Beam.Fit S L₀) (v : J₀.Valid)
    (h : J₀.inner = Beam.boundary S L₀) (u : size x = 1) :
    Nonempty (floorStar x J₀.inner J₀.panel J₀.outer ≃ₜ
      coneAt (Beam.body S (J₀::L₀)) (Beam.height L₀ • x)) :=
  ⟨chart (h.symm ▸ f.result.1.rim) v.sphere v.top u (joint_formula f v h u)⟩

theorem below_chart (v : J₀.Valid) (m : size x < Beam.height L₀) :
    coneAt (Beam.body S (J₀::L₀)) x = coneAt (Beam.body S L₀) x := by
  apply same_near
  filter_upwards [(continuous_size.tendsto x).eventually (gt_mem_nhds m)] with y h
  exact cut_near (Beam.height_pos _) v.sphere v.top h

theorem interior (f : Beam.Fit S L₀) (m : Beam.height L₀ - 1 < r)
    (p : 0 < r) (h : r < Beam.height L₀) (u : size x = 1) :
    coneAt (Beam.body S L₀) (r • x) =
      encode x '' (univ ×ˢ coneAt (Beam.boundary S L₀) x) := by
  have k := f.result
  have e : 0 ≤ Beam.height L₀ - 1 := by simp [Beam.height]
  have j : ∀ᶠ y in 𝓝 (r • x), y ∈ Beam.body S L₀ ↔
      y ∈ sweep (Beam.boundary S L₀) (Beam.height L₀-1) (Beam.height L₀) := by
    filter_upwards [(continuous_size.tendsto (r • x)).eventually
      (lt_mem_nhds (show Beam.height L₀-1 < size (r • x) by rwa [radial u p.le]))] with y t
    exact skin f t
  rw [same_near j,lift k.2.1.poly k.1.rim e p ⟨m.le,h.le⟩ u]
  ext t
  constructor
  · rintro ⟨b,_,y,q,rfl⟩
    exact ⟨(b,y),⟨trivial,q⟩,rfl⟩
  · rintro ⟨⟨b,y⟩,⟨_,q⟩,rfl⟩
    exact ⟨b,⟨fun c => (m.ne' c).elim,fun c => (h.ne c).elim⟩,y,q,rfl⟩

end Joint
end
end JFlat.Disk.Unbounded.Shell
