/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ThetaPatches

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed.Tri
namespace Theta

theorem cases_label (i : Label (net e f a)) : i.val = e ∨ i.val = f ∨ i.val = a := by
  obtain ⟨x,t,j⟩ := edge_iff.mp i.property
  simp [net] at t
  rcases t with rfl|rfl <;> simp [labels] at j <;> tauto

theorem regular_patches (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) (i : Label (net e f a)) :
    Tile (patchAt (stack e f a) i) ∧ spine ⊆ patchAt (stack e f a) i := by
  obtain ⟨r,s,t⟩ := parts ef ae af
  unfold patchAt
  rcases cases_label i with h|h|h
  · rw [h,r]; exact ⟨first_tile,fun _ m => (included m).1.1⟩
  · rw [h,s]; exact ⟨second_tile,fun _ m => (included m).1.2⟩
  · rw [h,t]; exact ⟨third_tile,fun _ m => (included m).2⟩

theorem marked (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) (i : Label (net e f a)) :
    ∃ x ∈ rimAt (drawing e f a) [cap e f a] i, x ∈ site (stack e f a) spine i := by
  obtain ⟨r,s,t⟩ := parts ef ae af
  have h (v : Space) (m : (i.val,arc v) ∈ drawing e f a) :
      (2:ℝ) • v ∈ rimAt (drawing e f a) [cap e f a] i := by
    refine ⟨v,shown.mpr ⟨_,m,rfl,at_peak v⟩,?_⟩
    norm_num
  unfold site patchAt
  rcases cases_label i with q|q|q
  · refine ⟨_,h Yp (by simp [q,drawing]),?_,not_y⟩
    rw [q,r]
    exact radial_in (at_peak _)
  · have k : (2:ℝ) • Zp ∉ spine := by intro g; have u := (spine_bound g).1; norm_num [Zp] at u
    refine ⟨_,h Zp (by simp [q,drawing]),?_,k⟩
    rw [q,s]
    exact .inr (radial_in (at_peak _))
  · have k : (2:ℝ) • Ym ∉ spine := by intro g; have u := (spine_bound g).2.1; norm_num [Ym] at u
    refine ⟨_,h Ym (by simp [q,drawing]),?_,k⟩
    rw [q,t]
    exact .inr (radial_in (at_peak _))

theorem separate (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) (i j : Label (net e f a))
    (m : (site (stack e f a) spine i ∩ site (stack e f a) spine j).Nonempty) : i = j := by
  obtain ⟨r,s,t⟩ := parts ef ae af
  obtain ⟨x,⟨u,n⟩,v,_⟩ := m
  obtain ⟨l,k,q⟩ := pairs_away n
  apply Subtype.ext
  unfold patchAt at u v
  rcases cases_label i with p|p|p <;> rcases cases_label j with h|h|h <;>
    simp only [p,h,r,s,t] at u v ⊢ <;> tauto

theorem seams (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) :
    Seams (net e f a) [cap e f a] (drawing e f a) (stack e f a) spine := by
  refine ⟨spine_graph,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i
    obtain ⟨x,_,m⟩ := marked ef ae af i
    exact ⟨x,m⟩
  · intro i j d
    have ij : i = j := by
      rcases d with d|d
      · exact d
      simp [linked,cap,joins] at d
      exact Subtype.ext (d.1.trans d.2.symm)
    rw [ij,union_self]
    exact (regular_patches ef ae af j).1.chain
  · intro i j d
    rw [separate ef ae af i j d]
  · intro x m
    refine ⟨(f,a,e),List.mem_append_left _ (by simp [net]),?_⟩
    intro k h
    have u : k ∈ edges (net e f a) := edge_iff.mpr ⟨_,by simp [net],h⟩
    let i : Label (net e f a) := ⟨k,u⟩
    have b := regular_patches ef ae af i
    exact ⟨i,rfl,b.1.dense (b.2 m)⟩
  · intro i
    obtain ⟨x,h,m⟩ := marked ef ae af i
    exact ⟨x,h,m.2⟩

end Theta
end
end JFlat.Disk.Unbounded.Shell

/-! The spatial sum and every dot word, with no remaining drawing,
component or seam hypothesis for this family. -/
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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed.Tri
namespace Theta

open Spherical.Fixed

def faces (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) (nz : a ≠ 0) :
    Label (net e f a) ≃ Components (openPart (stack e f a) spine) := by
  let D := realization ef ae af nz
  let H := seams ef ae af
  let W := net e f a
  let p := [cap e f a]
  have q : ∀ i j : Label W, linked W p i j → i = j := by
    intro i j h
    simp [linked,p,cap,joins] at h
    exact Subtype.ext (h.1.trans h.2.symm)
  let r : Label W ≃ Facet W p :=
    ⟨Quot.mk _,Quot.lift id q,fun _ => rfl,fun u => Quot.inductionOn u fun _ => rfl⟩
  exact (r.trans D.path.pieces).trans (D.cover H).components

theorem spatial_sum (ef : e ≠ f) (ae : a ≠ e) (af : a ≠ f) (nz : a ≠ 0) :
    let A := stack e f a
    let R := drawing e f a
    let w := net e f a
    let p := [cap e f a]
    Realizes A R all 1 ∧
      ∀ ds ∈ dots 1, ∃ X : List (openPart A spine),
        X.Nodup ∧ X.length = ds.sum ∧ (∀ y ∈ X, size y.val < 2) ∧
        ∀ f, Tait w f → ∃ c, (∀ i ∈ edges w, hue c i = f i) ∧
          (∃! g, Legal w p R A spine c g) ∧
          tripleSet A c = spine ∧
          (∀ g, Legal w p R A spine c g → ∀ k < 3,
            Sweep.euler (Spherical.Fixed.band g (· ≠ k)) = 1) ∧
          (Word.mk p ds).deg = 2 * (X.length : ℤ) - 3 ∧
          ∃ _ : Fintype {g // Legal w p R A spine c g}, ∀ {K : Type} [Field K] (s : Specialization K),
            (∑ g : {g // Legal w p R A spine c g}, evaluate s X g.val) = s.product c p ds := by
  let D := realization ef ae af nz
  let H := seams ef ae af
  let p := [cap e f a]
  refine ⟨realize D.layers.full D.layers.outer D.layers.length,?_⟩
  intro ds hd
  have shape : (p.flatMap dotLabels).length = ds.length := by
    rw [FaceDegree.dot_count,D.path.labels.2.2,Spherical.Schedule.exponents hd]
    rfl
  obtain ⟨X,m⟩ := D.place H _ (dot_support D.path ds)
  have n := m.count.trans (expand_length shape)
  refine ⟨X,m.distinct,n,by simpa [one_add_one_eq_two] using m.interior,?_⟩
  intro g t
  obtain ⟨c,r,tc,_⟩ := D.path.paint t
  have q := passes e f a (hue c)
  have χ (k : ℕ) (hk : k < 3) : Disk.euler p c k = 1 := by
    rw [D.path.euler_sum tc q hk]
    simp [count nz]
  refine ⟨c,r,(D.extension H tc).mp q,D.seams_eq H tc q,?_,?_,D.colors H tc,?_⟩
  · intro u h k hk
    exact (Sweep.read (D.euler H tc h hk)).trans (χ k hk)
  · rw [← (D.path.degree tc ds).1,n,χ 0 (by decide),χ 1 (by decide),χ 2 (by decide)]
    norm_num
  · intro K inst s
    let _ := D.colors H tc
    exact (D.sum H tc m s).trans (s.success D.path tc q ds shape)

end Theta
end
end JFlat.Disk.Unbounded.Shell
