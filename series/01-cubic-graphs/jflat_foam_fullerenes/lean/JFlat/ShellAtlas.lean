/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPartition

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
namespace StackProof
variable (D : StackProof w b₀ p R A V Z)
include D

variable {g : Components (openPart A Z) → ℕ}

theorem top_label (m : x ∈ openPart A Z) (i : Label w) (h : x ∈ rimAt R p i) :
    D.cover.node (.inl i) = atom m := D.cover.node_eq (.inl i) ⟨D.rim_class i h,m.2⟩

def identify (D : StackProof w b₀ p R A V Z) (t : Tait w (hue c))
    (ds : List ℕ) : Fin (record ds (readCells p c)).length ≃ {g // Legal w p R A Z c g} :=
  (D.cover.index D.path t ds).trans (Equiv.subtypeEquivRight fun _ => (D.agrees t).symm)

theorem extension (t : Tait w (hue c)) :
    Passes p (hue c) ↔ ∃! g, Legal w p R A Z c g := by
  simp_rw [D.agrees t]
  exact D.cover.extension D.path t

theorem finite : Finite (Components (openPart A Z)) :=
  facets (away (D.marked.flat all) D.parts.wires)

theorem retained (t : Tait w (hue c)) (h : Legal w p R A Z c g) (k : ℕ) :
    Spherical.Fixed.band g (· ≠ k) = sectionSet A c k := by
  let _ := D.finite
  have r {x} := D.read (x:=x) ((D.agrees t).mp h)
  apply Subset.antisymm
  · rw [← closure_chosen]
    exact closure_minimal (fun _ ⟨m,i⟩ => (r m k).mpr i) (D.marked.closed _)
  intro x m
  by_cases l : x ∈ Z
  · exact singular_in (h.2.1 x l) k
  have q : x ∈ openPart A Z := ⟨region_sub _ _ m,l⟩
  rw [mem_band q inter_subset_left]
  exact ⟨q,(r q k).mp m⟩

theorem seams_eq (t : Tait w (hue c)) (b : Passes p (hue c)) : tripleSet A c = Z := by
  obtain ⟨f,h,_⟩ := (D.extension t).mp b
  have r {x} := D.read (x:=x) ((D.agrees t).mp h)
  let _ := D.finite
  ext x
  rw [tripleSet_iff]
  constructor
  · intro u
    by_contra n
    have q : x ∈ openPart A Z := ⟨region_sub _ _ (u 0 (by decide)),n⟩
    exact (r q _).mp (u _ (h.1 (atom q))) rfl
  · intro m k _
    rw [← D.retained t h]
    exact singular_in (h.2.1 x m) k

theorem euler (t : Tait w (hue c)) (h : Legal w p R A Z c g) (hk : k < 3) :
    Sweep.Measure 3 (Sweep.char (Spherical.Fixed.band g (· ≠ k))) (Disk.euler p c k) := by
  rw [D.retained t h]
  have b := D.passing t ((D.agrees t).mp h)
  exact (D.layers.integral D.path t b hk).2

theorem degree (t : Tait w (hue c)) (b : Passes p (hue c)) (ds : List ℕ) :
    (Word.mk p ds).deg = 2 * (ds.sum : ℤ) - 2 * Sweep.euler (region A all) - Sweep.euler Z := by
  rw [D.layers.degree D.path t b,D.seams_eq t b]

theorem fresh (i : Label w) (F : Set Space) (f : F.Finite)
    (b : ∀ y ∈ F, size y < (p.length : ℝ)+1) :
    ∃ y : openPart A Z, y.val ∉ F ∧ size y.val < (p.length : ℝ)+1 ∧
      atom y.property = D.cover.node (.inl i) := by
  obtain ⟨_,⟨x,m,rfl⟩,q⟩ := D.visible i
  let r : ℝ := (p.length : ℝ) + 1
  let γ := fun t : ℝ => t • x
  have sx := (D.wires.arc _).2 x m
  have h : 0 ≤ r := by unfold r; positivity
  have y : γ r ∉ F := by
    intro v
    have z := b _ v
    change size (r • x) < r at z
    rw [radial sx h] at z
    exact (lt_irrefl _ z)
  have open' : IsOpen (γ ⁻¹' (Z ∪ F)ᶜ) := by
    exact (((PL.Cone.uniform D.parts.wires.poly 0).1.isClosed.union f.isClosed).isOpen_compl).preimage
      (by unfold γ; fun_prop)
  obtain ⟨ε,he,sub⟩ := Metric.isOpen_iff.mp open' r
    (show γ r ∉ Z ∪ F from fun v => v.elim q y)
  have lt : max (p.length : ℝ) (r-ε) < r := by rw [max_lt_iff]; unfold r; constructor <;> linarith
  obtain ⟨u,lo,hi⟩ := exists_between lt
  have hu := (max_lt_iff.mp lo).1
  have hv := (max_lt_iff.mp lo).2
  have hit (t) (v : t ∈ Icc u r) : γ t ∉ Z ∪ F :=
    sub (Metric.mem_ball.mpr (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [v.1,v.2]))
  have inR : x ∈ showAt all R := Shell.sub (· = i.val) R m
  have path : γ '' Icc u r ⊆ openPart A Z := by
    rintro _ ⟨t,d,rfl⟩
    exact ⟨D.toRealization.collar ⟨x,inR,t,⟨hu.le.trans d.1,d.2⟩,rfl⟩,fun z => hit t d (.inl z)⟩
  have a' : γ r ∈ γ '' Icc u r := ⟨r,⟨hi.le,le_rfl⟩,rfl⟩
  have b' : γ u ∈ γ '' Icc u r := ⟨u,⟨le_rfl,hi.le⟩,rfl⟩
  refine ⟨⟨γ u,path b'⟩,fun z => hit u ⟨le_rfl,hi.le⟩ (.inr z),?_,?_⟩
  · change size (u • x) < r
    rw [radial sx ((Nat.cast_nonneg _).trans hu.le)]
    exact hi
  · rw [D.top_label (path a') i ⟨x,m,rfl⟩]
    have c : Continuous γ := by unfold γ; fun_prop
    exact Subtype.ext (connectedComponentIn_eq
      ((isPreconnected_Icc.image _ c.continuousOn).subset_connectedComponentIn b' path a'))

theorem place (l : List ℕ) (u : l ⊆ edges w) :
    ∃ X, Placed w p R A Z l X := by
  induction l with
  | nil => exact ⟨[],by simp,by simp,rfl,fun _ _ _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨X,v⟩ := ih (fun _ m => u (List.mem_cons_of_mem _ m))
    let j : Label w := ⟨i,u (List.mem_cons_self ..)⟩
    obtain ⟨y,n,m,r⟩ := D.fresh j _ ((List.finite_toSet X).image Subtype.val)
      (by rintro _ ⟨x,l,rfl⟩; exact v.interior x l)
    refine ⟨y::X,List.nodup_cons.mpr ⟨fun h => n ⟨y,h,rfl⟩,v.distinct⟩,
      ?_,by simp [v.count],?_⟩
    · intro x h
      rcases List.mem_cons.mp h with rfl|b
      · exact m
      · exact v.interior _ b
    · intro c t g h
      rw [List.map_cons,List.map_cons,v.colors c t g h]
      exact congrArg (· :: l.map (hue c)) ((congrArg g r).trans ((D.agrees t).mp h j))

variable {K : Type} [Field K] {ds : List ℕ} {X : List (openPart A Z)}

@[instance_reducible] def colors (D : StackProof w b₀ p R A V Z) (t : Tait w (hue c)) :
    Fintype {g // Legal w p R A Z c g} :=
  Fintype.ofEquiv _ (D.identify t [])

theorem value (t : Tait w (hue c)) (u : Placed w p R A Z (dotList p ds) X)
    (s : Specialization K) {g} (q : Legal w p R A Z c g) :
    evaluate s X g =
      s.surface (Disk.euler p c) * s.marks ((p.flatMap dotLabels).map (hue c)) ds := by
  have r (k : ℕ) (l : k < 3) := Sweep.read (D.euler t q l)
  rw [evaluate,u.colors c t g q,dotList,expand_weight]
  simp only [Specialization.surface,r 0 (by decide),r 1 (by decide),r 2 (by decide)]

theorem sum (t : Tait w (hue c)) (u : Placed w p R A Z (dotList p ds) X)
    (s : Specialization K) [Fintype {g // Legal w p R A Z c g}] :
    (∑ g : {g // Legal w p R A Z c g}, evaluate s X g.val) = s.coordinate p c ds := by
  rw [← s.sum_eq D.path t ds]
  let r := record ds (readCells p c)
  have eq : (r.map s.term).sum = ∑ i : Fin r.length, s.term (r.get i) := by
    conv => lhs; rw [← List.ofFn_get r,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [eq]
  symm
  apply Fintype.sum_equiv (D.identify t ds)
  intro i
  rw [D.value t u s (D.identify t ds i).property]
  unfold r
  rw [D.path.entry t ds i]
  rfl
end StackProof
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
/-- The planar cuts determine both the body and the seam graph.
No global partition of the spatial realization is an input. -/
theorem Route.geometric (i : Route w b₀ p R V) (d : Curves R) (u : Uses w R) :
    ∃ A Z, StackProof w b₀ p R A V Z ∧ Realizes A R all p.length ∧
      Wires Z ∧ Z ⊆ region A all ∧
        Nonempty (Piece w p ≃ Components (openPart A Z)) ∧
        ∀ ds ∈ dots (p.countP fun z => z.r.length == 2),
          ∃ X, Placed w p R A Z (dotList p ds) X ∧ X.length = ds.sum ∧
            ∀ f, Tait w f → ∃ c, (∀ i ∈ edges w, hue c i = f i) ∧
              (Passes p f ↔ ∃! g, Legal w p R A Z c g) ∧
              (Passes p f → tripleSet A c = Z ∧
                (Word.mk p ds).deg = 2 * (X.length : ℤ) -
                  2 * Sweep.euler (region A all) - Sweep.euler Z) ∧
              (∀ g, Legal w p R A Z c g → ∀ k < 3,
                Spherical.Fixed.band g (· ≠ k) = sectionSet A c k ∧
                Sweep.Measure 3 (Sweep.char (Spherical.Fixed.band g (· ≠ k))) (Disk.euler p c k)) ∧
              ∃ _ : Fintype {g // Legal w p R A Z c g}, ∀ {K : Type} [Field K] (s : Specialization K),
                let v := ∑ g : {g // Legal w p R A Z c g}, evaluate s X g.val
                v = s.coordinate p c ds ∧
                (Passes p f → v = s.product c p ds) ∧ (¬Passes p f → v = 0) := by
  obtain ⟨A,Z,D⟩ := i.stack d u
  have a := D.path
  refine ⟨A,Z,D,realize D.layers.full D.layers.outer D.layers.length,
    D.parts.wires,D.parts.inside,⟨D.cover.components⟩,?_⟩
  intro ds hd
  obtain ⟨X,m⟩ := D.place _ (dot_support a ds)
  have shape : (p.flatMap dotLabels).length = ds.length := by
    have n := Spherical.Schedule.exponents hd
    rw [n]
    rw [FaceDegree.dot_count,a.labels.2.2]
  have n := m.count.trans (expand_length shape)
  refine ⟨X,m,n,?_⟩
  intro f t
  obtain ⟨c,read,tc,h⟩ := a.paint t
  refine ⟨c,read,h.trans (D.extension tc),?_,?_,D.colors tc,?_⟩
  · intro v
    rw [n]
    exact ⟨D.seams_eq tc (h.mp v),D.degree tc (h.mp v) ds⟩
  · intro g q k hk
    exact ⟨D.retained tc q k,D.euler tc q hk⟩
  · intro K inst s
    let _ := D.colors tc
    dsimp only
    rw [D.sum tc m s]
    exact ⟨rfl,fun v => s.success a tc (h.mp v) ds shape,fun v => s.failure a tc (mt h.mpr v) ds⟩

end
end JFlat.Disk.Unbounded.Shell
