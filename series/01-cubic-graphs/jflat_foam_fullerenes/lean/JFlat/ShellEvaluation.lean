/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellTracks

/-! The boundary and the polygonal seams are fixed before choosing
a paint. Legality is tested on actual connected components by color
bounds, approach at seams and prescribed boundary values. -/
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
open Spherical.Fixed Roots
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

def openPart (A : Tape) (Z : Set Space) := region A all \ Z

def Legal (w : Web) (p : Path) (R : Sketch) (A : Tape) (Z : Set Space)
    (c : Paint) (g : Components (openPart A Z) → ℕ) :=
  (∀ C, g C < 3) ∧ (∀ x ∈ Z, ∀ k < 3, x ∈ nearColor g k) ∧
    ∀ i : Label w, ∀ x ∈ rimAt R p i, ∀ m : x ∈ openPart A Z, g (atom m) = hue c i.val

structure Seams (w : Web) (p : Path) (R : Sketch) (A : Tape) (Z : Set Space) : Prop where
  wires : Wires Z
  links : Links w p A Z
  adjacent : Adjacent w p A Z
  top : ∀ i : Label w, (rimAt R p i \ Z).Nonempty

structure Realization (w : Web) (b : Bool) (p : Path) (R : Sketch) (A : Tape) : Prop where
  path : Complete w b p
  wires : Curves R
  marked : Stamped w A
  register : Aligned R p A
  layers : Run R p A

theorem make (a : Complete w b₀ p) (d : Curves R) (u : Uses w R) (l : Recipe R p) :
    ∃ A, Realization w b₀ p R A := by
  obtain ⟨A,s,h,o⟩ := build_spatial a d u l
  exact ⟨A,a,d,s,h,o⟩

namespace Realization

variable (D : Realization w b₀ p R A) (H : Seams w p R A Z)
  {g : Components (openPart A Z) → ℕ}

def cover (D : Realization w b₀ p R A) (H : Seams w p R A Z) :
    TrackCover w p (openPart A Z) := H.links.cover D.path D.marked

theorem top_label (m : x ∈ openPart A Z) (i : Label w) (h : x ∈ rimAt R p i) :
    (D.cover H).node (.inl i) = atom m := by
  obtain ⟨j,e,b⟩ := D.register.locate D.path D.marked D.layers i h
  change (D.cover H).components (outer p i) = _
  rw [← e]
  exact H.links.at_label D.path D.marked ⟨b,m.2⟩ m

theorem agrees (t : Tait w (hue c)) :
    Legal w p R A Z c g ↔ (D.cover H).Matches c g := by
  constructor
  · intro h i
    obtain ⟨x,r,n⟩ := H.top i
    obtain ⟨j,_,b⟩ := D.register.locate D.path D.marked D.layers i r
    have m : x ∈ openPart A Z := ⟨region_sub _ _ b,n⟩
    rw [D.top_label H m i r]
    exact h.2.2 i x r m
  · intro h
    refine ⟨H.links.bounded D.path D.marked t h,fun _ m _ k =>
      H.links.near D.path D.marked H.adjacent t h m k,?_⟩
    intro i x r m
    rw [← D.top_label H m i r]
    exact h i

def identify (D : Realization w b₀ p R A) (H : Seams w p R A Z) (t : Tait w (hue c))
    (ds : List ℕ) : Fin (record ds (readCells p c)).length ≃ {g // Legal w p R A Z c g} :=
  ((D.cover H).index D.path t ds).trans (Equiv.subtypeEquivRight fun _ => (D.agrees H t).symm)

include D H in
theorem extension (t : Tait w (hue c)) :
    Passes p (hue c) ↔ ∃! g, Legal w p R A Z c g := by
  simp_rw [D.agrees H t]
  exact (D.cover H).extension D.path t

include D H in
theorem finite : Finite (Components (openPart A Z)) :=
  facets (away (D.marked.flat all) H.wires)

include D H in
theorem inside : Z ⊆ region A all := by
  intro x m
  obtain ⟨u,_,r⟩ := H.adjacent x m
  obtain ⟨i,_,q⟩ := r u.1 (by simp [labels])
  exact closure_minimal (show site A Z i ⊆ region A all from sdiff_subset.trans (region_sub _ _))
    (D.marked.closed all) q

end Realization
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

namespace Realization
variable (D : Realization w b₀ p R A) (H : Seams w p R A Z)
  {g : Components (openPart A Z) → ℕ}

include D H

theorem retained (t : Tait w (hue c)) (h : Legal w p R A Z c g) (k : ℕ) :
    Spherical.Fixed.band g (· ≠ k) = sectionSet A c k := by
  let _ := D.finite H
  have r {x} := H.links.reads (x:=x) D.path D.marked ((D.agrees H t).mp h)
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
  obtain ⟨f,h,_⟩ := (D.extension H t).mp b
  have r {x} := H.links.reads (x:=x) D.path D.marked ((D.agrees H t).mp h)
  let _ := D.finite H
  ext x
  rw [tripleSet_iff]
  constructor
  · intro u
    by_contra n
    have q : x ∈ openPart A Z := ⟨region_sub _ _ (u 0 (by decide)),n⟩
    exact (r q _).mp (u _ (h.1 (atom q))) rfl
  · intro m k _
    rw [← D.retained H t h]
    exact singular_in (h.2.1 x m) k

theorem euler (t : Tait w (hue c)) (h : Legal w p R A Z c g) (hk : k < 3) :
    Sweep.Measure 3 (Sweep.char (Spherical.Fixed.band g (· ≠ k))) (Disk.euler p c k) := by
  rw [D.retained H t h]
  have b := H.links.valid D.path D.marked t ((D.agrees H t).mp h)
  exact (D.layers.integral D.path t b hk).2

theorem degree (t : Tait w (hue c)) (b : Passes p (hue c)) (ds : List ℕ) :
    (Word.mk p ds).deg = 2 * (ds.sum : ℤ) - 2 * Sweep.euler (region A all) - Sweep.euler Z := by
  rw [D.layers.degree D.path t b,D.seams_eq H t b]

end Realization
end
end JFlat.Disk.Unbounded.Shell

/-! Move a finite list of dots just inside the outer collar. Every
dot stays in the connected component of its prescribed edge. -/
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

namespace Realization
variable (D : Realization w b₀ p R A) (H : Seams w p R A Z)
  {g : Components (openPart A Z) → ℕ}

include D H

omit H in
theorem collar : sweep (showAt all R) p.length ((p.length : ℝ)+1) ⊆ region A all := by
  have l : (A.levels all).length = p.length := by
    simp [Tape.levels,arrange,D.layers.length]
  rw [← D.layers.outer,Tape.top,region]
  generalize hm : A.levels all = L at l ⊢
  cases L with
  | nil =>
    have h : p.length = 0 := l.symm
    exact (no_nil D.path (List.length_eq_zero_iff.mp h)).elim
  | cons Q L =>
    have e : Beam.height L = (p.length : ℝ) := by simp [Beam.height,← l]
    rw [Beam.body,Beam.boundary,attach,e]
    exact subset_union_right

theorem fresh (i : Label w) (V : Set Space) (f : V.Finite)
    (b : ∀ y ∈ V, size y < (p.length : ℝ)+1) :
    ∃ y : openPart A Z, y.val ∉ V ∧ size y.val < (p.length : ℝ)+1 ∧
      atom y.property = (D.cover H).node (.inl i) := by
  obtain ⟨_,⟨x,m,rfl⟩,q⟩ := H.top i
  let r : ℝ := (p.length : ℝ) + 1
  let γ := fun t : ℝ => t • x
  have sx := (D.wires.arc _).2 x m
  have h : 0 ≤ r := by unfold r; positivity
  have y : γ r ∉ V := by
    intro v
    have z := b _ v
    change size (r • x) < r at z
    rw [radial sx h] at z
    exact (lt_irrefl _ z)
  have open' : IsOpen (γ ⁻¹' (Z ∪ V)ᶜ) := by
    exact (((PL.Cone.uniform H.wires.poly 0).1.isClosed.union f.isClosed).isOpen_compl).preimage
      (by unfold γ; fun_prop)
  obtain ⟨ε,he,sub⟩ := Metric.isOpen_iff.mp open' r
    (show γ r ∉ Z ∪ V from fun v => v.elim q y)
  have lt : max (p.length : ℝ) (r-ε) < r := by rw [max_lt_iff]; unfold r; constructor <;> linarith
  obtain ⟨u,lo,hi⟩ := exists_between lt
  have hu := (max_lt_iff.mp lo).1
  have hv := (max_lt_iff.mp lo).2
  have hit (t) (v : t ∈ Icc u r) : γ t ∉ Z ∪ V :=
    sub (Metric.mem_ball.mpr (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [v.1,v.2]))
  have inR : x ∈ showAt all R := Shell.sub (· = i.val) R m
  have path : γ '' Icc u r ⊆ openPart A Z := by
    rintro _ ⟨t,d,rfl⟩
    exact ⟨D.collar ⟨x,inR,t,⟨hu.le.trans d.1,d.2⟩,rfl⟩,fun z => hit t d (.inl z)⟩
  have a' : γ r ∈ γ '' Icc u r := ⟨r,⟨hi.le,le_rfl⟩,rfl⟩
  have b' : γ u ∈ γ '' Icc u r := ⟨u,⟨le_rfl,hi.le⟩,rfl⟩
  refine ⟨⟨γ u,path b'⟩,fun z => hit u ⟨le_rfl,hi.le⟩ (.inr z),?_,?_⟩
  · change size (u • x) < r
    rw [radial sx ((Nat.cast_nonneg _).trans hu.le)]
    exact hi
  · rw [D.top_label H (path a') i ⟨x,m,rfl⟩]
    have c : Continuous γ := by unfold γ; fun_prop
    exact Subtype.ext (connectedComponentIn_eq
      ((isPreconnected_Icc.image _ c.continuousOn).subset_connectedComponentIn b' path a'))

end Realization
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

def expand : List ℕ → List ℕ → List ℕ
  | i::l,d::ds => List.replicate d i ++ expand l ds
  | _,_ => []

theorem expand_sub (l ds : List ℕ) : expand l ds ⊆ l := by
  induction l generalizing ds with
  | nil => simp [expand]
  | cons i l ih =>
    cases ds with
    | nil => simp [expand]
    | cons d ds =>
      intro j m
      rw [expand,List.mem_append] at m
      rcases m with b|b
      · exact List.mem_cons.mpr (.inl (List.mem_replicate.mp b).2)
      · exact List.mem_cons_of_mem _ (ih ds b)

theorem expand_length {l ds : List ℕ} (h : l.length = ds.length) :
    (expand l ds).length = ds.sum := by
  induction l generalizing ds with
  | nil => cases ds <;> simp_all [expand]
  | cons i l ih =>
    cases ds with
    | nil => simp at h
    | cons d ds => simp [expand,ih (by simpa using h : l.length = ds.length)]

theorem expand_weight {K : Type} [Field K] (s : Specialization K) (c : Paint) (l ds : List ℕ) :
    (((expand l ds).map (hue c)).map s.x).prod = s.marks (l.map (hue c)) ds := by
  induction l generalizing ds with
  | nil => simp [expand,Specialization.marks]
  | cons i l ih =>
    cases ds with
    | nil => simp [expand,Specialization.marks]
    | cons d ds =>
      have h := ih ds
      simp only [List.map_map] at h
      simp [expand,h,Specialization.marks]

def dotList (p : Path) (ds : List ℕ) := expand (p.flatMap dotLabels) ds

theorem dot_support (a : Complete w b₀ p) (ds : List ℕ) : dotList p ds ⊆ edges w := by
  intro i b
  have m := expand_sub (p.flatMap dotLabels) ds b
  obtain ⟨z,h,q⟩ := List.mem_flatMap.mp m
  apply a.labels.2.1 z h
  unfold dotLabels at q
  split at q <;> simp_all
  tauto

structure Placed (w : Web) (p : Path) (R : Sketch) (A : Tape) (Z : Set Space)
    (l : List ℕ) (X : List (openPart A Z)) : Prop where
  distinct : X.Nodup
  interior : ∀ y ∈ X, size y.val < (p.length : ℝ) + 1
  count : X.length = l.length
  colors : ∀ c, Tait w (hue c) → ∀ g, Legal w p R A Z c g →
    X.map (fun y => g (atom y.property)) = l.map (hue c)

namespace Realization
variable (D : Realization w b₀ p R A) (H : Seams w p R A Z)

include D H in
theorem place (l : List ℕ) (u : l ⊆ edges w) :
    ∃ X, Placed w p R A Z l X := by
  induction l with
  | nil => exact ⟨[],by simp,by simp,rfl,fun _ _ _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨X,v⟩ := ih (fun _ m => u (List.mem_cons_of_mem _ m))
    let j : Label w := ⟨i,u (List.mem_cons_self ..)⟩
    obtain ⟨y,n,m,r⟩ := D.fresh H j _ ((List.finite_toSet X).image Subtype.val)
      (by rintro _ ⟨x,l,rfl⟩; exact v.interior x l)
    refine ⟨y::X,List.nodup_cons.mpr ⟨fun h => n ⟨y,h,rfl⟩,v.distinct⟩,
      ?_,by simp [v.count],?_⟩
    · intro x h
      rcases List.mem_cons.mp h with rfl|b
      · exact m
      · exact v.interior _ b
    · intro c t g h
      rw [List.map_cons,List.map_cons,v.colors c t g h]
      exact congrArg (· :: l.map (hue c)) ((congrArg g r).trans ((D.agrees H t).mp h j))

end Realization
end
end JFlat.Disk.Unbounded.Shell

/-! Sum over the genuine component colorings of the punctured
support. Each power of a dot color is computed from a distinct point.
All Euler counts here use the spatial valuation. -/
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

variable {K : Type} [Field K] {ds : List ℕ} {X : List (openPart A Z)}

def evaluate (s : Specialization K) (X : List (openPart A Z))
    (g : Components (openPart A Z) → ℕ) :=
  s.surface (fun k => Sweep.euler (Spherical.Fixed.band g (· ≠ k))) *
    ((X.map (fun y => g (atom y.property))).map s.x).prod

namespace Realization
variable (D : Realization w b₀ p R A) (H : Seams w p R A Z)

@[instance_reducible] def colors (D : Realization w b₀ p R A) (H : Seams w p R A Z) (t : Tait w (hue c)) :
    Fintype {g // Legal w p R A Z c g} :=
  Fintype.ofEquiv _ (D.identify H t [])

include D H in
theorem value (t : Tait w (hue c)) (u : Placed w p R A Z (dotList p ds) X)
    (s : Specialization K) {g} (q : Legal w p R A Z c g) :
    evaluate s X g =
      s.surface (Disk.euler p c) * s.marks ((p.flatMap dotLabels).map (hue c)) ds := by
  have r (k : ℕ) (l : k < 3) := Sweep.read (D.euler H t q l)
  rw [evaluate,u.colors c t g q,dotList,expand_weight]
  simp only [Specialization.surface,r 0 (by decide),r 1 (by decide),r 2 (by decide)]

include D H in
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
  apply Fintype.sum_equiv (D.identify H t ds)
  intro i
  rw [D.value H t u s (D.identify H t ds i).property]
  unfold r
  rw [D.path.entry t ds i]
  rfl

end Realization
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

/-- A single uncolored construction for the whole path. The extra
seam checks use the original labels and the geometry alone. For a
fixed dot word, the points are chosen before any paint or field. -/
theorem geometric_result (a : Complete w b₀ p) (d : Curves R) (u : Uses w R)
    (l : Recipe R p) :
    ∃ A, Realization w b₀ p R A ∧ Realizes A R all p.length ∧
      ∀ Z, Seams w p R A Z → Z ⊆ region A all ∧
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
  obtain ⟨A,D⟩ := make a d u l
  refine ⟨A,D,realize D.layers.full D.layers.outer D.layers.length,?_⟩
  intro Z H
  refine ⟨D.inside H,⟨(D.cover H).components⟩,?_⟩
  intro ds hd
  obtain ⟨X,m⟩ := D.place H _ (dot_support a ds)
  have shape : (p.flatMap dotLabels).length = ds.length := by
    have n := Spherical.Schedule.exponents hd
    rw [n]
    rw [FaceDegree.dot_count,a.labels.2.2]
  have n := m.count.trans (expand_length shape)
  refine ⟨X,m,n,?_⟩
  intro f t
  obtain ⟨c,read,tc,h⟩ := a.paint t
  refine ⟨c,read,h.trans (D.extension H tc),?_,?_,D.colors H tc,?_⟩
  · intro v
    rw [n]
    exact ⟨D.seams_eq H tc (h.mp v),D.degree H tc (h.mp v) ds⟩
  · intro g q k hk
    exact ⟨D.retained H tc q k,D.euler H tc q hk⟩
  · intro K inst s
    let _ := D.colors H tc
    dsimp only
    rw [D.sum H tc m s]
    exact ⟨rfl,fun v => s.success a tc (h.mp v) ds shape,fun v => s.failure a tc (mt h.mpr v) ds⟩

end
end JFlat.Disk.Unbounded.Shell
