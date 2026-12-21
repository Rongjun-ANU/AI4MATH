/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellEvaluation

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

/-- An open part with connected interior dense in the indicated closed piece. -/
structure DensePiece (S T : Set Space) : Prop where
  connected : IsPreconnected S
  dense : T ⊆ closure S

def strip (S : Set Space) (r t : ℝ) := Beam.place '' (S ×ˢ Ioo r t)

theorem DensePiece.striped (h : DensePiece S T) (lt : r < t) :
    DensePiece (strip S r t) (sweep T r t) := by
  have c : Continuous Beam.place := by unfold Beam.place; fun_prop
  refine ⟨(h.connected.prod isPreconnected_Ioo).image _ c.continuousOn,?_⟩
  rintro _ ⟨x,a,u,b,rfl⟩
  apply image_closure_subset_closure_image c
  refine ⟨(x,u),?_,rfl⟩
  rw [closure_prod_eq,closure_Ioo lt.ne]
  exact ⟨h.dense a,b⟩

theorem DensePiece.slice (h : DensePiece S T) (r : ℝ) :
    DensePiece (level S r) (level T r) := by
  have c : Continuous (fun x : Space => r • x) := by fun_prop
  exact ⟨h.connected.image _ c.continuousOn,
    (image_mono h.dense).trans (image_closure_subset_closure_image c)⟩

def Splits (S B C : Set Space) := S ⊆ B ∪ C ∧ ∀ x ∈ S, x ∈ B → x ∉ C
theorem Splits.mono (h : Splits S B C) (v : T ⊆ S) : Splits T B C :=
  ⟨v.trans h.1,fun _ m => h.2 _ (v m)⟩

theorem DensePiece.side (h : DensePiece S T) (b : IsClosed B) (c : IsClosed C)
    (d : Splits S B C) : T ⊆ B ∨ T ⊆ C := by
  by_cases m : (S ∩ B).Nonempty
  · left
    apply h.dense.trans
    apply closure_minimal _ b
    intro x u
    rcases d.1 u with i|i
    · exact i
    obtain ⟨y,p,q,k⟩ := isPreconnected_closed_iff.mp h.connected B C b c d.1 m ⟨x,u,i⟩
    exact (d.2 y p q k).elim
  · right
    exact h.dense.trans (closure_minimal (fun x u => (d.1 u).resolve_left
      (fun q => m ⟨x,u,q⟩)) c)

theorem wire_level (s : Wires S) (r : ℝ) : Wires (level S r) := by
  induction s with
  | nil => simp only [level,image_empty]; exact .nil
  | cons h _ ih =>
    obtain ⟨x,y,rfl⟩ := h
    have e : level (Between x y) r = Between (r • x) (r • y) := by
      unfold Between level
      rw [image_image]
      congr 1
      funext u
      rw [ray,smul_add,smul_comm r,smul_comm r]
      rfl
    rw [level,image_union,← level,e]
    exact .cons ⟨_,_,rfl⟩ ih

theorem wire_rays (s : S.Finite) (r : ℝ) : Wires (sweep S r (r+1)) := by
  induction S, s using Set.Finite.induction_on with
  | empty => rw [void]; exact .nil
  | @insert x T _ _ ih =>
    have e : sweep {x} r (r+1) = Between (r • x) ((r+1) • x) := by
      have l (u : ℝ) : ray (r • x) ((r+1) • x) u = (r+u) • x := by
        rw [ray,smul_smul,smul_smul,← add_smul]
        congr 1
        ring
      ext y
      constructor
      · rintro _h
        obtain ⟨v,i,u,⟨a,b⟩,rfl⟩ := _h
        rw [show v = x from i]
        exact ⟨u-r,⟨by linarith,by linarith⟩,by rw [l]; ring_nf⟩
      · rintro ⟨u,⟨a,b⟩,rfl⟩
        exact ⟨x,rfl,r+u,⟨by linarith,by linarith⟩,(l _).symm⟩
    rw [← singleton_union,unite,e]
    exact .cons ⟨_,_,rfl⟩ ih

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

def opposite (I : Ink) : Ink := fun i => ¬ I i

theorem Respects.opposite (d : Respects p I) : Respects p (Shell.opposite I) :=
  fun e m => not_congr (d e m)

theorem Respects.head (d : Respects (z::p) I) : Respects [z] I :=
  fun _ m => d _ (by simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at m ⊢
                     exact List.mem_append_left _ m)

theorem Respects.tail (d : Respects (z::p) I) : Respects p I :=
  fun _ m => d _ (by rw [List.flatMap_cons]; exact List.mem_append_right _ m)

theorem Respects.add (d : Respects [z] I) (s : Respects p I) : Respects (z::p) I := by
  simp only [Respects,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at *
  exact fun e m => m.elim (d e) (s e)

theorem show_join (R P : Sketch) (I : Ink) :
    showAt I (R ++ P) = showAt I R ∪ showAt I P := by
  ext x
  simp only [mem_union,shown,List.mem_append]
  grind

theorem seen_iff : x ∈ showAt I R ↔ ∃ i, I i ∧ x ∈ edge R i := by
  constructor
  · intro m
    obtain ⟨e,h,k,q⟩ := shown.mp m
    exact ⟨e.1,k,shown.mpr ⟨_,h,rfl,q⟩⟩
  · rintro ⟨i,h,m⟩
    obtain ⟨e,k,q,v⟩ := shown.mp m
    exact shown.mpr ⟨e,k,q.symm ▸ h,v⟩

def MeetsOff (M S T : Set Space) := ∃ x ∉ M, x ∈ S ∧ x ∈ T

def Separated (R : Sketch) (M : Set Space) (I : Ink) :=
  showAt I R ∩ showAt (opposite I) R ⊆ M

def Triple (R : Sketch) (w : Web) (x : Space) :=
  ∃ u ∈ w, ∀ i ∈ labels u, x ∈ edge R i

/-- Upper graph data on just one sphere. -/
structure Strands (w : Web) (R : Sketch) (V : Set Space) : Prop where
  finite : V.Finite
  vertices : ∀ x ∈ V, Triple R w x
  present : ∀ i ∈ edges w, (edge R i \ V).Nonempty
  arcs : ∀ i, DensePiece (edge R i \ V) (edge R i)
  crossing : ∀ i j, MeetsOff V (edge R i) (edge R j) → i = j

theorem Strands.sphere (s : Strands w R V) (d : Curves R) : OnSphere V := by
  intro x m
  obtain ⟨u,_,l⟩ := s.vertices x m
  exact (d.arc u.1).2 _ (l _ (by simp [labels]))

theorem Strands.sep (s : Strands w R V) (I : Ink) : Separated R V I := by
  rintro x ⟨m,h⟩
  obtain ⟨i,a,b⟩ := seen_iff.mp m
  obtain ⟨j,d,e⟩ := seen_iff.mp h
  by_contra g
  exact d (s.crossing i j ⟨_,g,b,e⟩ ▸ a)

/-- The common section at the altitude of a move. -/
def waist (R : Sketch) (Q : Board) := R ++ Q.panel ++ Q.inner

/-- Witnesses on one sphere. A continuation has a point in common with
its exterior strand. A transverse pair touches one and the same panel. -/
structure Contacts (R P G : Sketch) (M : Set Space) (z : Patch) : Prop where
  carry : ∀ e ∈ G, MeetsOff M (edge R e.1) (edge G e.1)
  anchor : ∀ e ∈ P, MeetsOff M (edge R e.1) e.2
  pair : ∀ j ∈ joins z,
    (∃ i, MeetsOff M (edge R j.1) (edge G i) ∧ MeetsOff M (edge R j.2) (edge G i)) ∨
    (∃ e ∈ P, MeetsOff M (edge R j.1) e.2 ∧ MeetsOff M (edge R j.2) e.2)

structure Mosaic (w : Web) (R : Sketch) (z : Patch) (Q : Board) (V M W : Set Space) : Prop where
  cut : Cut R z Q
  graph : Strands w R V
  wires : Wires M
  unit : OnSphere M
  upper : V ⊆ M
  lower : W ⊆ M
  faces : ∀ e ∈ Q.panel, DensePiece (e.2 \ M) e.2
  incidence : Contacts R Q.panel (push z Q.inner) M z
  separate : ∀ I, Respects [z] I → Separated (waist R Q) M I
  ridge : ∀ x ∈ M, Triple (waist R Q) (w ++ corners z ++ seams z) x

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

theorem same_at (m : MeetsOff M S T) (d : Splits (U \ M) B C)
    (l : S ⊆ U) {u v : Prop}
    (sb : u → S ⊆ B) (sc : ¬u → S ⊆ C)
    (tb : v → T ⊆ B) (tc : ¬v → T ⊆ C) : u ↔ v := by
  obtain ⟨x,a,e,f⟩ := m
  have k := d.2 x ⟨l e,a⟩
  exact ⟨fun h => by_contra fun j => k (sb h e) (tc j f),
    fun h => by_contra fun j => k (tb h f) (sc j e)⟩

def Sides (R : Sketch) (I : Ink) (B C : Set Space) :=
  showAt I R ⊆ B ∧ showAt (opposite I) R ⊆ C

theorem Sides.edge_left (d : Sides R I B C) (u : I j) : edge R j ⊆ B :=
  fun _ m => d.1 (seen_iff.mpr ⟨_,u,m⟩)

theorem Sides.edge_right (d : Sides R I B C) (u : ¬I j) : edge R j ⊆ C :=
  fun _ m => d.2 (seen_iff.mpr ⟨_,u,m⟩)

theorem Contacts.lock (h : Contacts R P G M z) (s : Splits (showAt all R \ M) B C)
    (r : Sides R I B C) (g : Sides G J B C)
    (pan : ∀ e ∈ P, e.2 ⊆ B ∨ e.2 ⊆ C) :
    Respects [z] I ∧ Sides P I B C ∧ ∀ e ∈ G, I e.1 ↔ J e.1 := by
  have bot {i j : ℕ} (m : MeetsOff M (edge R i) (edge G j)) : I i ↔ J j :=
    same_at m s (sub _ _) r.edge_left r.edge_right g.edge_left g.edge_right
  have face {i : ℕ} {e : ℕ × Set Space} (u : e ∈ P)
      (m : MeetsOff M (edge R i) e.2) : I i ↔ e.2 ⊆ B :=
    same_at m s (sub _ _) r.edge_left r.edge_right id (pan e u).resolve_left
  refine ⟨?_,⟨?_,?_⟩,fun e m => bot (h.carry _ m)⟩
  · intro j a
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at a
    rcases h.pair j a with ⟨i,u,v⟩|⟨e,w,u,v⟩
    · exact (bot u).trans (bot v).symm
    · exact (face w u).trans (face w v).symm
  · intro x m
    obtain ⟨e,q,y,v⟩ := shown.mp m
    exact (face q (h.anchor _ q)).mp y v
  · intro x m
    obtain ⟨e,q,y,v⟩ := shown.mp m
    exact (pan _ q).resolve_left (fun b => y ((face q (h.anchor _ q)).mpr b)) v

/-- A cut separates a labelled body exactly when it separates the
equivalence classes generated by the identifications in its history. -/
def below (A : Tape) (Z : Set Space) (r : ℝ) :=
  openPart A Z ∩ {x | size x < r}

def Always (p : Path) (w : Web) (x : Space) (A : Tape) :=
  ∀ f : ℕ → ℕ, Tait w f → Passes p f → ∀ k < 3, x ∈ region A (fun i => f i = k)

structure Division (w : Web) (p : Path) (R : Sketch) (A : Tape)
    (V Z : Set Space) (r : ℝ) : Prop where
  pos : 0 < r
  sheet : ∀ I, Respects p I → Sheet r (region A I) (showAt I R)
  wires : Wires Z
  inside : Z ⊆ region A all
  rim : ∀ x, size x = 1 → (r • x ∈ Z ↔ x ∈ V)
  apart : ∀ I, Respects p I → region A I ∩ region A (opposite I) ⊆ Z
  tricolor : ∀ x ∈ Z, Always p w x A
  partition : ∀ B C, IsClosed B → IsClosed C → Splits (below A Z r) B C →
    ∃ I, Respects p I ∧ region A I ⊆ B ∧ region A (opposite I) ⊆ C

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

theorem total (p : Path) : Respects p all := fun _ _ => Iff.rfl

theorem respects_color {f : ℕ → ℕ} (h : Passes p f) (k : ℕ) :
    Respects p (fun i => f i = k) := by
  intro e m
  obtain ⟨z,u,t⟩ := List.mem_flatMap.mp m
  exact iff_of_eq (congrArg (· = k) (h z u e t))

/-- At the bottom there is exactly one label. The radial intervals
through the origin connect all points below the first level. -/
theorem cone_piece (d : OnSphere S) :
    DensePiece (cone S ∩ {x | size x < 1}) (cone S) := by
  let G (x : Space) := (fun u : ℝ => u • x) '' Ico (0:ℝ) 1
  have a (x) : IsPreconnected (G x) :=
    isPreconnected_Ico.image _ (show Continuous (fun u : ℝ => u • x) by fun_prop).continuousOn
  have b (x) : (0 : Space) ∈ G x := ⟨0,⟨le_rfl,zero_lt_one⟩,zero_smul _ _⟩
  have e : cone S ∩ {x | size x < 1} = ⋃ i : S, G i.val := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨⟨y,k,u,h,rfl⟩,m⟩
      change size (u • y) < 1 at m
      rw [radial (d y k) h.1] at m
      exact ⟨⟨y,k⟩,u,⟨h.1,m⟩,rfl⟩
    · rintro ⟨y,u,h,rfl⟩
      exact ⟨⟨_,y.property,u,⟨h.1,h.2.le⟩,rfl⟩,
        (radial (d _ y.property) h.1).trans_lt h.2⟩
  rw [e]
  refine ⟨isPreconnected_iUnion ⟨0,mem_iInter.mpr fun _ => b _⟩ (fun _ => a _),?_⟩
  rintro _ ⟨x,m,u,v,rfl⟩
  apply closure_mono (subset_iUnion (fun i : S => G i.val) ⟨x,m⟩)
  have con : Continuous (fun t : ℝ => t • x) := by fun_prop
  exact image_closure_subset_closure_image con ⟨u,by rwa [closure_Ico zero_ne_one],rfl⟩

def TraceLabels (p : Path) (R : Sketch) (A : Tape) :=
  ∀ I J : Ink, (∀ e ∈ R, I e.1 ↔ J e.1) → Respects p I →
    Respects p J ∧ region A I = region A J

theorem TraceLabels.bottom (G : Sketch) : TraceLabels [] G ⟨[],G⟩ := by
  intro I J a _
  have v : showAt I G = showAt J G := by
    ext; simp only [shown]; grind
  exact ⟨by simp [Respects],congrArg cone v⟩

theorem Strands.track (s : Strands w R V) (d : Stamped w A) (a : Complete w b₀ p) :
    TraceLabels p R A := by
  intro I J l h
  have eq (i) (u : i ∈ edges w) : I i ↔ J i := by
    obtain ⟨x,m,_⟩ := s.present i u
    obtain ⟨e,f,g,_⟩ := shown.mp m
    rw [← show e.1 = i from g]
    exact l _ f
  constructor
  · intro y m
    rw [← eq _ (a.labels.1 y m).1,← eq _ (a.labels.1 y m).2]
    exact h _ m
  · ext x
    rw [d.read,d.read]
    exact exists_congr fun i => and_congr_left' (eq _ i.property)

theorem single_cap (d : Curves G) (u : ∀ e ∈ G, e.1 = n) :
    Division [] [] G ⟨[],G⟩ ∅ ∅ 1 := by
  refine ⟨zero_lt_one,fun I _ => seed (d.part I).1 (d.part I).2,.nil,empty_subset _,?_,?_,
    by simp,?_⟩
  · simp
  · intro I _
    have nil {J : Ink} (k : ¬J n) : region ⟨[],G⟩ J = ∅ := by
      have e : showAt J G = ∅ := by
        ext x; simp only [shown,mem_empty_iff_false,iff_false]; grind
      change cone (showAt J G) = _
      rw [e,cone,void]
    by_cases h : I n
    · rw [nil (J:=opposite I) (not_not.mpr h),inter_empty]
    · rw [nil h,empty_inter]
  · intro B C b c m
    have t : below ⟨[],G⟩ ∅ 1 = cone (showAt all G) ∩ {x | size x < 1} := by
      rw [below,openPart,sdiff_empty]; rfl
    rw [t] at m
    have e : region ⟨[],G⟩ (fun _ => False) = ∅ := by
      have l : showAt (fun _ => False) G = ∅ := by ext; simp [shown]
      change cone (showAt (fun _ => False) G) = _
      rw [l,cone,void]
    rcases (cone_piece (d.part all).2).side b c m with h|h
    · refine ⟨all,total _,h,?_⟩
      have f : opposite all = fun _ => False := by ext; simp [opposite,all]
      rw [f,e]; simp
    · refine ⟨fun _ => False,by simp [Respects],e.subset.trans (empty_subset _),?_⟩
      have f : opposite (fun _ => False) = all := by ext; simp [opposite,all]
      rw [f]; exact h

end
end JFlat.Disk.Unbounded.Shell
