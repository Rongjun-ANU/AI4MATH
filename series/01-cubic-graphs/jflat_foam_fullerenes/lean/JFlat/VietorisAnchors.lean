/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.VietorisMesh
import JFlat.VietorisSample

/-! A neighborhood of a point misses every closed piece not containing
that point. Compactness yields finitely many centers for the small
words. More centers allow an arbitrarily accurate return map. -/

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
noncomputable section
open Set Topology Rays
open scoped Classical

variable {x y z : XYZ} {r t δ ε R : ℝ} {S T : Piece} {v w q : Word} {L : List Piece}

open Nerve (total)
open Intrinsic (total_iff meet_iff)

def Blocks (L : List Piece) := ∀ P ∈ L, Block P

theorem compact_total (h : Blocks L) : IsCompact (total L) := by
  induction L with
  | nil => exact isCompact_empty
  | cons A L ih =>
    exact (h A (by simp)).1.union (ih (fun a k => h a (by simp [k])))

def star (L : List Piece) (x : XYZ) (r : ℝ) :=
  Metric.ball x r ∩ ⋂ P ∈ L.toFinset.filter (fun P => x ∉ P), Pᶜ

theorem open_star (b : Blocks L) (x : XYZ) (r : ℝ) : IsOpen (star L x r) := by
  apply Metric.isOpen_ball.inter
  exact isOpen_biInter_finset fun P h =>
    (b P (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)).1.isClosed.isOpen_compl

theorem star_self (L : List Piece) (x : XYZ) (e : 0 < r) : x ∈ star L x r := by
  refine ⟨Metric.mem_ball_self e,mem_iInter₂.mpr fun P i => ?_⟩
  exact (Finset.mem_filter.mp i).2

theorem star_mem (h : y ∈ star L x r) (j : S ∈ L) (m : y ∈ S) : x ∈ S := by
  by_contra k
  exact (mem_iInter₂.mp h.2 S (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr j,k⟩)) m

theorem centers (b : Blocks L) (e : 0 < t) :
    ∃ r > 0, ∃ q : Word, InSet q (total L) ∧
      ∀ w, Small (total L) r w → w ≠ [] → ∃ x ∈ q, InSet w (star L x t) := by
  let S := total L
  let f (x : S) := star L x.val t
  have c : S ⊆ ⋃ x : S, f x := fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,star_self L x e⟩
  obtain ⟨u,j⟩ := (compact_total b).elim_finite_subcover f (fun _ => open_star b _ _) c
  have g : S ⊆ ⋃ i : u, f i.val := by
    intro x h
    obtain ⟨y,m,k⟩ := mem_iUnion₂.mp (j h)
    exact mem_iUnion.mpr ⟨⟨y,m⟩,k⟩
  obtain ⟨δ,a,p⟩ := lebesgue_number_lemma_of_metric (compact_total b)
    (fun _ => open_star b _ _) g
  refine ⟨δ/2,by positivity,(u.image Subtype.val).toList,?_,?_⟩
  · intro x k
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp k)
    exact y.property
  intro w h n
  obtain ⟨i,l⟩ := p (w.head n) (h.1 _ (List.head_mem n))
  refine ⟨i.val.val,Finset.mem_toList.mpr (Finset.mem_image_of_mem _ i.property),?_⟩
  exact fun y m => l (Metric.mem_ball.mpr
    ((h.2 _ m _ (List.head_mem n)).trans_lt (by linarith)))

structure Choice (L : List Piece) (r t δ : ℝ) (q : Word) (p : Word → XYZ) : Prop where
  uniq : q.Nodup
  inside : InSet q (total L)
  covers : ∀ w, Small (total L) r w → w ≠ [] →
    p w ∈ q ∧ ∀ x ∈ w, ∀ P ∈ L, x ∈ P → p w ∈ P
  close : ∀ w, Small (total L) δ w → ∀ x ∈ w, dist (p w) x ≤ t

theorem choose_radius (b : Blocks L) :
    ∃ r > 0, ∀ t > 0, ∃ δ > 0, δ ≤ r ∧ ∃ q p, Choice L r t δ q p := by
  obtain ⟨r,a,u,i,k⟩ := centers b zero_lt_one
  refine ⟨r,a,?_⟩
  intro t e
  obtain ⟨s,h,v,j,m⟩ := centers b e
  let q := (u ++ v).dedup
  let δ := min r s
  have g (w) : ∃ x : XYZ,
      (Small (total L) r w → w ≠ [] → x ∈ q ∧ ∀ y ∈ w, ∀ P ∈ L, y ∈ P → x ∈ P) ∧
      (Small (total L) δ w → ∀ y ∈ w, dist x y ≤ t) := by
    by_cases n : w = []
    · exact ⟨0,by simp [n]⟩
    by_cases z : Small (total L) δ w
    · obtain ⟨x,d,l⟩ := m w (z.mono (min_le_right ..)) n
      exact ⟨x,fun _ _ => ⟨by simp [q,d],fun _ u _ => star_mem (l _ u)⟩,
        fun _ y a => (dist_comm x y).le.trans (Metric.mem_ball.mp (l _ a).1).le⟩
    by_cases f : Small (total L) r w
    · obtain ⟨x,d,l⟩ := k w f n
      exact ⟨x,fun _ _ => ⟨by simp [q,d],fun _ u _ => star_mem (l _ u)⟩,fun h => (z h).elim⟩
    exact ⟨0,fun h => (f h).elim,fun h => (z h).elim⟩
  choose p l using g
  refine ⟨δ,lt_min a h,min_le_left ..,q,p,List.nodup_dedup _,?_,fun w => (l w).1,
    fun w => (l w).2⟩
  intro x y
  exact (List.mem_append.mp (List.mem_dedup.mp y)).elim (i _) (j _)

variable {p : Word → XYZ}

theorem Choice.hits (a : 0 < r) (k : Choice L r t δ q p) : Hits q univ L := by
  rintro M h n ⟨x,b⟩
  have l := (meet_iff.mp b).2
  have i : x ∈ total L :=
    total_iff.mpr ⟨M.head n,h.subset (List.head_mem n),l _ (List.head_mem n)⟩
  obtain ⟨s,m⟩ := k.covers [x] (by simp [Small,InSet,MeshBound,i,a.le]) (by simp)
  exact ⟨_,s,meet_iff.mpr ⟨trivial,fun P b => m x (by simp) P (h.subset b) (l P b)⟩⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
