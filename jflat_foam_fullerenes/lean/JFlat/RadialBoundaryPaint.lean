/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialBoundaryParts

/-! Legal paint on the flattened, collared half uses only its actual
regular components, the incident colors along each singular point, and
the labels on the new lid. -/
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
open Spherical.Fixed (Components atom)
open Extension (flatten)
variable {R : Sketch} {w : Web} {p : Path} {b : Bool} {A : Tape} {V Z : Set Space}
  {c : Paint} {k : ℕ} {C : Camera (radius p)}

def Painted (w : Web) (p : Path) (R : Sketch) (A : Tape) (Z : Set Space)
    (C : Camera (radius p)) (c : Paint) (f : Components (C.collared (openPart A Z)) → ℕ) :=
  (∀ i, f i < 3) ∧
  (∀ y ∈ C.collared Z, ∀ k < 3, y ∈ nearColor f k) ∧
  (∀ i : Label w, ∀ u ∈ C.diagram (rimAt R p i),
    ∀ m : atLevel u 4 ∈ C.collared (openPart A Z), f (atom m) = hue c i.val)

namespace Lift
variable (D : StackProof w b p R A V Z)
  (H : C.Fits (region A all) (rim R p all))
  {f : Components (C.collared (openPart A Z)) → ℕ}

def pull (H : C.Fits (region A all) (rim R p all))
    (f : Components (C.collared (openPart A Z)) → ℕ) := f ∘ C.parts (source H Z)

include H in
theorem same (m : x ∈ openPart A Z) (n : y ∈ C.collared (openPart A Z))
    (e : C.map x = flatten 3 y) : pull H f (atom m) = f (atom n) :=
  congrArg f (C.at_point (source H Z) m n e)

theorem raised {t : ℝ} (a : 3 ≤ t) (h : PL.up (C.map x) = 3) :
    C.map x = flatten 3 (atLevel (xy (C.map x)) t) := by
  change C.map x = atLevel (xy (C.map x)) (min t 3)
  rw [min_eq_right a,← h]
  rfl

theorem lift_point {t : ℝ} (a : 3 ≤ t) (u : t ≤ 4) (h : PL.up (C.map x) = 3)
    (m : x ∈ S) : atLevel (xy (C.map x)) t ∈ C.collared S :=
  ⟨show t ≤ 3+1 by linarith, x,m,raised a h⟩

include D H

theorem boundary (i : Label w) (m : x ∈ rimAt R p i) : PL.up (C.map x) = 3 :=
  (labels D.toRealization H i).2.2 _ m

theorem recover (t : Exhaust.Tait w (hue c)) (q : Painted w p R A Z C c f) :
    Legal w p R A Z c (pull H f) := by
  apply (D.agrees t).mpr
  intro i
  obtain ⟨x,r,n⟩ := D.visible i
  have m : x ∈ openPart A Z := ⟨region_sub _ _ (D.rim_class i r),n⟩
  have h := boundary D H i r
  rw [D.top_label m i r]
  exact (same H m (lift_point (by norm_num) le_rfl h m) (raised (by norm_num) h)).trans
    (q.2.2 i _ ⟨_,⟨_,r,rfl⟩,rfl⟩ _)

theorem high_near (t : Exhaust.Tait w (hue c)) (q : Legal w p R A Z c (pull H f))
    (n : y ∈ C.collared Z) (l : 3 ≤ PL.up y) (hk : k < 3) :
    y ∈ nearColor f k := by
  obtain ⟨u,x,m,e⟩ := n
  rw [Extension.flatten,min_eq_right l] at e
  obtain ⟨v,hv,rfl⟩ := H.iff_top.mpr ⟨D.parts.inside m,congrArg PL.up e⟩
  have j := (D.parts.rim _ ((D.wires.part all).2 v hv)).mp m
  obtain ⟨z,wz,bz⟩ := D.graph.vertices v j
  obtain ⟨i,hi,ci⟩ := pigment_on_ridge D.path t (D.passing t ((D.agrees t).mp q))
    (List.mem_append_left _ wz) hk
  let a : Label w := ⟨i,edge_iff.mpr ⟨z,wz,hi⟩⟩
  let E := level (edge R i \ V) (radius p)
  have inc : E ⊆ rimAt R p a := image_mono sdiff_subset
  have s : E ⊆ solid (radius p) := inc.trans
    ((rim_sub (· = a.val)).trans (H.sub.trans H.inside))
  let G := fun z => atLevel (xy (C.map z)) (PL.up y)
  have cont : ContinuousOn G (closure E) := by
    have k := C.cont.mono (closure_minimal s (compact_solid _).isClosed)
    exact k.fst.prodMk (k.snd.fst.prodMk continuousOn_const)
  have map : MapsTo G E
      {z | ∃ r : z ∈ C.collared (openPart A Z), f (atom r) = k} := by
    intro z d
    have r := inc d
    have g : z ∉ Z := by
      obtain ⟨v,⟨o,b⟩,rfl⟩ := d
      exact fun h => b ((D.parts.rim _ ((D.wires.arc _).2 _ o)).mp h)
    have w : z ∈ openPart A Z := ⟨region_sub _ _ (D.rim_class a r),g⟩
    have h := boundary D H a r
    have point := lift_point l (show PL.up y ≤ 4 by linarith) h w
    exact ⟨point,(same H w point (raised l h)).symm.trans ((q.2.2 a _ r w).trans ci)⟩
  have d : radius p • v ∈ closure E :=
    ((D.graph.arcs i).slice (radius p)).dense ⟨_,bz _ hi,rfl⟩
  have r := map.closure_of_continuousOn cont d
  have q' : C.map (radius p • v) = atLevel (xy y) 3 := e
  unfold G at r
  rw [q'] at r
  exact r

theorem agrees (t : Exhaust.Tait w (hue c)) :
    Painted w p R A Z C c f ↔ Legal w p R A Z c (pull H f) := by
  refine ⟨recover D H t,?_⟩
  intro q
  refine ⟨?_,?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := (C.parts (source H Z)).surjective j
    exact q.1 i
  · intro y n k hk
    rcases le_total 3 (PL.up y) with l|l
    · exact high_near D H t q n l hk
    obtain ⟨_,x,m,e⟩ := n
    rw [Extension.fixed l] at e
    rw [← e]
    exact C.near (source H Z) f k (q.2.1 _ m k hk)
  · rintro i _ ⟨_,⟨x,r,rfl⟩,rfl⟩ n
    obtain ⟨_,z,m,e⟩ := n
    have h := raised (t := 4) (by norm_num) (boundary D H i r)
    have b := H.inside (region_sub _ _ (D.rim_class i r))
    have eq := C.inj (source H Z m) b (e.trans h.symm)
    subst z
    exact (same H m (lift_point (by norm_num) le_rfl (boundary D H i r) m) h).symm.trans
      (q.2.2 i _ r m)

def colors (D : StackProof w b p R A V Z) (H : C.Fits (region A all) (rim R p all))
    (t : Exhaust.Tait w (hue c)) :
    {f // Painted w p R A Z C c f} ≃ {g // Legal w p R A Z c g} :=
  Equiv.subtypeEquiv ((C.parts (source H Z)).symm.arrowCongr (Equiv.refl _))
    (fun _ => agrees D H t)

def identify (D : StackProof w b p R A V Z) (H : C.Fits (region A all) (rim R p all))
    (t : Exhaust.Tait w (hue c)) (ds : List ℕ) :
    Fin (Roots.record ds (Cells.readCells p c)).length ≃ {f // Painted w p R A Z C c f} :=
  (D.identify t ds).trans (colors D H t).symm

theorem extension (t : Exhaust.Tait w (hue c)) :
    Passes p (hue c) ↔ ∃! f, Painted w p R A Z C c f := by
  rw [D.extension t]
  exact (Equiv.existsUnique_congr ((C.parts (source H Z)).symm.arrowCongr (Equiv.refl _))
    (fun _ => agrees D H t)).symm

theorem retained (t : Exhaust.Tait w (hue c)) (q : Painted w p R A Z C c f) (k : ℕ) :
    Spherical.Fixed.band f (· ≠ k) = C.collared (sectionSet A c k) := by
  let _ := finite D H
  have a := (D.agrees t).mp (recover D H t q)
  have s : sectionSet A c k ⊆ region A all := region_sub _ _
  have p := C.poly (D.marked.flat (retain c k)) (s.trans H.inside)
  have g : IsClosed (C.collared (sectionSet A c k)) :=
    (isClosed_le (show Continuous PL.up by unfold PL.up; fun_prop) continuous_const).inter
      ((PL.Cone.uniform p 0).1.isClosed.preimage (Extension.continuous 3))
  apply Subset.antisymm
  · rw [← Spherical.Fixed.closure_chosen]
    apply closure_minimal _ g
    rintro y ⟨m,h⟩
    obtain ⟨b,x,r,e⟩ := m
    have n : pull H f (atom r) ≠ k := by
      rw [same H r (show y ∈ C.collared (openPart A Z) from ⟨b,_,r,e⟩) e]
      exact h
    exact ⟨b,x,(D.read a r k).mpr n,e⟩
  · intro y h
    by_cases v : y ∈ C.collared Z
    · exact singular_in (q.2.1 y v) k
    have m : y ∈ C.collared (openPart A Z) := (regular D H).subset ⟨C.mono s h,v⟩
    rw [Spherical.Fixed.mem_band m inter_subset_left]
    refine ⟨m,?_⟩
    obtain ⟨x,r,e⟩ := m.2
    obtain ⟨z,u,d⟩ := h.2
    have j := C.inj (H.inside (s u)) (source H Z r) (d.trans e.symm)
    subst z
    rw [← same H (f := f) r m e]
    exact (D.read a r k).mp u

theorem euler (t : Exhaust.Tait w (hue c)) (q : Painted w p R A Z C c f) (hk : k < 3) :
    Measure 3 (char (Spherical.Fixed.band f (· ≠ k))) (Disk.euler p c k) := by
  rw [retained D H t q]
  have a := D.passing t ((D.agrees t).mp (recover D H t q))
  exact (section_count D.toRealization H t a hk).2

theorem degree (t : Exhaust.Tait w (hue c)) (h : Passes p (hue c)) (ds : List ℕ) :
    (Word.mk p ds).deg = 2 * (ds.sum : ℤ) - 2 * Sweep.euler (C.collared (region A all)) -
      Sweep.euler (C.collared Z) := by
  rw [(C.collar_euler (covered H.flat) H.inside).2,
    (C.collar_euler (covered D.parts.wires.poly) (D.parts.inside.trans H.inside)).2]
  exact D.degree t h ds

end Lift
end
end JFlat.Disk.Unbounded.Shell.Boundary
