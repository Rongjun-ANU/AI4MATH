/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellCutClass
import JFlat.ShellMotionWebSupport
import JFlat.ShellRawValue

/-! Proposition 5.1 on the generic-cut quotient. The calculation is
independent of the cut charts, of the representatives and of the
simultaneous motion of the finite set of regular dots. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z T U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]

namespace WebObject
open Scene.Straighten
variable {G H I J : Oriented} {a b : Scene}

namespace Cut

theorem support_iff :
    Scene.SupportCut a G.forget.val H.forget.val ↔ Actual G H a :=
  Scene.supportCut_iff G.forget.property H.forget.property

theorem equal_iff (p : Actual G H a) (q : Actual G H b) :
    mk p = mk q ↔ Scene.SupportMotion a b :=
  (Cut.exact p q).trans (Scene.ClosedCut.motion p q)

abbrev Generic (G H : Oriented) :=
  {a : Scene // Scene.SupportCut a G.forget.val H.forget.val}

def isotopic (x y : Generic G H) := Scene.SupportMotion x.val y.val

abbrev GenericClass (G H : Oriented) := Quot (@isotopic G H)

def identify (G H : Oriented) : GenericClass G H ≃ Hom G H where
  toFun := Quot.lift (fun a => mk (support_iff.mp a.property))
    (fun _ _ m => (equal_iff _ _).mpr m)
  invFun := Quot.lift (fun x => Quot.mk isotopic ⟨x.val,support_iff.mpr x.property.2⟩)
    (fun x y m => Quot.sound ((Scene.ClosedCut.motion x.property.2 y.property.2).mp m))
  left_inv x := by induction x using Quot.inductionOn; rfl
  right_inv x := by induction x using Quot.inductionOn; rfl

def genericHalf (G : Oriented) (e : G.support = Prescribed.view P all) :
    FullClass P G.vertices ≃ GenericClass empty G :=
  (half G e).trans (identify empty G).symm

def coordinate (e : G.support = Prescribed.view P all)
    (w : Web) (c : Paint) (s : Specialization K) (X : Hom empty G) : K :=
  evaluation e w c s (forget X)

theorem coordinate_half (e : G.support = Prescribed.view P all)
    (w : Web) (c : Paint) (s : Specialization K) (A : Representative P G.vertices) :
    coordinate e w c s (half G e (Quot.mk full A)) = A.value w c s := by
  rw [coordinate,forget_half,evaluation_mk]

theorem coordinate_mk (e : G.support = Prescribed.view P all)
    (w : Web) (c : Paint) (s : Specialization K) (p : Actual empty G a) :
    coordinate e w c s (mk p) = (Raw.onScene p.inSlab.foam).value P w c s := by
  obtain ⟨A,h⟩ := model (mk p) e
  obtain ⟨q,i⟩ := half_mk e A
  have t := (Cut.exact p q).mp (h.symm.trans i)
  have l := (Scene.related_iff_simultaneous p.inSlab.foam.distinct q.inSlab.foam.distinct).mpr t
  rw [← h,coordinate_half,Raw.value_at p.inSlab.foam A l]

def genericCoordinate (e : G.support = Prescribed.view P all)
    (w : Web) (c : Paint) (s : Specialization K) (X : GenericClass empty G) :=
  coordinate e w c s (identify empty G X)

theorem on_support (e : G.support = Prescribed.view P all)
    (w : Web) (c : Paint) (s : Specialization K) (x : Generic empty G) :
    genericCoordinate e w c s (Quot.mk isotopic x) =
    (Raw.onScene (support_iff.mp x.property).inSlab.foam).value P w c s :=
  coordinate_mk e w c s (support_iff.mp x.property)

theorem on_half (e : G.support = Prescribed.view P all)
    (w : Web) (c : Paint) (s : Specialization K) (A : Representative P G.vertices) :
    genericCoordinate e w c s (genericHalf G e (Quot.mk full A)) = A.value w c s := by
  rw [genericCoordinate,genericHalf,Equiv.trans_apply,Equiv.apply_symm_apply,coordinate_half]

open Exhaust Cells Splice

def Result (e : G.support = Prescribed.view P all) (w : Web) (p : Path) :=
  ∀ ds ∈ dots (p.countP fun z => z.r.length == 2),
    ∃ A : Representative P G.vertices, ∃ r : Actual empty G (scene A),
      A.marks.length = ds.sum ∧
      (∃ F Z, Extension P G.vertices A.support A.seams A.regular F Z ∧
        CellularModel P G.vertices A.support A.seams F Z) ∧
      Nonempty (Unbounded.Piece w p ≃ Components A.regular) ∧
      ∀ f, Tait w f → ∃ c, (∀ i ∈ edges w, hue c i = f i) ∧
        (Passes p f ↔ ∃! g, Color w P A.regular A.seams c g) ∧
        (Passes p f → (Word.mk p ds).deg = degree (mk r)) ∧
        (∀ g, Color w P A.regular A.seams c g → ∀ k < 3,
          Sweep.euler (Spherical.Fixed.band g (· ≠ k)) = Disk.euler p c k) ∧
        ∀ {K : Type} [Field K] (s : Specialization K),
          let v := coordinate e w c s (mk r)
          v = s.coordinate p c ds ∧
          (Passes p f → v = s.product c p ds) ∧ (¬Passes p f → v = 0)

theorem result (e : G.support = Prescribed.view P all) {w : Web} {p : Path}
    (h : Slab.Formula homeoEuler P w p G.vertices) : Result e w p := by
  intro ds m
  obtain ⟨A,u,v,i,t⟩ := h ds m
  obtain ⟨r,j⟩ := half_mk e A
  refine ⟨A,r,u,v,i,?_⟩
  intro f y
  obtain ⟨c,o,q,d,l,k⟩ := t f y
  refine ⟨c,o,q,?_,l,?_⟩
  · intro a
    rw [degree_mk,Scene.degree]
    simpa only [scene,List.length_map] using d a
  intro K inst s
  dsimp only
  rw [← j,coordinate_half]
  exact k s

variable {o : Directed.Order} {w : Web} {p : Path} {b : Bool} {R : Sketch} {h : ℝ}

theorem realization (ds : Atlas.Triangulation) (s : Atlas.Separation o)
    (nb : b = true → Atlas.Cyclic o ∧ Atlas.Collars o) (d : Prescribed.PlaneDrawing P w G.vertices)
    (e : G.support = Prescribed.view P all)
    (m : Prescribed.Positioned h P R) (u : Curves R) (v : Uses w R)
    (k : Directed.Compatible o w R (Prescribed.put h '' G.vertices)) (j : History w b p) :
    Result e w p :=
  result e (isotopy_formula ds s nb d m u v k j)

theorem proposition_5_1 (ds : Atlas.Triangulation) (s : Atlas.Separation o)
    (nb : b = true → Atlas.Cyclic o ∧ Atlas.Collars o) (d : Prescribed.PlaneDrawing P w W)
    (m : Prescribed.Positioned h P R) (u : Curves R) (v : Uses w R)
    (k : Directed.Compatible o w R (Prescribed.put h '' W)) (j : History w b p) :
    ∃ G : Oriented, ∃ e : G.support = Prescribed.view P all, G.vertices = W ∧ Result e w p := by
  let G := present (orient d j.start.loopless).some
  exact ⟨G,rfl,rfl,realization (G:=G) ds s nb d rfl m u v k j⟩

theorem word_exists (n : ℕ) : ∃ d, d ∈ dots n := by
  induction n with
  | zero => exact ⟨[0],by simp [dots]⟩
  | succ n ih =>
    obtain ⟨d,h⟩ := ih
    rw [dots]
    exact ⟨0::d,List.mem_flatMap.mpr ⟨0,by simp,List.mem_map.mpr ⟨d,h,rfl⟩⟩⟩

theorem Result.admits {e : G.support = Prescribed.view P all} (h : Result e w p) :
    Admits G := by
  obtain ⟨d,t⟩ := word_exists (p.countP fun z => z.r.length == 2)
  obtain ⟨_,r,_⟩ := h d t
  exact admit_empty.next (forget (mk r))

theorem Result.all_arrows {e : G.support = Prescribed.view P all} (h : Result e w p)
    (H : Oriented) : Function.Bijective (@forget G H) :=
  (equivalence h.admits H).bijective

/-- One boundary and one lift suffice for every completed history,
including histories that start with a smoothing. -/
theorem plane_realization (ds : Atlas.Triangulation) (s : Atlas.Separation o)
    (c : Atlas.Cyclic o) (nb : Atlas.Collars o)
    (d : Prescribed.PlaneDrawing P w W) (u : Unlooped w) :
    ∃ G : Oriented, ∃ e : G.support = Prescribed.view P all, G.vertices = W ∧
      ∃ h, Prescribed.Positioned h P (Prescribed.raise h P) ∧
        Prescribed.large h '' Prescribed.lens.diagram (Prescribed.put h '' W) = W ∧
        (Directed.Compatible o w (Prescribed.raise h P) (Prescribed.put h '' W) →
          ∀ b p, History w b p → Result e w p) := by
  let G := present (orient d u).some
  obtain ⟨h,m,f,k⟩ := Atlas.plane ds s c nb d
  exact ⟨G,rfl,rfl,h,m,f,fun l _ _ j => result (G:=G) rfl (on_full homeoEuler (k l _ _ j).1)⟩

end Cut

end WebObject

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
