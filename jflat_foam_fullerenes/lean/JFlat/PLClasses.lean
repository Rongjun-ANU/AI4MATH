/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.AffinePieces
import JFlat.RefinementLaw

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Rays MarkedInput
open scoped Classical

/-! The ordinary class descends under stratified PL ambient
isotopies relative to the lid and changes of triangulation.
For the PL condition we need affine charts only on the source
support at the last time. -/

variable {w : Web} {V : View w} {A B : Drawing V}

def stationary (s : A.mesh.support = B.mesh.support)
    (r : A.mesh.regular = B.mesh.regular) (e : A.height = B.height) : Reembed A B where
  map := Homeomorph.refl _
  support := by simpa using s
  regular := by simpa using r
  lid := by intro; simp [e]

structure Motion (h : Reembed A B) where
  atTime : ℝ → XYZ ≃ₜ XYZ
  forward : Continuous (fun p : ℝ × XYZ => atTime p.1 p.2)
  inverse : Continuous (fun p : ℝ × XYZ => (atTime p.1).symm p.2)
  start : ∀ x, atTime 0 x = x
  finish : atTime 1 = h.map
  fixed : ∀ t ∈ Icc (0:ℝ) 1, ∀ u, atTime t (PL.atLevel u (A.height + 1)) =
    PL.atLevel u (A.height + 1)

/-- Dots can move on their corresponding regular components. -/
def Move (A B : Drawing V) := ∃ h : Reembed A B,
  h.dotted ∧ Nonempty (Motion h) ∧ Nonempty (Piecewise h)

theorem change_of_mesh (s : A.mesh.support = B.mesh.support)
    (r : A.mesh.regular = B.mesh.regular) (e : A.height = B.height)
    (d : (stationary s r e).dotted) : Move A B := by
  refine ⟨stationary s r e,d,⟨fun _ => Homeomorph.refl _,continuous_snd,
    continuous_snd,fun _ => rfl,rfl,fun _ _ _ => rfl⟩,⟨A.mesh.pieces,?_,?_,?_,?_⟩⟩
  · intro x
    have k : A.mesh.signed.map Prod.fst = A.mesh.pieces := by
      simp [Mesh.signed,Mesh.pieces,Function.comp_def]
    rw [← k,List.map_map]
    exact congrFun A.mesh.once x
  · exact fun U u => ⟨U,u,subset_rfl⟩
  · intro U u
    have k : A.mesh.signed.map Prod.fst = A.mesh.pieces := by
      simp [Mesh.signed,Mesh.pieces,Function.comp_def]
    rw [← k] at u
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp u
    exact ⟨_,A.mesh.simple _ m⟩
  · exact fun _ _ => ⟨LinearEquiv.refl ℝ _,0,fun x _ => (add_zero x).symm⟩

abbrev PLClass (V : View w) := Quot (Move (V:=V))

variable {a : Input} (G : Geometry a) (k : AtRim V) {b : Bool} (p : (w,b) ∈ Disk.marked)

theorem Move.refines (e : Move A B) : Refines A B := by
  obtain ⟨h,m,_,⟨l⟩⟩ := e
  exact ⟨h,m,⟨l.subdivide⟩⟩

theorem Move.fixed (e : Move A B) : A.body.degree = B.body.degree ∧ A.state G k p = B.state G k p :=
  (register_drawings G k p).2 A B (.rel _ _ e.refines)

def PLClass.degree : PLClass V → ℤ :=
  Quot.lift (fun A : Drawing V => A.body.degree) (by
    rintro A B ⟨h,m,_,⟨l⟩⟩
    exact l.subdivide.degree m)

abbrev states (G : Geometry a) (V : View w) (p : (w,b) ∈ Disk.marked) :=
  (Foam.boundary G V (Exhaust.all_eight p)).State

def PLClass.state : PLClass V → states G V p :=
  Quot.lift (fun A : Drawing V => A.state G k p) (fun _ _ e => (e.fixed G k p).2)

theorem PLClass.pair (A : Drawing V) (Y : Foam G V) :
    (Foam.boundary G V (Exhaust.all_eight p)).inspect
      (PLClass.state G k p (Quot.mk _ A)) Y =
      ((A.incoming G k).sheet Y (Exhaust.all_eight p)).ordinary := by
  exact congrFun ((Foam.boundary G V (Exhaust.all_eight p)).close_gen (A.incoming G k)) Y

variable {C : Boundary} (D : Saddle (Foam.boundary G V (Exhaust.all_eight p)) C)

def PLClass.sew (X : PLClass V) : C.State := D.induced (X.state G k p)

theorem PLClass.sew_mk (A : Drawing V) :
    PLClass.sew G k p D (Quot.mk _ A) = C.classOf (C.gen (D.glue (A.incoming G k))) := by
  change D.induced ((Foam.boundary G V (Exhaust.all_eight p)).classOf
    ((Foam.boundary G V (Exhaust.all_eight p)).gen (A.incoming G k))) = _
  rw [D.induced_class]
  unfold Saddle.onFree Boundary.gen
  erw [Finsupp.linearCombination_single,one_smul]
  rfl

/-- Every representative has the specified degree and evaluations.
Sewing in the quotient is represented by the actual glued history. -/
def ClassLaws (G : Geometry a) : Prop :=
  ∀ {w : Web} {V : View w} (k : AtRim V) {b : Bool} (p : (w,b) ∈ Disk.marked)
    (A : Drawing V),
    let X : PLClass V := Quot.mk _ A
    let L := Foam.boundary G V (Exhaust.all_eight p)
    X.degree = A.body.degree ∧
    (∀ Y : Foam G V, L.inspect (X.state G k p) Y =
      ((A.incoming G k).sheet Y (Exhaust.all_eight p)).ordinary) ∧
    ∀ {C : Boundary} (D : Saddle L C),
      X.sew G k p D = C.classOf (C.gen (D.glue (A.incoming G k)))

theorem class_laws : ClassLaws G := by
  intro w V k b p A
  exact ⟨rfl,PLClass.pair G k p A,fun D => PLClass.sew_mk G k p D A⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
