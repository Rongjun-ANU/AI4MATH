/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MeshTester
import JFlat.RationalKR

/-! Incoming foams remember their construction. The generator type has
no chosen polynomial, value, rank or vector in a proposed basis. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open MarkedInput Sewn
variable {w : Web} {V : View w} {a : Input} {G : Geometry a} {D : Body V}

inductive History (G : Geometry a) : {w : Web} → {V : View w} → Body V → Type
  | mesh {w : Web} {V : View w} (D : Drawing V) (r : AtRim V) : History G D.body
  | disk {w : Web} {V : View w} {b : Bool} {e : Expression} (P : Supported w b e)
      (u : Supported.Index e) : History G (P.exhibit V u)
  | mark {w : Web} {V : View w} {D : Body V} (history : History G D)
      (R : Body.Track D) : History G R.add
  | join {p : Input} {j : ℕ} {X : View p.web[j]!} {Y : View p.web[(j+1)%4]!}
      (P : Strip p j X Y) (use : Uses G P) (r : Ready p j) (o : Bool)
      {D : Body (Sewn.diagram (a:=p) (j:=j) X Y o)} (history : History G D)
      (h : D.Traced) (out : AtRim (Sewn.diagram (a:=p) (j:=j) X Y (!o))) :
      History G (P.attach o D h)

abbrev sources (G : Geometry a) := G.sources (initial all)

theorem History.register (h : History G D) : Registered (sources G) D := by
  induction h with
  | mesh T r => exact enters G r T
  | disk P u => exact .disk P u
  | mark _ R ih => exact .mark ih R
  | join P use r o _ h out ih => exact .join P use r o ih h out

theorem covers (m : Registered (sources G) D) : Nonempty (History G D) := by
  induction m with
  | initial B h =>
    obtain ⟨T,⟨r,A,rfl⟩,e⟩ := h
    exact e ▸ (show Nonempty (History G A.body) from ⟨.mesh A r⟩)
  | disk P u => exact ⟨.disk P u⟩
  | mark _ R ih => exact ⟨.mark ih.some R⟩
  | join P use r o _ h out ih => exact ⟨.join P use r o ih.some h out⟩

structure Foam (G : Geometry a) (V : View w) where
  body : Body V
  history : History G body

namespace Foam
variable (X Y : Foam G V) {b : Bool} (m : (w,b) ∈ Disk.marked)

def forget : ((sources G).family V m).Generator := ⟨X.body,X.history.register⟩

theorem onto : Function.Surjective (fun X : Foam G V => X.forget m) :=
  fun x => ⟨⟨x.val,(covers x.property).some⟩,rfl⟩

theorem traced : X.body.Traced := X.history.register.properties.1

def sheet (ok : Exhaust.Exact w (enumerate w).toList) :=
  Stack.close X.body Y.body X.traced Y.traced ok

theorem assembled (g : Realized G) (c : Corners a) (ok : Exhaust.Exact w (enumerate w).toList) :
    Assembled all (X.sheet Y ok) :=
  .close _ _ _ (geometric g c X.history.register) (geometric g c Y.history.register)

def boundary (G : Geometry a) (V : View w) (ok : Exhaust.Exact w (enumerate w).toList) :
    Boundary := ⟨Foam G V,fun X Y => (X.sheet Y ok).ordinary⟩

def FormulaAt (G : Geometry a) (V : View w) : Prop :=
  ∀ (X Y : Foam G V) (e : Exhaust.Exact w (enumerate w).toList),
    (X.sheet Y e).SeamChart → Sheet.KR.ClosedFormula (X.sheet Y e)

variable (g : Realized G) (c : Corners a) (H : FormulaAt G V)

include g c H in
theorem formula (e : Exhaust.Exact w (enumerate w).toList) :
    (X.sheet Y e).Admissible ∧ Sheet.KR.Symmetric (X.sheet Y e) :=
  Sheet.KR.standard _ (H X Y e (X.assembled Y g c e).chart)

include g c H in
theorem input : ((sources G).family V m).ClosedInput := by
  apply Family.of_symmetric
  intro x y
  obtain ⟨A,rfl⟩ := onto (G:=G) (V:=V) m x
  obtain ⟨B,rfl⟩ := onto (G:=G) (V:=V) m y
  exact formula A B g c H (Exhaust.all_eight m)

include g c H in
theorem pair
    (L : Points.Expansion ((sources G).family V m)) :
    L.law.boundary.closed (X.forget m) (Y.forget m) = (X.sheet Y (Exhaust.all_eight m)).ordinary := by
  obtain ⟨ok,p⟩ := formula X Y g c H (Exhaust.all_eight m)
  exact Family.direct L (X.forget m) (Y.forget m) ok p

def relation (g : Realized G) (c : Corners a) (H : FormulaAt G V)
    (L : Points.Expansion ((sources G).family V m)) :
    Correspondence L.law.boundary (boundary G V (Exhaust.all_eight m)) where
  rel x X := x = (X : Foam G V).forget m
  left x := (onto (G:=G) (V:=V) m x).imp fun _ e => e.symm
  right X := ⟨_,rfl⟩
  pair := by
    rintro _ _ X Y rfl rfl
    exact pair X Y m g c H L

end Foam

structure Formula (G : Geometry a) : Prop where
  x : Foam.FormulaAt G G.x
  y : Foam.FormulaAt G G.y
  z : Foam.FormulaAt G G.z
  w : Foam.FormulaAt G G.w

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
