import Toroidal.RayCover

namespace Toroidal.ThetaTransfer
open Dir Rays
/-- At the base theta graph the two vertex equations are negatives of each other.
The unique face visits each oriented color edge once in each direction. -/
def cycles : AddSubgroup (Dir → ℤ) where
  carrier := {z | z flat+z left+z up=0}
  zero_mem' := rfl
  add_mem' := by intro x y hx hy; change _+_+_=0 at hx hy; change (x _+y _)+(x _+y _)+(x _+y _)=0; omega
  neg_mem' := by intro x hx; change _+_+_=0 at hx; change -x _ + -x _ + -x _=0; omega

def fromCoords (w : ℤ × ℤ) : cycles :=
  ⟨fun | flat => -w.1-w.2 | left => w.2 | up => w.1, by change -w.1-w.2+w.2+w.1=0; omega⟩

/-- H-D and V-D, in this order, are an integral basis for the cellular cycles. -/
def coordinates : cycles ≃+ (ℤ × ℤ) where
  toFun z := (z.1 up, z.1 left)
  invFun := fromCoords
  left_inv z := by
    apply Subtype.ext; funext d
    have hz := z.2; change z.1 flat+z.1 left+z.1 up=0 at hz
    cases d <;> dsimp [fromCoords] <;> omega
  right_inv _ := rfl
  map_add' _ _ := rfl

def signOf (p : Bool × Dir) (d : Dir) : ℤ :=
  if p.2=d then (if p.1 then -1 else 1) else 0

theorem base_face_boundary : ∀ d : Dir,
    (∑ i : Fin 6, signOf ((baseFace^[i.val]) (false,flat)) d)=0 := by decide

variable {a b : ℤ} [Finite (TorusCell a b)] (c : Labels a b) (hc : Proper c)
abbrev Chain (c : Labels a b) := BranchOn c false → Dir → ℤ

/-- Each source has one outgoing edge of each color. At a sink those edges
start at the inverse images under the three actual ray matchings. -/
def closedChain (z : Chain c) :=
  (∀ s, z s flat+z s left+z s up=0) ∧
  ∀ t, z ((opposite c hc flat).symm t) flat+z ((opposite c hc left).symm t) left+
    z ((opposite c hc up).symm t) up=0

def liftCycle (z : cycles) : Chain c := fun _ d => z.1 d

theorem lift_closed (z : cycles) : closedChain c hc (liftCycle c z) :=
  ⟨fun _ => z.2,fun _ => z.2⟩

noncomputable def push (z : Chain c) (d : Dir) : ℤ :=
  letI := Fintype.ofFinite (BranchOn c false)
  ∑ s, z s d

theorem push_transfer (z : cycles) (d : Dir) :
    push c (liftCycle c z) d=Nat.card (BranchOn c false)*z.1 d := by
  letI := Fintype.ofFinite (BranchOn c false)
  simp [push,liftCycle,Nat.card_eq_fintype_card]

theorem actual_transfer (w : ℤ × ℤ) :
    closedChain c hc (liftCycle c (fromCoords w)) ∧
    (push c (liftCycle c (fromCoords w)) up,push c (liftCycle c (fromCoords w)) left)=
      ((Nat.card (BranchOn c false) : ℤ)*w.1,(Nat.card (BranchOn c false) : ℤ)*w.2) :=
  ⟨lift_closed c hc _,Prod.ext (push_transfer c _ _) (push_transfer c _ _)⟩

end Toroidal.ThetaTransfer
