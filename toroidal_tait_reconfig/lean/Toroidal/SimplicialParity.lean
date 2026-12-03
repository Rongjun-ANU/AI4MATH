import Toroidal.MatchingDisks

namespace Toroidal.Cellular.Rotation
open Dir
variable {V E : Type*} [Fintype V] [Fintype E]

/-- A dual triangle has sides in cyclic order. A local primitive is fixed to
zero at the starting corner of the flat side. -/
private def primitive (x : Dir → F₂) : Dir → F₂
  | flat => 0 | left => x flat | up => x flat+x left
private def tip (x : Dir → F₂) (d : Dir) (finish : Bool) :=
  primitive x (if finish then next d else d)

/-- In each barycentric flag the vertex ordering is corner, side midpoint,
triangle center. The midpoint is assigned to one end of its oriented side. -/
def cornerMid (x : Dir → F₂) (d : Dir) (chosen finish : Bool) : F₂ :=
  if finish=chosen then 0 else x d

def midCenter (x : Dir → F₂) (d : Dir) (chosen : Bool) : F₂ := tip x d chosen

theorem flag_cocycle : ∀ (x : Dir → F₂), closed x → ∀ d chosen finish,
    cornerMid x d chosen finish + midCenter x d chosen = tip x d finish := by
  unfold closed; decide

/-- The adjacent oriented triangle reverses the roles of the ends of the
side. Both copies of the shared subdivided edge get the same cochain value. -/
theorem shared_side : ∀ x y : F₂, ∀ chosen finish : Bool,
    (if finish=chosen then 0 else x)=(if (!finish)=(!chosen) then 0 else y) ↔
      finish=chosen ∨ x=y := by decide

theorem edge_recovery : ∀ x d chosen,
    cornerMid x d chosen false + cornerMid x d chosen true=x d := by decide

/-- Alexander-Whitney evaluation on all oriented barycentric triangles.
Each term is x(01) y(12). Signs vanish in characteristic two. -/
def cupFundamental (M : Rotation V E) (x y : M.cycles) : F₂ :=
  ∑ v, ∑ d, ∑ b : Bool,
    cornerMid (M.slots x v) d (M.incidence (v,d)).2 b * midCenter (M.slots y v) d (M.incidence (v,d)).2

private def extra (x y : Dir → F₂) (ch : Dir → Bool) (d : Dir) : F₂ :=
  if ch d then x d*y d else 0

set_option synthInstance.maxSize 4096 in
private theorem triangle_cup : ∀ (x y : Dir → F₂) (ch : Dir → Bool), closed x → closed y →
    (∑ d, ∑ b : Bool, cornerMid x d (ch d) b * midCenter y d (ch d)) =
      corner y x+∑ d, extra x y ch d := by unfold closed; decide

theorem cup_equals_intersection (M : Rotation V E) (x y : M.cycles) :
    M.cupFundamental x y=M.intersection (M.classOf x) (M.classOf y) := by
  have counted := Equiv.sum_comp M.incidence
    (fun eb : E × Bool => if eb.2 then x.val eb.1 * y.val eb.1 else 0)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at counted
  simp only [Fintype.sum_bool,Bool.false_eq_true,ite_true,ite_false,add_zero] at counted
  unfold cupFundamental
  have part (v : V) := triangle_cup (M.slots x v) (M.slots y v) (fun d => (M.incidence (v,d)).2) (x.property v) (y.property v)
  simp_rw [part]
  rw [Finset.sum_add_distrib]
  change (∑ v,corner (M.slots y v) (M.slots x v)) +
    (∑ v, ∑ d,if (M.incidence (v,d)).2 then x.1 (M.edge (v,d))*y.1 (M.edge (v,d)) else 0)=_
  rw [show (∑ v, ∑ d,if (M.incidence (v,d)).2 then x.1 (M.edge (v,d))*y.1 (M.edge (v,d)) else 0)=
      ∑ e,x.1 e*y.1 e from counted, add_comm, M.intersection_class]
  calc
    _ = M.form y x := by unfold form; simp only [mul_comm]
    _ = M.form x y := M.cyclePairing.symmetric y x

end Toroidal.Cellular.Rotation

namespace Toroidal.Cellular.Carrier
open Dir Rotation
variable {V E I D : Type*} [Fintype V] [Fintype E] [Fintype I] [Fintype D]
  {M : Rotation V E} {A : Rotation (V ⊕ I) D} (J : Carrier M A)

theorem ambient_cup_formula (c : Tait M) :
    A.cupFundamental (J.extend (c.bicolored left)) (J.extend (c.bicolored flat)) =
      (Fintype.card V/2 : ℕ)+∑ v, if Ribbon.reverseBit (c.frame v) then 1 else 0 :=
  (A.cup_equals_intersection _ _).trans (J.ambient_formula c)

end Toroidal.Cellular.Carrier
