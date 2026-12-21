/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FoamSewing

/-! Move the cut from the top to the bottom of a strip. In the
coordinates of the reflected stack, all three pieces are literally
in the same positions on the two sides of the operation. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
noncomputable section
open Set Topology Rays Radial Roots Interface

structure Cut where
  a : Input
  j : ℕ
  X : View a.web[j]!
  Y : View a.web[(j+1)%4]!
  P : Strip a j X Y
  D : Body X
  E : Body Y
  d : D.Traced
  e : E.Traced
  l : (P.attach false D d).Traced
  r : (P.attach true E e).Traced
  x : Exhaust.Exact a.web[j]! (enumerate a.web[j]!).toList
  y : Exhaust.Exact a.web[(j+1)%4]! (enumerate a.web[(j+1)%4]!).toList
  dx : (a.web[j]!.flatMap labels).Perm (edges a.web[j]! ++ edges a.web[j]!)
  dy : (a.web[(j+1)%4]!.flatMap labels).Perm (edges a.web[(j+1)%4]! ++ edges a.web[(j+1)%4]!)
  ok : Ready a j

namespace Cut
variable (C : Cut)

abbrev A : Body C.Y := C.P.attach false C.D C.d
abbrev B : Body C.X := C.P.attach true C.E C.e
def left := Stack.close C.A C.E C.l C.e C.y
def right := Stack.close C.D C.B C.d C.r C.x

theorem reflect (z : XYZ) : Stack.turn C.A C.E z = Stack.turn C.D C.B z := by
  change PL.atLevel (PL.xy z) (C.D.height + 3 + 1 + (C.E.height + 1) - PL.up z) =
    PL.atLevel (PL.xy z) (C.D.height + 1 + (C.E.height + 3 + 1) - PL.up z)
  congr 1
  ring

theorem middle (z : XYZ) : dock C.D false z = Stack.turn C.D C.B (dock C.E true z) := by
  change PL.atLevel (PL.xy z) (C.D.height + 1 + PL.up z) =
    PL.atLevel (PL.xy z) (C.D.height + 1 + (C.E.height + 3 + 1) -
      (C.E.height + 1 + (3 - PL.up z)))
  congr 1
  ring

theorem three (S T U : Set XYZ) :
    S ∪ dock C.D false '' T ∪ Stack.turn C.A C.E '' U =
      S ∪ Stack.turn C.D C.B '' (U ∪ dock C.E true '' T) := by
  rw [image_union,image_image,union_assoc,union_comm (_ '' T),
    show ⇑(Stack.turn C.A C.E) = ⇑(Stack.turn C.D C.B) from funext C.reflect,
    show ⇑(dock C.D false) = ⇑(Stack.turn C.D C.B) ∘ ⇑(dock C.E true) from funext C.middle]
  rfl

theorem support : C.left.support = C.right.support :=
  C.three C.D.support C.P.support C.E.support

theorem regular : C.left.regular = C.right.regular :=
  C.three C.D.regular C.P.regular C.E.regular

theorem dots : C.left.dots.map Subtype.val = C.right.dots.map Subtype.val := by
  change (Stack.sites C.A C.E).map Subtype.val = (Stack.sites C.D C.B).map Subtype.val
  simp only [Stack.sites,List.map_append,List.map_map]
  change ((C.D.marks.map (C.P.site false C.D)).map _ ++ _) =
    _ ++ (C.E.marks.map (C.P.site true C.E)).map _
  erw [List.map_map,List.map_map]
  apply congrArg (List.append (C.D.marks.map Subtype.val))
  exact List.map_congr_left fun z _ => C.reflect z.val

end Cut

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
