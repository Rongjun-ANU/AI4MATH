/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutGeometry

/-! A coloring on the common regular locus restricts to the same
three functions on the outgoing, middle and incoming pieces,
regardless of the gluing order. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut
noncomputable section
open Set Topology Rays Radial Roots Interface

section
variable {w : Web} {V : View w} (D E : Body V) {a : Input} {j : ℕ}
  {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!} (P : Strip a j X Y)
  (o : Bool) (T : Body (diagram (a:=a) (j:=j) X Y o)) {x : XYZ}

theorem onFirst (f : Stack.PaintAll D E) (hx : x ∈ D.regular) :
    Stack.first D E f (atom hx) = f (atom (show x ∈ Stack.smooth D E from Or.inl hx)) := by
  simp only [Stack.first,Function.comp_apply,push_atom]

theorem onSecond (f : Stack.PaintAll D E) (hx : x ∈ E.regular) :
    Stack.second D E f (atom hx) =
      f (atom (show Stack.turn D E x ∈ Stack.smooth D E from Or.inr (mem_image_of_mem _ hx))) := by
  have v : Stack.turn D E x ∈ Stack.upper D E := mem_image_of_mem _ hx
  simp only [Stack.second,Function.comp_apply,Stack.reflect_at D E hx v rfl,push_atom]

theorem onBase (f : P.PaintAll o T) (hx : x ∈ T.regular) :
    P.base o T f (atom hx) = f (atom (show x ∈ P.smooth o T from Or.inl hx)) := by
  simp only [Strip.base,Function.comp_apply,push_atom]

theorem onStrip (f : P.PaintAll o T) (hx : x ∈ P.regular) :
    P.strip o T f (atom hx) =
      f (atom (show dock T o x ∈ P.smooth o T from Or.inr (mem_image_of_mem _ hx))) := by
  have v : dock T o x ∈ P.upper o T := mem_image_of_mem _ hx
  simp only [Strip.strip,Function.comp_apply,P.moved_at o T hx v rfl,push_atom]

end

variable (C : Cut)

def Together (f : Stack.PaintAll C.A C.E) (g : Stack.PaintAll C.D C.B) :=
  ∀ x y, ∀ hx : x ∈ Stack.smooth C.A C.E, ∀ hy : y ∈ Stack.smooth C.D C.B,
    x = y → f (atom hx) = g (atom hy)

variable {C} {f : Stack.PaintAll C.A C.E} {g : Stack.PaintAll C.D C.B}

theorem Together.bottom (h : C.Together f g) :
    C.P.base false C.D (Stack.first C.A C.E f) = Stack.first C.D C.B g := by
  funext i
  induction i using components_induction with
  | h x hx =>
    erw [onBase,onFirst,onFirst]
    exact h _ _ _ _ rfl

theorem Together.top (h : C.Together f g) :
    Stack.second C.A C.E f = C.P.base true C.E (Stack.second C.D C.B g) := by
  funext i
  induction i using components_induction with
  | h x hx =>
    erw [onBase,onSecond,onSecond]
    exact h _ _ _ _ (C.reflect x)

theorem Together.film (h : C.Together f g) :
    C.P.strip false C.D (Stack.first C.A C.E f) =
      C.P.strip true C.E (Stack.second C.D C.B g) := by
  funext i
  induction i using components_induction with
  | h x hx =>
    erw [onStrip,onStrip,onFirst,onSecond]
    exact h _ _ _ _ (C.middle x)

theorem Together.accept (h : C.Together f g) : C.left.accept f ↔ C.right.accept g := by
  constructor
  · intro m
    obtain ⟨d,r,e⟩ := Stack.restriction C.A C.E C.l C.e C.y ⟨f,m⟩
    change C.P.legal false C.D d.val (Stack.first C.A C.E f) at r
    obtain ⟨_,t,c,v,b⟩ := r
    change C.E.legal d.val (Stack.second C.A C.E f) at e
    rw [h.bottom] at v
    rw [h.top] at e
    rw [h.film] at b t
    exact ⟨⟨c,v⟩,⟨c,c.property,b,d,e,t⟩⟩
  · intro m
    obtain ⟨c,v,r⟩ := Stack.restriction C.D C.B C.d C.r C.x ⟨g,m⟩
    change C.P.legal true C.E c.val (Stack.second C.D C.B g) at r
    obtain ⟨_,b,d,e,t⟩ := r
    change C.D.legal c.val (Stack.first C.D C.B g) at v
    rw [← h.bottom] at v
    rw [← h.top] at e
    rw [← h.film] at b t
    exact ⟨⟨d,d.property,t,c,v,b⟩,⟨d,e⟩⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut
