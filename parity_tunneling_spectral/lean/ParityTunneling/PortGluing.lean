import Tait.NanotubeConnectivity
import Mathlib.Logic.Equiv.Defs

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Gluing a new ring to a two-color subgraph uses only spokes whose color
belongs to the chosen pair. The endpoints of an omitted spoke stay apart.
-/
namespace ParityTunneling.PortGluing
open Tait.Nanotube.Connectivity (Path)

variable {A B P : Type} (old : A → A → Prop) (ring : B → B → Prop)
  (left : P → A) (right : P → B) (active : P → Prop)

inductive Joined : A ⊕ B → A ⊕ B → Prop
  | before {x y} : old x y → Joined (.inl x) (.inl y)
  | after {x y} : ring x y → Joined (.inr x) (.inr y)
  | spoke {p} : active p → Joined (.inl (left p)) (.inr (right p))

inductive Reduced : B → B → Prop
  | after {x y} : ring x y → Reduced x y
  | through {p q} : active p → active q → Path old (left p) (left q) → Reduced (right p) (right q)

theorem map_path {X Y : Type} {U : X → X → Prop} {W : Y → Y → Prop}
    (f : X → Y) (step : ∀ {x y}, U x y → Path W (f x) (f y))
    {x y} (p : Path U x y) : Path W (f x) (f y) := by
  induction p with
  | refl => exact .refl _
  | edge e => exact step e
  | symm _ h => exact .symm h
  | trans _ _ h i => exact .trans h i

private def classes {X : Type} (r : X → X → Prop) : Setoid X where
  r := Path r
  iseqv := ⟨.refl,fun h => .symm h,fun u v => .trans u v⟩
private abbrev Class := Quotient (classes (Reduced old ring left right active))

private noncomputable def atOld (x : A) : Option (Class old ring left right active) :=
  open Classical in if h : ∃ p, active p ∧ Path old x (left p) then some (Quotient.mk _ (right h.choose)) else none

private theorem exit_port {x p} (used : active p) (path : Path old x (left p)) :
    atOld old ring left right active x=some (Quotient.mk _ (right p)) := by
  have h : ∃ q, active q ∧ Path old x (left q) := ⟨p,used,path⟩
  rw [atOld,dif_pos h]
  exact congrArg some (Quotient.sound (Path.edge (Reduced.through h.choose_spec.1 used
    (.trans (.symm h.choose_spec.2) path))))
private theorem old_invariant {x y} (walk : Path old x y) :
    atOld old ring left right active x=atOld old ring left right active y := by
  classical
  by_cases e : ∃ p, active p ∧ Path old x (left p)
  · obtain ⟨p,hp,hx⟩ := e
    exact (exit_port old ring left right active hp hx).trans
      (exit_port old ring left right active hp (.trans (.symm walk) hx)).symm
  · have no : ¬∃ p, active p ∧ Path old y (left p) := fun ⟨p,hp,hy⟩ => e ⟨p,hp,.trans walk hy⟩
    simp [atOld,e,no]
private noncomputable def atNode : A⊕B → Option (Class old ring left right active)
  | .inl x => atOld old ring left right active x
  | .inr b => some (Quotient.mk _ b)

theorem compression (x y : B) :
    Path (Joined old ring left right active) (.inr x) (.inr y) ↔ Path (Reduced old ring left right active) x y := by
  constructor
  · intro p
    have inv {u v} (h : Path (Joined old ring left right active) u v) :
        atNode old ring left right active u=atNode old ring left right active v := by
      induction h with
      | refl => rfl
      | edge e => cases e with
        | before h => exact old_invariant old ring left right active (.edge h)
        | after h => exact congrArg some (Quotient.sound (Path.edge (Reduced.after h)))
        | spoke h => exact exit_port old ring left right active h (.refl _)
      | symm _ h => exact h.symm
      | trans _ _ h i => exact h.trans i
    exact Quotient.exact (Option.some.inj (inv p))
  · apply map_path Sum.inr
    intro u v edge
    cases edge with
    | after h => exact .edge (.after h)
    | through a b p =>
      exact .trans (.symm (.edge (Joined.spoke a)))
        (.trans (map_path Sum.inl (fun h => .edge (Joined.before h)) p) (.edge (Joined.spoke b)))

/-- If every old component meets an active spoke, discarding the old
vertices preserves all components, including their number. -/
noncomputable def componentEquiv (seen : ∀ x, ∃ p, active p ∧ Path old x (left p)) :
    Quotient (classes (Reduced old ring left right active)) ≃
    Quotient (classes (Joined old ring left right active)) := by
  let f : Quotient (classes (Reduced old ring left right active)) →
      Quotient (classes (Joined old ring left right active)) :=
    Quotient.map (Sum.inr : B → A⊕B) (fun x y p => (compression old ring left right active x y).mpr p)
  apply Equiv.ofBijective f
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
        exact fun eq => Quotient.sound ((compression old ring left right active x y).mp (Quotient.exact eq))
  · intro x
    induction x using Quotient.inductionOn with
    | _ v =>
      cases v with
      | inr y => exact ⟨Quotient.mk _ y,rfl⟩
      | inl x =>
        obtain ⟨p,hp,hx⟩ := seen x
        exact ⟨Quotient.mk _ (right p),Quotient.sound (Path.symm (Path.trans
          (map_path Sum.inl (fun h => Path.edge (Joined.before h)) hx) (.edge (.spoke hp))))⟩
end ParityTunneling.PortGluing
