import ParityTunneling.ProtectedSeed
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Fin.Basic

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
An oriented rotation system for every physical iterate. Its dart
involution uses exactly the joins tested by proper colorings. -/
namespace ParityTunneling.ProtectedRotation
open Tait Tait.Truncation
open Truncation ProtectedIterates
abbrev Dart (V : Type) := V × Port
def turn (d : Dart V) : Dart V := (d.1,d.2+1)
structure Rotation (G : Graph V) where
  twin : Dart V → Dart V
  invol : Function.Involutive twin
  joins : ∀ d e, G.join d.1 d.2 e.1 e.2 ↔ twin d=e
  noLoop : ∀ d, (twin d).1≠d.1
  simple : ∀ v i j, (twin (v,i)).1=(twin (v,j)).1 → i=j
private def originalTwin (d : Dart ProtectedSeed.V) : Dart ProtectedSeed.V :=
  let w := ProtectedSeed.next d.1 d.2
  (w,ProtectedSeed.back d.1 w)
def seed : Rotation ProtectedSeed.G where
  twin := originalTwin
  invol := by unfold Function.Involutive; native_decide
  joins := by
    change ∀ d e : Dart ProtectedSeed.V, (ProtectedSeed.next d.1 d.2=e.1 ∧ ProtectedSeed.next e.1 e.2=d.1) ↔ _
    native_decide
  noLoop := by native_decide
  simple := by native_decide

abbrev Selected (s : V → Bool) := {v // s v=true}
inductive Dir {V : Type} (s : V → Bool)
  | ext (d : Dart V)
  | pos (v : Selected s) (i : Port)
  | neg (v : Selected s) (i : Port)
def pack {s : V → Bool} : Dir s → Dart (Point s)
  | .ext (v,i) => (attach s v i,outerPort s v i)
  | .pos v i => (attach s v.val i,1)
  | .neg v i => (attach s v.val i,2)
def unpack {s : V → Bool} (d : Dart (Point s)) : Dir s :=
  if h : s d.1.1=true then
    if d.2=0 then .ext (d.1.1,d.1.2.val)
    else if d.2=1 then .pos ⟨_,h⟩ d.1.2.val else .neg ⟨_,h⟩ d.1.2.val
  else .ext (d.1.1,d.2)
@[simp] theorem unpack_pack {s : V → Bool} (a : Dir s) : unpack (pack a)=a := by
  cases a with
  | ext d =>
    obtain ⟨v,i⟩ := d
    by_cases h : s v=true <;> simp [pack,unpack,attach,outerPort,h] <;> rw [dif_pos h]
  | pos v i => rcases v with ⟨v,h⟩; simp [pack,unpack,attach,h] <;> rw [dif_pos h]
  | neg v i => rcases v with ⟨v,h⟩; simp [pack,unpack,attach,h] <;> rw [dif_pos h]
@[simp] theorem pack_unpack {s : V → Bool} (d : Dart (Point s)) : pack (unpack d)=d := by
  obtain ⟨⟨v,i,hi⟩,j⟩ := d
  by_cases h : s v=true
  · fin_cases j <;> simp [pack,unpack,attach,outerPort,h]
  · obtain rfl := hi.resolve_left h
    simp [pack,unpack,attach,outerPort,h]
def reverse {G : Graph V} (R : Rotation G) {s : V → Bool} : Dir s → Dir s
  | .ext d => .ext (R.twin d)
  | .pos v i => .neg v (i+1)
  | .neg v i => .pos v (i-1)
private theorem reverse_invol {G : Graph V} (R : Rotation G) {s : V → Bool} (a : Dir s) :
    reverse R (reverse R a)=a := by
  cases a with
  | ext d => exact congrArg Dir.ext (R.invol d)
  | pos v i => simp [reverse]
  | neg v i => simp [reverse]
def grownTwin {G : Graph V} (R : Rotation G) (s : V → Bool) (d : Dart (Point s)) :=
  pack (reverse R (unpack d))
@[simp] theorem twin_pack {G : Graph V} (R : Rotation G) {s : V → Bool} (d : Dir s) :
    grownTwin R s (pack d)=pack (reverse R d) := by simp [grownTwin]
private theorem edge_of_dir {G : Graph V} (R : Rotation G) {s : V → Bool} (a : Dir s) :
    (glued G s).join (pack a).1 (pack a).2 (pack (reverse R a)).1 (pack (reverse R a)).2 := by
  cases a with
  | ext d => exact Join.external ((R.joins d (R.twin d)).mpr rfl)
  | pos v i => exact Join.forward v.val v.property i
  | neg v i =>
    change Join G s (attach s v.val i) 2 (attach s v.val (i-1)) 1
    simpa only [sub_add_cancel] using (Join.backward (G:=G) v.val v.property (i-1))
private theorem physical {G : Graph V} (R : Rotation G) {s : V → Bool} (d e : Dart (Point s)) :
    (glued G s).join d.1 d.2 e.1 e.2 ↔ grownTwin R s d=e := by
  obtain ⟨p,i⟩ := d; obtain ⟨q,j⟩ := e
  constructor
  · intro edge
    change Join G s p i q j at edge
    cases edge with
    | @external v i w j h =>
      change grownTwin R s (pack (.ext (v,i)))=pack (.ext (w,j))
      rw [twin_pack,reverse,(R.joins (v,i) (w,j)).mp h]
    | forward v h i => exact twin_pack R (.pos ⟨v,h⟩ i)
    | backward v h i =>
      change grownTwin R s (pack (.neg ⟨v,h⟩ (i+1)))=_
      rw [twin_pack,reverse,add_sub_cancel_right]; rfl
  · intro h
    have e := edge_of_dir R (unpack (s:=s) (p,i))
    rw [pack_unpack] at e
    rw [← h]; exact e

private theorem simple_triangle {G : Graph V} (R : Rotation G) (s : V → Bool)
    (v : V) (hv : s v=true) (i : Port) :
    (grownTwin R s (attach s v i,0)).1=attach s (R.twin (v,i)).1 (R.twin (v,i)).2 ∧
    (grownTwin R s (attach s v i,1)).1=attach s v (i+1) ∧
    (grownTwin R s (attach s v i,2)).1=attach s v (i-1) := by
  have e := twin_pack R (s:=s) (.ext (v,i))
  have h := twin_pack R (s:=s) (.pos ⟨v,hv⟩ i)
  have j := twin_pack R (s:=s) (.neg ⟨v,hv⟩ i)
  exact ⟨by simpa [pack,outerPort,hv,reverse] using congrArg Prod.fst e,
    congrArg Prod.fst h,congrArg Prod.fst j⟩
private theorem inactive_twin {G : Graph V} (R : Rotation G) (s : V → Bool)
    (v : V) (h : s v=false) (i : Port) : (grownTwin R s (attach s v 0,i)).1=
      attach s (R.twin (v,i)).1 (R.twin (v,i)).2 := by
  simpa [pack,outerPort,attach,h,reverse] using congrArg Prod.fst (twin_pack R (s:=s) (.ext (v,i)))
theorem corner_inj {s : V → Bool} {v} (h : s v=true) : Function.Injective (attach s v) := by
  intro i j e
  have idx (t : Port) : (attach s v t).2.val=t := by unfold attach; rw [dif_pos h]
  exact (idx i).symm.trans ((congrArg (fun p : Point s => p.2.val) e).trans (idx j))
theorem ports (i : Port) : i=0 ∨ i=1 ∨ i=2 := (by decide : ∀ i : Port, i=0 ∨ i=1 ∨ i=2) i
def growRotation {G : Graph V} (R : Rotation G) (s : V → Bool) : Rotation (glued G s) where
  twin := grownTwin R s
  invol d := by simp [grownTwin,reverse_invol]
  joins := physical R
  noLoop := by
    rintro ⟨p,j⟩
    obtain eq := attach_self p
    let v := p.1; let i := p.2.val
    change attach s v i=p at eq
    by_cases h : s v=true
    · obtain ⟨a,b,c⟩ := simple_triangle R s v h i
      rw [← eq]
      rcases ports j with rfl|rfl|rfl
      · rw [a]; exact fun e => R.noLoop (v,i) (by simpa only [attach_fst] using congrArg Sigma.fst e)
      · rw [b]; exact fun e => (by decide : ∀ i : Port, i+1≠i) i (corner_inj h e)
      · rw [c]; exact fun e => (by decide : ∀ i : Port, i-1≠i) i (corner_inj h e)
    · have hz : i=0 := p.2.property.resolve_left h
      rw [hz] at eq
      rw [← eq,inactive_twin R s v (Bool.eq_false_iff.mpr h)]
      exact fun e => R.noLoop (v,j) (by simpa only [attach_fst] using congrArg Sigma.fst e)
  simple := by
    intro p j k eq
    let v := p.1; let i := p.2.val
    have rep : attach s v i=p := attach_self p
    by_cases h : s v=true
    · obtain ⟨a,b,c⟩ := simple_triangle R s v h i
      have ne (l : Port) : attach s (R.twin (v,i)).1 (R.twin (v,i)).2≠attach s v l :=
        fun e => R.noLoop (v,i) (by simpa only [attach_fst] using congrArg Sigma.fst e)
      have neq : attach s v (i+1)≠attach s v (i-1) := fun e =>
        (by decide : ∀ i : Port, i+1≠i-1) i (corner_inj h e)
      rw [← rep] at eq
      rcases ports j with rfl|rfl|rfl <;> rcases ports k with rfl|rfl|rfl <;>
        first | rfl | solve | rw [a,b] at eq; exact False.elim (ne _ eq)
                            | rw [a,c] at eq; exact False.elim (ne _ eq)
                            | rw [b,a] at eq; exact False.elim (ne _ eq.symm)
                            | rw [b,c] at eq; exact False.elim (neq eq)
                            | rw [c,a] at eq; exact False.elim (ne _ eq.symm)
                            | rw [c,b] at eq; exact False.elim (neq eq.symm)
    · have hz : i=0 := p.2.property.resolve_left h
      rw [hz] at rep
      rw [← rep,inactive_twin R s v (Bool.eq_false_iff.mpr h),inactive_twin R s v (Bool.eq_false_iff.mpr h)] at eq
      exact R.simple v j k (by simpa only [attach_fst] using congrArg Sigma.fst eq)
def atStage : (m : Nat) → Rotation (iterate ProtectedSeed.stage m).graph
  | 0 => seed
  | m+1 => growRotation (atStage m) _
end ParityTunneling.ProtectedRotation
