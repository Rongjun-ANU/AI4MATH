-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Blocks
import FiveCDC.Sheets
import FiveCDC.EvenTable
namespace FiveCDC.Parallel
open Graph
def chunks : List Nat → Nat
  | [] => 0
  | a::l => a ||| (chunks l <<< 8192)

-- Choose three of five in order, followed by the two remaining slots.
def perm (j : Ten) (i : Col) : Col :=
  match j.val with
  | 0 => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 4
  | 1 => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4
  | 2 => match i.val with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2 | _ => 3
  | 3 => match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | _ => 4
  | 4 => match i.val with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1 | _ => 3
  | 5 => match i.val with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | _ => 2
  | 6 => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | _ => 4
  | 7 => match i.val with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 0 | _ => 3
  | 8 => match i.val with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 0 | _ => 2
  | _ => match i.val with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 0 | _ => 1
def front (b : Port) : Col := ⟨b.val,by omega⟩
def firstThree (j : Ten) (b : Port) := perm j (front b)

theorem distinct_perm : ∀ j i k, perm j i = perm j k → i = k := by decide +kernel
noncomputable def shuffle (j : Ten) := permOf (perm j) (fun _ _ => distinct_perm _ _ _)
theorem ordered_three : ∀ j a b, a < b → firstThree j a < firstThree j b := by decide +kernel

variable {n m w : Nat} {L : Stars (Fin n) (Fin m)} {C : Matrix (Fin m)}
def coords (l : List (Fin m)) := (List.finRange 3).flatMap (fun b => l.map (fun e => (b,e)))
def keyCols (w : Nat) (C : Matrix (Fin m)) (l : List (Fin m)) :=
  (coords l).map fun (b,e) => stack w (fun j => C e (firstThree j b))
def tri {E : Type} (A : Lab E) (j : Ten) : Port → Bits E := fun b => A (firstThree j b)
theorem key_spec (l : List (Fin m)) (j : Ten) (r : Fin w) :
    value (pos j r).val (keyCols w C l) =
      serial (coords l) (fun z => tri (read C r.val) j z.1 z.2) := by
  rw [keyCols,serial_map]
  congr 1
  funext z
  exact stack_bit _ j r

def Determines (L : Stars (Fin n) (Fin m)) (l : List (Fin m)) :=
  ∀ x y, (code L).even x → (code L).even y → (∀ i ∈ l, x i = y i) → x = y
theorem determines_all (L : Stars (Fin n) (Fin m)) : Determines L (List.finRange m) :=
  fun _ _ _ _ h => funext fun i => h i (List.mem_finRange _)

theorem determines_basis {k} {B : Basis n m k} (h : B.ok L) :
    Determines L ((List.finRange k).map B.free) := by
  intro x y u v p
  have z := h.unique ((code L).plus u v) (fun i => by
    rw [addB,p _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩),Bool.xor_self])
  exact funext fun i => (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ (congrFun z i)

theorem key_iff {l : List (Fin m)} (a : Checked L C w) (d : Determines L l)
    (i j : Ten) (r s : Fin w) :
    value (pos i r).val (keyCols w C l) = value (pos j s).val (keyCols w C l) ↔
    tri (read C r.val) i = tri (read C s.val) j := by
  rw [key_spec,key_spec]
  constructor
  · intro h
    funext b
    apply d _ _ ((a.valid r).1 _) ((a.valid s).1 _)
    intro e u
    exact serial_inj h (b,e) (List.mem_flatMap.mpr
      ⟨b,List.mem_finRange b,List.mem_map.mpr ⟨e,u,rfl⟩⟩)
  intro h; rw [h]
end FiveCDC.Parallel
