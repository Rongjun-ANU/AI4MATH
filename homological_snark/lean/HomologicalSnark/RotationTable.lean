import HomologicalSnark.RotationCensus
import HomologicalSnark.BoundarySpan

/-! Interpretation of the rotation table as counts of cellular homology images.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.RotationCensus
open Rotations BinarySubspaces

/-- A cubic rotation at the eighteen labelled vertices consists of the orientation
at vertex zero and the orientations at the other seventeen vertices. -/
def normalize (rotation : Bool × Bits) : Bits :=
  if rotation.1 then ~~~rotation.2 else rotation.2

def reverseOrders (rotation : Bool × Bits) : Bool × Bits := (!rotation.1,~~~rotation.2)

theorem normalized_iff (x y : Bool × Bits) :
    normalize x = normalize y ↔ x = y ∨ reverseOrders x = y := by
  obtain ⟨a,x⟩ := x
  obtain ⟨b,y⟩ := y
  cases a <;> cases b <;> simp [normalize,reverseOrders] <;> grind

theorem rotation_sum_free_iff (G : Presentation 27) (w : Rotation) :
    SumFreeClasses G w.boundaries ↔ w.Avoids G := sum_free_classes_iff _ _

def atFaces (ms : Array Move) (f i : Nat) :=
  decide ((trace ms (BitVec.ofNat 17 i)).faces.length = f)

def favourable (ms : Array Move) (bad : Std.HashSet (BitVec 27)) (f i : Nat) :=
  atFaces ms f i && good bad (trace ms (BitVec.ofNat 17 i))

private theorem fold_row (ms : Array Move) (bad : Std.HashSet (BitVec 27)) (f : Nat)
    (xs : List Nat) (acc : Census) (a b : Nat) (base : acc.rows[f]? = some (a,b)) :
    (xs.foldl (record ms bad) acc).rows[f]? =
      some (a + xs.countP (atFaces ms f), b + xs.countP (favourable ms bad f)) := by
  induction xs generalizing acc a b with
  | nil => simp [base]
  | cons i xs ih =>
    let w := trace ms (BitVec.ofNat 17 i)
    by_cases eq : w.faces.length = f
    · have step : (record ms bad acc i).rows[f]? = some (a+1,b+(good bad w).toNat) := by
        simp only [record,Array.getElem?_modify,show (trace ms (BitVec.ofNat 17 i)) = w from rfl,eq,
          ite_true,base,Option.map_some]
      rw [List.foldl_cons,ih _ _ _ step,List.countP_cons,List.countP_cons]
      dsimp only [w] at eq
      cases h : good bad w <;> dsimp only [w] at h <;>
        simp [atFaces,favourable,eq,h,Nat.add_assoc,Nat.add_comm]
    · dsimp only [w] at eq
      have step : (record ms bad acc i).rows[f]? = some (a,b) := by
        simpa only [record,Array.getElem?_modify,ite_eq_right eq] using base
      rw [List.foldl_cons,ih _ _ _ step,List.countP_cons,List.countP_cons]
      simp [favourable,atFaces,eq]

theorem census_row (es : Edges) (fs : List (BitVec 27)) (f : Nat) (h : f < 10) :
    (census es fs).rows[f]? = some ((assignments 17).countP (atFaces (moves es) f),
       (assignments 17).countP (favourable (moves es) (forbidden fs) f)) := by
  let init : Census := ⟨true,Array.replicate 10 (0,0),[]⟩
  have result := fold_row (moves es) (forbidden fs) f (assignments 17) init 0 0 (by simp [init,h])
  simpa only [census,censusOn,init,Nat.zero_add] using result

private theorem index_mem (b : BitVec n) : b.toNat ∈ assignments n := by
  unfold assignments
  exact List.mem_range.mpr b.isLt

def Supports (es : Edges) (G : Presentation 27) (f : Nat) :=
  ∃ b : Bits, (trace (moves es) b).faces.length = f ∧
    SumFreeClasses G (trace (moves es) b).boundaries

theorem supports_iff_row {es : Edges} {fs : List (BitVec 27)} {G}
    (exactFs : ∀ z, z ∈ fs ↔ G.Factor z) (f : Nat) (lt : f < 10) :
    Supports es G f ↔ 0 < ((census es fs).rows[f]?.getD (0,0)).2 := by
  rw [census_row es fs f lt]
  change _ ↔ 0 < (assignments 17).countP _
  rw [List.countP_pos_iff]
  have spec (b : Bits) : favourable (moves es) (forbidden fs) f b.toNat = true ↔
      (trace (moves es) b).faces.length = f ∧ SumFreeClasses G (trace (moves es) b).boundaries := by
    simp only [favourable,atFaces,BitVec.ofNat_toNat,BitVec.setWidth_eq,Bool.and_eq_true,decide_eq_true_eq,
      good_exact exactFs,rotation_sum_free_iff]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b.toNat,index_mem b,(spec b).mpr h⟩
  · rintro ⟨i,mem,h⟩
    have bound : i < 2^17 := by unfold assignments at mem; exact List.mem_range.mp mem
    let b : Bits := BitVec.ofFin ⟨i,bound⟩
    exact ⟨b,(spec b).mp h⟩

private theorem fold_bounded (ms : Array Move) (bad : Std.HashSet (BitVec 27)) (xs : List Nat)
    (acc : Census) (ok : (xs.foldl (record ms bad) acc).valid = true) :
    acc.valid = true ∧ ∀ i ∈ xs, (trace ms (BitVec.ofNat 17 i)).faces.length < acc.rows.size := by
  induction xs generalizing acc with
  | nil => exact ⟨ok,by simp⟩
  | cons i xs ih =>
    obtain ⟨step,tail⟩ := ih (record ms bad acc i) ok
    simp only [record,Bool.and_eq_true,decide_eq_true_eq] at step
    exact ⟨step.1.1,List.forall_mem_cons.mpr ⟨step.1.2,by simpa only [record,Array.size_modify] using tail⟩⟩

private theorem index_bounded {es : Edges} {fs : List (BitVec 27)} (xs : List Nat)
    (ok : (censusOn es fs xs).valid = true) (b : Bits) (mem : b.toNat ∈ xs) :
    (trace (moves es) b).faces.length < 10 := by
  let init : Census := ⟨true,Array.replicate 10 (0,0),[]⟩
  change (xs.foldl (record (moves es) (forbidden fs)) init).valid = true at ok
  have all := fold_bounded (moves es) (forbidden fs) xs init ok
  simpa only [init,Array.size_replicate,BitVec.ofNat_toNat,BitVec.setWidth_eq] using all.2 _ mem

theorem face_count_lt_ten {es : Edges} {fs : List (BitVec 27)}
    (ok : (census es fs).valid = true) (b : Bits) : (trace (moves es) b).faces.length < 10 :=
  index_bounded (assignments 17) ok b (index_mem b)

theorem supports_from_table {es : Edges} {fs : List (BitVec 27)} {G : Presentation 27}
    (exactFs : ∀ z, z ∈ fs ↔ G.Factor z) {table : Census} (result : census es fs = table)
    (valid : table.valid = true) (p : Nat → Prop)
    (rows : ∀ j : Fin 10, 0 < (table.rows[j.val]?.getD (0,0)).2 ↔ p j.val)
    (outside : ∀ j, 10 ≤ j → ¬ p j) (f : Nat) : Supports es G f ↔ p f := by
  by_cases lt : f < 10
  · rw [supports_iff_row exactFs f lt,result]
    exact rows ⟨f,lt⟩
  · constructor
    · rintro ⟨b,faces,_⟩
      have small := face_count_lt_ten ((congrArg Census.valid result).trans valid) b
      omega
    · intro h
      exact False.elim (outside f (by omega) h)

/-- For the 18 vertices and 27 edges of either Blanusa graph, the orientable Euler
identity reads 2g + F = 11. -/
def SupportsGenus (es : Edges) (G : Presentation 27) (g : Nat) :=
  ∃ f, 2*g + f = 11 ∧ Supports es G f

end HomologicalSnark.RotationCensus
