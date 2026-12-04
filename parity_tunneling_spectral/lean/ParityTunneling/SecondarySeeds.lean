import ParityTunneling.Protected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The two additional Atlas seeds in Remark 3.4. Record numbers start at
one and vertex indices at zero in the supplied planar-code rotations. -/
namespace ParityTunneling.SecondarySeeds
open Tait Tait.Finite Seeds
open Tait.Nanotube.Connectivity (Path connects connects_sound)
def small : Rotation := #[
  ⟨4,5,1⟩,⟨0,7,2⟩,⟨1,9,3⟩,⟨2,11,4⟩,⟨3,14,0⟩,⟨0,16,6⟩,⟨5,18,7⟩,
  ⟨6,8,1⟩,⟨7,20,9⟩,⟨8,10,2⟩,⟨9,22,11⟩,⟨10,12,3⟩,⟨11,23,13⟩,⟨12,26,14⟩,
  ⟨13,15,4⟩,⟨14,27,16⟩,⟨15,17,5⟩,⟨16,29,18⟩,⟨17,19,6⟩,⟨18,31,20⟩,⟨19,21,8⟩,
  ⟨20,32,22⟩,⟨21,23,10⟩,⟨22,24,12⟩,⟨23,33,25⟩,⟨24,35,26⟩,⟨25,27,13⟩,⟨26,28,15⟩,
  ⟨27,35,29⟩,⟨28,30,17⟩,⟨29,34,31⟩,⟨30,32,19⟩,⟨31,33,21⟩,⟨32,34,24⟩,⟨33,30,35⟩,
  ⟨34,28,25⟩]
def large : Rotation := #[
  ⟨4,5,1⟩,⟨0,7,2⟩,⟨1,9,3⟩,⟨2,12,4⟩,⟨3,15,0⟩,⟨0,17,6⟩,⟨5,20,7⟩,
  ⟨6,8,1⟩,⟨7,22,9⟩,⟨8,10,2⟩,⟨9,24,11⟩,⟨10,26,12⟩,⟨11,13,3⟩,⟨12,27,14⟩,
  ⟨13,30,15⟩,⟨14,16,4⟩,⟨15,32,17⟩,⟨16,18,5⟩,⟨17,33,19⟩,⟨18,35,20⟩,⟨19,21,6⟩,
  ⟨20,36,22⟩,⟨21,23,8⟩,⟨22,38,24⟩,⟨23,25,10⟩,⟨24,40,26⟩,⟨25,27,11⟩,⟨26,28,13⟩,
  ⟨27,40,29⟩,⟨28,42,30⟩,⟨29,31,14⟩,⟨30,43,32⟩,⟨31,33,16⟩,⟨32,34,18⟩,⟨33,44,35⟩,
  ⟨34,36,19⟩,⟨35,37,21⟩,⟨36,45,38⟩,⟨37,39,23⟩,⟨38,41,40⟩,⟨39,28,25⟩,⟨39,45,42⟩,
  ⟨41,43,29⟩,⟨42,44,31⟩,⟨43,45,34⟩,⟨44,41,37⟩]
def rotation (b : Bool) := if b then large else small
def frozen (b : Bool) : List Nat := if b then [0,5,6,15,21,32,34,36] else [0,1,2,3,4,6,8,10]
def lead (b : Bool) : Nat := if b then 7 else 5
def expanding (b : Bool) : Nat := if b then 38 else 28
def rank (b : Bool) : Nat := if b then 5 else 7
abbrev Idx (b : Bool) := Fin (rank b)
private def smallParts := classes small
private def largeParts := classes large
def parts (b : Bool) := if b then largeParts else smallParts
def part (b : Bool) (i : Idx b) := (parts b)[i.val]!
def hub (b : Bool) : Idx b := ⟨0,by cases b <;> decide⟩
def satellite (b : Bool) := (List.finRange (rank b)).filter (fun i => decide (i≠hub b))
def side {b : Bool} (i : Idx b) := plusCount (part b i).head! % 4
private def compute (b : Bool) (i j : Idx b) :=
  if i=j then [] else profiles (fun v => !(frozen b).contains v) (part b i) (part b j)
private def smallTable := Vector.ofFn (fun i : Idx false => Vector.ofFn (compute false i))
private def largeTable := Vector.ofFn (fun i : Idx true => Vector.ofFn (compute true i))
def weightList : (b : Bool) → Idx b → Idx b → List (Nat × Nat)
  | false,i,j => (smallTable.get i).get j
  | true,i,j => (largeTable.get i).get j
theorem weights (b : Bool) (i j : Idx b) : weightList b i j=compute b i j := by
  have get {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i=f i := by
    change (Vector.ofFn f)[i.val]=_
    simp
  cases b <;> simp only [weightList,smallTable,largeTable,get]
theorem weights_of_ne (b : Bool) {i j : Idx b} (h : i≠j) :
    weightList b i j=profiles (fun v => !(frozen b).contains v) (part b i) (part b j) := by
  rw [weights,compute,ite_eq_right h]
def target (b : Bool) (m : Nat) := lead b*3^m+3
private def cheap (b : Bool) (strict : Bool) (i j : Idx b) := (weightList b i j).any fun p =>
  if strict then decide (iteratedCost 2 p<target b 2) else decide (iteratedCost 2 p≤target b 2)
private def component (b : Bool) :=
  (components ((satellite b).map Fin.val) (fun n => ((satellite b).filter (fun j =>
    (satellite b).any (fun i => i.val==n && cheap b true i j))).map Fin.val)).head!
private def tag (b : Bool) (i : Idx b) := (component b).contains i.val
private def rowOK (b : Bool) (i j : Idx b) :=
  (weightList b i j).all fun p => decide (p.1≤8 ∧
    (side i≠side j → 4≤p.1+p.2) ∧
    (i≠hub b → j≠hub b → tag b i≠tag b j → target b 2 ≤ iteratedCost 2 p))
private def checks (b : Bool) :=
  (List.finRange (rank b)).all (fun i =>
    (i==hub b || (weightList b i (hub b)).contains (4,0)) &&
    (List.finRange (rank b)).all (rowOK b i)) &&
  (satellite b).all (fun i => decide (side i≠side (hub b)) &&
    (satellite b).all (fun j => decide (side i=side j))) &&
  connects (cheap b false) (satellite b) &&
  (satellite b).any (fun i => (satellite b).any (fun j => decide (tag b i≠tag b j)))
private theorem checked (b : Bool) : checks b=true := by cases b <;> native_decide
theorem coverage (b : Bool) (c : Coloring) : c∈(colorings (rotation b)).toList ↔ Coverage.valid (rotation b) c=true := by
  apply Coverage.sound_and_complete
  cases b <;> native_decide
theorem class_sizes (b : Bool) : (parts b).map List.length =
    (if b then [520,2,2,2,2] else [56,1,1,1,1,1,1]) := by cases b <;> native_decide

def Step (b : Bool) (m k : Nat) (i j : Idx b) := ∃ p∈weightList b i j, iteratedCost m p≤k
def Global (b : Bool) (m k : Nat) := ∀ i j, Path (Step b m k) i j
def Within (b : Bool) (m k : Nat) := ∀ i j : Idx b, side i=side j →
  Path (fun x y => Step b m k x y ∧ side x=side i ∧ side y=side i) i j
private theorem sat {b : Bool} {i : Idx b} : i∈satellite b ↔ i≠hub b := by simp [satellite]
private theorem data (b : Bool) :
    (∀ i : Idx b, (i=hub b ∨ (4,0)∈weightList b i (hub b)) ∧
      ∀ j : Idx b, ∀ p∈weightList b i j, p.1≤8 ∧ (side i≠side j → 4≤p.1+p.2) ∧
        (i≠hub b → j≠hub b → tag b i≠tag b j → target b 2 ≤ iteratedCost 2 p)) ∧
    (∀ i∈satellite b, side i≠side (hub b) ∧ ∀ j∈satellite b, side i=side j) ∧
    connects (cheap b false) (satellite b)=true ∧
    ∃ i∈satellite b, ∃ j∈satellite b, tag b i≠tag b j := by
  have h := checked b
  simpa [checks,rowOK,Bool.and_eq_true,and_assoc,imp_iff_not_or] using h
theorem side_of_cheap {b : Bool} {m k : Nat} {i j : Idx b} (low : k<4) (h : Step b m k i j) :
    side i=side j := by
  by_contra ne
  obtain ⟨p,hp,price⟩ := h
  have lower := (((data b).1 i).2 j p hp).2.1 ne
  have grow := Nat.mul_le_mul_right p.2 (show 1≤3^m from Nat.pow_pos (by decide))
  simp only [iteratedCost] at price
  omega
private theorem scale {p : Nat × Nat} (b : Bool) {m} (hm : 2≤m) (hf : p.1≤8) :
    (iteratedCost m p≤target b m ↔ iteratedCost 2 p≤target b 2) ∧
      (target b m ≤ iteratedCost m p ↔ target b 2 ≤ iteratedCost 2 p) := by
  have nine : 9≤3^m := Nat.pow_le_pow_right (by decide : 0<3) hm
  dsimp [iteratedCost,target]
  rcases lt_trichotomy p.2 (lead b) with lo|eq|hi
  · have le := Nat.mul_le_mul_left (3^m) (show p.2+1≤lead b by omega)
    have small := Nat.mul_le_mul_left 9 (show p.2+1≤lead b by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (3^m) (lead b)] at le
    norm_num [Nat.mul_add] at small ⊢
    omega
  · rw [eq,Nat.mul_comm (3^m) (lead b),Nat.mul_comm 9 (lead b)]
    omega
  · have le := Nat.mul_le_mul_left (3^m) (show lead b+1≤p.2 by omega)
    have small := Nat.mul_le_mul_left 9 (show lead b+1≤p.2 by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (3^m) (lead b)] at le
    norm_num [Nat.mul_add] at small ⊢
    omega
private theorem invariant {X Y : Type} {R : X → X → Prop} (f : X → Y) (step : ∀ {a b}, R a b → f a=f b)
    {a b} (p : Path R a b) : f a=f b := by
  induction p with
  | refl => rfl
  | edge e => exact step e
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
def label (b : Bool) (x : Coloring) := ((List.finRange (rank b)).find? (fun i => (part b i).contains x)).getD (hub b)
def Single (b : Bool) (x y : Coloring) := Coverage.valid (rotation b) x=true ∧ Coverage.valid (rotation b) y=true ∧
  (switches (rotation b) x).contains y=true
theorem components_checked (b : Bool) :
    (∀ i : Idx b, connects (fun a y => (switches (rotation b) a).contains y) (part b i)=true ∧
      (part b i).all (fun x => Coverage.valid (rotation b) x && decide (label b x=i ∧ plusCount x%4=side i))=true) ∧
    (colorings (rotation b)).toList.all (fun x => (part b (label b x)).contains x &&
      (switches (rotation b) x).all (fun y => label b x==label b y))=true := by
  cases b <;> native_decide
theorem seed_components (b : Bool) {x y : Coloring} (hx : Coverage.valid (rotation b) x=true)
    (hy : Coverage.valid (rotation b) y=true) : Path (Single b) x y ↔ label b x=label b y := by
  have member {x} (v : Coverage.valid (rotation b) x=true) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (components_checked b).2 x ((coverage b x).mpr v))
  constructor
  · apply invariant
    rintro a c ⟨va,_,step⟩
    exact eq_of_beq (List.all_eq_true.mp (member va).2 c (List.contains_iff_mem.mp step))
  · intro eq
    have valid {i : Idx b} {a : Coloring} (h : a∈part b i) :=
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ((components_checked b).1 i).2 a h)).1
    apply connects_sound _ _ ((components_checked b).1 (label b x)).1 _ id _ x
      (List.contains_iff_mem.mp (member hx).1) y (eq ▸ List.contains_iff_mem.mp (member hy).1)
    exact fun _ ha _ hb e => .edge ⟨valid ha,valid hb,e⟩
theorem global_threshold (b : Bool) (m : Nat) : LeastAt (Global b m) 4 := by
  obtain ⟨star,par,conn,i,hi,j,hj,diff⟩ := data b
  constructor
  · have reach (a : Idx b) : Path (Step b m 4) a (hub b) := by
      rcases (star a).1 with rfl|h
      · exact .refl _
      · exact .edge ⟨(4,0),h,by simp [iteratedCost]⟩
    exact fun x y => .trans (reach x) (.symm (reach y))
  · intro k low paths
    exact (par i hi).1 (invariant side (side_of_cheap low) (paths i (hub b)))
theorem within_threshold (b : Bool) {m : Nat} (hm : 2≤m) : LeastAt (Within b m) (target b m) := by
  obtain ⟨star,par,conn,i,hi,j,hj,diff⟩ := data b
  constructor
  · intro a z eq
    by_cases ah : a=hub b
    · have zh : z=hub b := by
        by_contra ne
        exact (par z (sat.mpr ne)).1 (eq.symm.trans (congrArg side ah))
      rw [ah,zh]; exact .refl _
    · have aa := sat.mpr ah
      have zz : z∈satellite b := sat.mpr (fun h => (par a aa).1 (eq.trans (congrArg side h)))
      apply connects_sound _ _ conn _ id _ a aa z zz
      intro u hu v hv h
      obtain ⟨p,hp,test⟩ := List.any_eq_true.mp h
      exact .edge ⟨⟨p,hp,(scale b hm ((star u).2 v p hp).1).1.mpr (of_decide_eq_true test)⟩,
        (par u hu).2 a aa,(par v hv).2 a aa⟩
  · intro k low paths
    have one {x y : Idx b} (h : Step b m k x y ∧ side x=side i ∧ side y=side i) : tag b x=tag b y := by
      by_contra ne
      have nx : x≠hub b := fun e => (par i hi).1 (h.2.1.symm.trans (congrArg side e))
      have ny : y≠hub b := fun e => (par i hi).1 (h.2.2.symm.trans (congrArg side e))
      obtain ⟨p,hp,price⟩ := h.1
      have bound := (star x).2 y p hp
      exact (Nat.not_le_of_gt low) (((scale b hm bound.1).2.mpr (bound.2.2 nx ny ne)).trans price)
    exact diff (invariant (tag b) one (paths i j ((par i hi).2 j hj)))
theorem orders (b : Bool) (m : Nat) :
    (Iteration.vertices (vertices (rotation b)) (fun v => !(frozen b).contains v) m).length=8+expanding b*3^m := by
  rw [Iteration.vertex_count]
  have count : ((vertices (rotation b)).filter (fun v => !!(frozen b).contains v)).length=8 ∧
      ((vertices (rotation b)).filter (fun v => !(frozen b).contains v)).length=expanding b := by cases b <;> native_decide
  rw [count.1,count.2,Nat.mul_comm]
theorem limiting_slope (b : Bool) : Filter.Tendsto
    (fun m : Nat => (target b m : ℝ)/(8+(expanding b : ℝ)*3^m))
    Filter.atTop (nhds ((lead b : ℝ)/(expanding b : ℝ))) := by
  have decay : Filter.Tendsto (fun m : Nat => (1/3:ℝ)^m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have pos : (0:ℝ)<expanding b := by cases b <;> norm_num [expanding]
  have upper := (tendsto_const_nhds (x:=(lead b : ℝ))).add ((tendsto_const_nhds (x:=(3:ℝ))).mul decay)
  have lower := (tendsto_const_nhds (x:=(expanding b : ℝ))).add ((tendsto_const_nhds (x:=(8:ℝ))).mul decay)
  have ratio : Filter.Tendsto (fun m : Nat =>
      ((lead b : ℝ)+3*(1/3:ℝ)^m)/((expanding b : ℝ)+8*(1/3:ℝ)^m)) Filter.atTop
      (nhds ((lead b : ℝ)/(expanding b : ℝ))) := by
    simpa only [mul_zero,add_zero,Pi.div_def] using upper.div lower (by simpa using ne_of_gt pos)
  refine ratio.congr' (Filter.Eventually.of_forall (fun m => ?_))
  simp only [target,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
  field_simp
  <;> ring
end ParityTunneling.SecondarySeeds
