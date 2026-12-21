/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.CollaredSum
import Mathlib.Data.List.FinRange
import JFlat.MarkCount
import JFlat.IncidentColors
import JFlat.PlanarGram

/-! Replace an exponent by separate interior points. Occurrences are
numbered before choosing heights, even for a repeated owner. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Roots Set

def owners (a d : List Nat) :=
  (a.zip d).flatMap fun p => List.replicate p.2 p.1

theorem owner_in {i : Nat} {a d : List Nat} (h : i ∈ owners a d) : i ∈ a := by
  obtain ⟨⟨j,n⟩,k,r⟩ := List.mem_flatMap.mp h
  exact (List.eq_of_mem_replicate r).symm ▸ (List.of_mem_zip k).1

theorem owner_count {a d : List Nat} (len : a.length = d.length) :
    (owners a d).length = d.sum := by
  induction a generalizing d with
  | nil => cases d <;> simp_all [owners]
  | cons j a ih =>
    cases d with
    | nil => simp at len
    | cons n d =>
      have l := ih (d:=d) (by simpa using len)
      change (List.replicate n j ++ owners a d).length = (n::d).sum
      rw [List.length_append,List.length_replicate,l,List.sum_cons]

theorem owner_value {K : Type} [Field K] (r : Roots K) (a d : List Nat) (f : Nat → Nat) :
    ((owners a d).map fun i => r.w ^ f i).prod = r.dotsValue ((a.map f).zip d) := by
  induction a generalizing d with
  | nil => simp [owners,dotsValue]
  | cons j a ih =>
    cases d with
    | nil => simp [owners,dotsValue]
    | cons n d =>
      change ((List.replicate n j ++ owners a d).map fun i => r.w ^ f i).prod =
        r.dotsValue ((f j,n)::((a.map f).zip d))
      rw [List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,ih]
      rfl

theorem dot_product {K X : Type} [Field K] (r : Roots K) (a d : List Nat) (f : Nat → Nat)
    (x : Fin (owners a d).length → X) (c : X → Nat)
    (h : ∀ n, c (x n) = f ((owners a d).get n)) :
    ((List.ofFn x).map fun z => r.w ^ c z).prod = r.dotsValue ((a.map f).zip d) := by
  have k : (fun z => r.w ^ c z) ∘ x = (fun i => r.w ^ f i) ∘ (owners a d).get := by
    funext n
    exact congrArg (fun t : Nat => r.w ^ t) (h n)
  rw [List.map_ofFn,k,← List.map_ofFn,List.ofFn_get,owner_value]

namespace Cut
variable {w : Web} {p q : Path} {A : Atlas w p} {B : Atlas w q}
  {h : Aligned A} {g : Aligned B} (M : Cut h g) (V : View w)

abbrev Spot {w : Web} {p q : Path} {A : Atlas w p} {B : Atlas w q}
    (h : Aligned A) (g : Aligned B) (V : View w) :=
  ↥(h.common.collaredRegular g.common V)

def atLeft (d : List Nat) (n : Fin (owners A.sheets.marks d).length) : Spot h g V :=
  ⟨_,(M.first_dot V _ (owner_in (List.get_mem _ n)) n.val).choose⟩

def atRight (d : List Nat) (n : Fin (owners B.sheets.marks d).length) : Spot h g V :=
  ⟨_,(M.second_dot V _ (owner_in (List.get_mem _ n)) n.val).choose⟩

def spots (ds es : List Nat) := List.ofFn (M.atLeft V ds) ++ List.ofFn (M.atRight V es)

theorem distinct_spots (ds es : List Nat) : (M.spots V ds es).Nodup := by
  refine List.nodup_append'.mpr ⟨List.nodup_ofFn.mpr ?_,List.nodup_ofFn.mpr ?_,?_⟩
  · intro i j eq
    have t : h.common.baseHeight V + intervalSlot i.val =
        h.common.baseHeight V + intervalSlot j.val := congrArg PL.up (congrArg Subtype.val eq)
    exact Fin.ext (different (add_left_cancel t))
  · intro i j eq
    have t : h.common.baseHeight V + (2-intervalSlot i.val) =
        h.common.baseHeight V + (2-intervalSlot j.val) := congrArg PL.up (congrArg Subtype.val eq)
    exact Fin.ext (different (by linarith))
  · intro x hx hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,e⟩ := List.mem_ofFn.mp hy
    exact separate_sides (h:=h) (B:=B) V ((owners A.sheets.marks ds).get i)
      ((owners B.sheets.marks es).get j) i.val j.val (congrArg Subtype.val e.symm)

theorem count_spots {ds es : List Nat} (d : A.sheets.marks.length = ds.length)
    (e : B.sheets.marks.length = es.length) :
    (M.spots V ds es).length = ds.sum + es.sum := by
  rw [spots,List.length_append,List.length_ofFn,List.length_ofFn,owner_count d,owner_count e]

def spotColor (F : M.PlaneColor V) (x : Spot h g V) := F.val (atom x.property)

theorem spot_value {K : Type} [Field K] (r : Roots K) (ds es : List Nat)
    (G : M.PlaneColor V) :
    ((M.spots V ds es).map fun x => r.w ^ M.spotColor V G x).prod =
    r.dotsValue (M.readPlane V ds es G).dots := by
  obtain ⟨F,rfl⟩ := (M.dress V).surjective G
  rw [M.record_eq,spots,List.map_append,List.prod_append]
  let l := h.inks false #[] (M.left F.val)
  let t := g.inks true #[] (M.right F.val)
  have hl (n : Fin (owners A.sheets.marks ds).length) :
      M.spotColor V (M.dress V F) (M.atLeft V ds n) = l ((owners A.sheets.marks ds).get n) :=
    (M.first_dot V _ (owner_in (List.get_mem _ n)) n.val).choose_spec F.val
  have hr (n : Fin (owners B.sheets.marks es).length) :
      M.spotColor V (M.dress V F) (M.atRight V es n) = t ((owners B.sheets.marks es).get n) :=
    (M.second_dot V _ (owner_in (List.get_mem _ n)) n.val).choose_spec F.val
  rw [dot_product r _ _ l _ _ hl,dot_product r _ _ t _ _ hr]
  simp only [closedCells,dotsValue,List.map_append,List.prod_append,l,t]

end Cut
end
end JFlat.Disk.Spherical.Fixed

/-! Use pointwise incidence for the coloring test and one factor per
actual dot of the collared double. The exponents of the denominator
are still computed by cellular incidence on the two original grids. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Roots

variable {w : Web} {p q : Path} {A : Atlas w p} {B : Atlas w q}
  {h : Aligned A} {g : Aligned B} {K : Type} [Field K]

namespace Cut
variable (M : Cut h g) (V : View w)

def assignments := (M.painted V).toList.map (M.byIncidence V).symm

theorem assignments_once : (M.assignments V).Nodup ∧ ∀ F, F ∈ M.assignments V := by
  refine ⟨(Finset.nodup_toList _).map (M.byIncidence V).symm.injective,fun F => ?_⟩
  exact List.mem_map.mpr ⟨_,Finset.mem_toList.mpr (M.exhaustive V _),
    (M.byIncidence V).symm_apply_apply F⟩

def observed (ds es : List Nat) (F : {F // incidentTests h g V F}) : Term :=
  let U := (M.dress V).symm (M.byIncidence V F)
  ⟨M.joinedEuler U 0,M.joinedEuler U 1,M.joinedEuler U 2,
    (M.spots V ds es).map fun x => (F.val (atom x.property),1)⟩

def observedList (ds es : List Nat) := (M.assignments V).map (M.observed V ds es)

variable (r : Roots K)

theorem one_factor (ds es : List Nat) (G : M.PlaneColor V) :
    r.closedTerm (M.observed V ds es ((M.byIncidence V).symm G)) =
    r.closedTerm (M.readPlane V ds es G) := by
  have e := M.spot_value V r ds es G
  unfold closedTerm
  congr 1
  · change r.dotsValue ((M.spots V ds es).map fun x => (M.spotColor V G x,1)) = _
    simpa only [dotsValue,List.map_map,Function.comp_def,pow_one] using e

theorem compare (ds es : List Nat) :
    ((M.observedList V ds es).map r.closedTerm = (M.planeList V ds es).map r.closedTerm) ∧
    ((∀ t ∈ M.observedList V ds es, t.even) ↔ ∀ t ∈ M.planeList V ds es, t.even) := by
  constructor
  · simp only [observedList,planeList,assignments,List.map_map,Function.comp_def,M.one_factor]
  · simp only [observedList,planeList,assignments,List.forall_mem_map]
    rfl

theorem realized {ds es : List Nat}
    (d : ds ∈ dots (p.countP fun z => z.r.length == 2))
    (e : es ∈ dots (q.countP fun z => z.r.length == 2)) :
    (M.spots V ds es).Nodup ∧ (M.spots V ds es).length = ds.sum + es.sum ∧
    (M.assignments V).Nodup ∧ ∀ F, F ∈ M.assignments V :=
  ⟨M.distinct_spots V ds es,M.count_spots V (A.marks_length d) (B.marks_length e),
    M.assignments_once V⟩

end Cut

variable {e l : Expression} {b : Bool} {t : Frame} {j n : Nat} {a : Bits}
namespace Supported
variable (P : Supported w b e) (Q : Supported w b l) (V : View w)

def observations := e.terms.attach.flatMap fun u => l.terms.attach.flatMap fun v =>
  (P.cutAt Q u v).observedList V u.val.dots v.val.dots

theorem observed_dots (u : Index e) (v : Index l) :
    let M := P.cutAt Q u v
    let z := M.spots V u.val.dots v.val.dots
    z.Nodup ∧ z.length = u.val.dots.sum + v.val.dots.sum ∧
    (M.assignments V).Nodup ∧ ∀ F, F ∈ M.assignments V :=
  (P.cutAt Q u v).realized V (P.grading u).2 (Q.grading v).2

theorem exact_values (r : Roots K) :
    (P.observations Q V).map r.closedTerm = (P.planarRecords Q V).map r.closedTerm := by
  simp only [observations,planarRecords,List.map_flatMap]
  congr 1
  funext u
  congr 1
  funext v
  exact ((P.cutAt Q u v).compare V r _ _).1

theorem measured_points (r : Roots K) {degree : Int} {bit : Bool}
    (k : measured r (P.planarRecords Q V) degree bit) :
    measured r (P.observations Q V) degree bit := by
  unfold measured
  rw [P.exact_values Q V r]
  refine ⟨?_,k.2⟩
  intro y hy
  obtain ⟨u,hu,vv⟩ := List.mem_flatMap.mp hy
  obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp vv
  apply (((P.cutAt Q u v).compare V r u.val.dots v.val.dots).2.mpr ?_) y hz
  exact fun x hx => k.1 x (List.mem_flatMap.mpr ⟨u,hu,List.mem_flatMap.mpr ⟨v,hv,hx⟩⟩)

end Supported

theorem PlanarGram.observed {r : Roots K} (k : PlanarGram r t j n a) :
    ∃ H : Rows t j n, ∃ V : View t.input.web[j]!, ∀ i m : Fin n,
      measured r ((H.supported m).observations (H.supported i) V)
        ((t.v j m.val).degree + (t.v j i.val).degree)
        ((bitsAt a m.val).testBit i.val) := by
  obtain ⟨H,V,k⟩ := k
  exact ⟨H,V,fun i m => (H.supported m).measured_points (H.supported i) V r (k i m)⟩

end
end JFlat.Disk.Spherical.Fixed
