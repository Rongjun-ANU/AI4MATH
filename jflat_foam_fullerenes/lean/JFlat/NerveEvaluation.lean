/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.OrdinaryPairs

/-! Compare the integral to the Euler characteristic of a finite nerve.
Sublists enumerate subsets of indices, including when sets repeat. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
noncomputable section
open Set Topology Rays
open scoped Classical

namespace Nerve

def total : List Piece → Piece
  | [] => ∅
  | A :: L => A ∪ total L

def meet (T : Piece) : List Piece → Piece
  | [] => T
  | A :: L => meet (A ∩ T) L

def hit (T : Piece) : ℤ := if T.Nonempty then 1 else 0

def sign (T : Piece) (s : List Piece) : ℤ :=
  (-1 : ℤ)^s.length * hit (meet T s)

/-- Subtracting the alternating sum from the empty term cancels
the empty simplex and assigns each nonempty simplex its usual sign. -/
def count (T : Piece) (L : List Piece) : ℤ :=
  hit T - (L.sublists'.map (sign T)).sum

theorem cons (T A : Piece) (L : List Piece) :
    count T (A :: L) = hit (A ∩ T) + count T L - count (A ∩ T) L := by
  have eq : sign T ∘ List.cons A = fun l => -sign (A ∩ T) l := by
    funext l
    simp [sign,meet,pow_succ]
  have neg (s : List (List Piece)) :
      (s.map (fun l => -sign (A ∩ T) l)).sum = -(s.map (sign (A ∩ T))).sum := by
    induction s with
    | nil => simp
    | cons a s ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  simp only [count,List.sublists'_cons,List.map_append,List.sum_append,List.map_map,eq,neg]
  ring

theorem clip {L : List Piece} (h : ∀ A ∈ L, Block A) {T : Piece}
    (k : Straight T) (c : IsClosed T) :
    Covered (total L ∩ T) ∧ euler (total L ∩ T) = count T L := by
  induction L generalizing T with
  | nil =>
    rw [total,empty_inter]
    refine ⟨.nil,?_⟩
    simp [count,sign,meet,read (blank 3)]
  | cons A L ih =>
    have b := h A (by simp)
    have d : Block (A ∩ T) := ⟨b.1.inter_right c,b.2.inter k⟩
    have e : euler (A ∩ T) = hit (A ∩ T) := by
      rcases (A ∩ T).eq_empty_or_nonempty with z|r
      · rw [z,read (blank 3)]
        simp [hit]
      · rw [read (solid d.1 d.2 r),hit,ite_eq_left r]
    have p := ih (fun B m => h B (List.mem_cons_of_mem _ m)) k c
    have q := ih (fun B m => h B (List.mem_cons_of_mem _ m)) d.2 d.1.isClosed
    have u : Covered (A ∩ T) := Pieces.single d
    rw [total,union_inter_distrib_right]
    refine ⟨u.join p.1,?_⟩
    rw [u.add p.1,e,p.2,show (A ∩ T) ∩ (total L ∩ T) = total L ∩ (A ∩ T)
      by ext; simp; tauto,q.2,cons]

theorem formula {L : List Piece} (h : ∀ A ∈ L, Block A) :
    euler (total L) = count univ L := by
  simpa using (clip h (T := univ) (fun _ _ _ _ _ _ => trivial) isClosed_univ).2

theorem exists_cover {S : Piece} (p : Covered S) :
    ∃ L : List Piece, (∀ A ∈ L, Block A) ∧ total L = S := by
  induction p with
  | nil => exact ⟨[],by simp,rfl⟩
  | @cons A B b _ ih =>
    obtain ⟨L,h,rfl⟩ := ih
    exact ⟨A :: L,by simpa using And.intro b h,rfl⟩

end Nerve
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep

/-! Every two-color exponent in the intrinsic formula admits a cover
by compact convex sets. Every such cover gives the same nerve count. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Film Film.Boundary
open PL (xy atLevel)

open Sweep

def FromNerve (U : Piece) (z : ℤ) :=
  (∃ L : List Piece, (∀ A ∈ L, Block A) ∧ Nerve.total L = U) ∧
  ∀ L : List Piece, (∀ A ∈ L, Block A) → Nerve.total L = U → Nerve.count univ L = z

theorem from_nerve {U : Piece} {n : ℤ} (p : Value U n) : FromNerve U n :=
  ⟨Nerve.exists_cover p.1,by
    intro L h e
    rw [← Nerve.formula h,e,Sweep.read p.2]⟩

theorem nerve_pair {F : Family V} (p : Physical F) (X Y : F.Generator) :
    let S := F.sheet X Y
    ∀ f : colors S.support S.regular, ∀ k < 3,
      FromNerve (band f.val (· ≠ k)) (chi f k) := by
  intro S f k h
  obtain ⟨t, rfl⟩ := (identify_colors (p.2 X Y).1).surjective f
  have v := (p.2 X Y).2.1 t k h
  exact from_nerve ⟨v.1,v.1.count⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic

/-! Geometric hypotheses needed from the closed-foam theorem.
The Euler function may be supplied on all subsets. Agreement is used
only for finite unions of compact convex sets. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Film Film.Boundary
open PL (xy atLevel)

open Sheet.KR Sweep

theorem meet_iff {L : List Piece} {x : XYZ} {T : Piece} :
    x ∈ Nerve.meet T L ↔ x ∈ T ∧ ∀ A ∈ L, x ∈ A := by
  induction L generalizing T with
  | nil => simp [Nerve.meet]
  | cons A L ih => simp [Nerve.meet,ih,and_assoc,and_left_comm]

theorem total_iff {L : List Piece} {x : XYZ} :
    x ∈ Nerve.total L ↔ ∃ A ∈ L, x ∈ A := by
  induction L with
  | nil => simp [Nerve.total]
  | cons A L ih => simp [Nerve.total,ih]

def NerveLaw (E : Piece → ℤ) :=
  ∀ L : List Piece, (∀ A ∈ L, Block A) → E (Nerve.total L) = Nerve.count univ L

theorem nerve_sweep : NerveLaw Sweep.euler := fun _ h => Nerve.formula h

def weighted (E : Piece → ℤ) (S U : Piece) (dots : List (↥U)) [Finite (Components U)] : Frac :=
  let _ := finiteColors S U
  ∑ f : colors S U, (dots.map fun v => var (f.val (atom v.property))).prod /
    ((var 1 + var 2)^(E (band f.val (· ≠ 0)) / 2) *
     (var 0 + var 2)^(E (band f.val (· ≠ 1)) / 2) *
     (var 0 + var 1)^(E (band f.val (· ≠ 2)) / 2))

def evaluation (E : Piece → ℤ) (S U : Piece) (dots : List (↥U)) [Finite (Components U)] :=
  (∀ f : colors S U, ∀ k < 3, 2 ∣ E (band f.val (· ≠ k))) ∧
  ∃ P : Elementary, weighted E S U dots = emb (insertElems P)

variable {E : Piece → ℤ} {F : Family V}

theorem exponent_eq (n : NerveLaw E) (p : Physical F) (X Y : F.Generator) :
    let S := F.sheet X Y
    ∀ f : colors S.support S.regular, ∀ k < 3,
      E (band f.val (· ≠ k)) = chi f k := by
  intro S f k h
  obtain ⟨⟨L,d,t⟩,r⟩ := nerve_pair p X Y f k h
  exact (congrArg E t.symm).trans ((n L d).trans (r L d t))

theorem weighted_eq (n : NerveLaw E) (p : Physical F) (X Y : F.Generator) :
    let S := F.sheet X Y
    @weighted E S.support S.regular S.dots S.finite = rational S := by
  intro S
  have a := exponent_eq n p X Y
  rw [← (p.2 X Y).2.2.1]
  simp only [weighted,raw,S,a _ 0 (by decide),a _ 1 (by decide),a _ 2 (by decide)]

def Evaluates (E : Piece → ℤ) (F : Family V) := ∀ X Y, let S := F.sheet X Y
  @evaluation E S.support S.regular S.dots S.finite

theorem external_iff (n : NerveLaw E) (p : Physical F) :
    External F ↔ Evaluates E F := by
  unfold External Evaluates
  refine forall_congr' fun X => forall_congr' fun Y => ?_
  have a := exponent_eq n p X Y
  simp only [closed_law,evaluation,weighted_eq n p X Y,(p.2 X Y).2.2.1]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun f => ?_
  constructor
  · rintro ⟨i,j,k⟩ r s
    rw [a f r s]
    interval_cases r <;> assumption
  · intro h
    exact ⟨by rw [← a f 0 (by decide)]; exact h 0 (by decide),
      by rw [← a f 1 (by decide)]; exact h 1 (by decide),
      by rw [← a f 2 (by decide)]; exact h 2 (by decide)⟩

theorem numerical_input {l : Corners a} (n : NerveLaw E)
    (i : AtCorners G (start C) l Physical)
    (t : AtCorners G (start C) l (fun F => Evaluates E F)) : KR G C l :=
  standard_input i
    ⟨(external_iff n i.x).mpr t.x,(external_iff n i.y).mpr t.y,
     (external_iff n i.z).mpr t.z,(external_iff n i.w).mpr t.w⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic

/-! The marked application works with any such Euler function. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

open Film Film.Boundary
open PL (xy atLevel)

theorem marked_nerve :
    (∃ (t : Frame) (p : cFrame = some t),
      Drawings (c_geometry p) 1 pentagon ∧ Realized (c_geometry p) ∧ Four (c_geometry p) ∧
      Views (c_geometry p) ∧ ExactCuts (c_geometry p) ∧
      ∀ C : Selection, ∃ i : AtCorners (c_geometry p) (start C.extend) (c_corners p) Physical,
        ∀ (E : Piece → ℤ) (n : NerveLaw E) (h : AtCorners (c_geometry p) (start C.extend) (c_corners p) (fun F => Evaluates E F)),
          First p (numerical_input n i h)) ∧
    (∃ (t u v : Frame) (p : wFrames = some (t,u,v)),
      Notebook.Matches t.input ∧ Drawings (w_geometry p) 1 Notebook.exterior ∧
      Realized (w_geometry p) ∧ Four (w_geometry p) ∧ Views (w_geometry p) ∧ ExactCuts (w_geometry p) ∧
      ∀ C : Selection, ∃ i : AtCorners (w_geometry p) (start C.extend) (w_corners p) Physical,
        ∀ (E : Piece → ℤ) (n : NerveLaw E) (h : AtCorners (w_geometry p) (start C.extend) (w_corners p) (fun F => Evaluates E F)),
          Second p (numerical_input n i h)) := by
  obtain ⟨⟨_,p,d,g,b,e,y⟩,⟨_,_,_,q,n,j,m,k,t,z⟩⟩ := verified_marked
  have f := film_views _ g d
  have r := film_views _ m j
  exact ⟨⟨_,p,d,g,b,f,e.1,fun C => ⟨all_pairs g _ f e.1,fun _ _ _ => y C _⟩⟩,
    ⟨_,_,_,q,n,j,m,k,r,t.1,fun C => ⟨all_pairs m _ r t.1,fun _ _ _ => z C _⟩⟩⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
