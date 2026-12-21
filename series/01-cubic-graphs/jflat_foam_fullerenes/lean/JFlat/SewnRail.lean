/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnGates

/-! Rectangles at the ends of the strip. The test for their vertical
    sides requires evidence of two genuinely different sheet classes.
    The index is used only in this direction, by checking invariance
    on the actual list of port matches. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
open Rays

def sorted (w : Web) (e : Nat) : Nat × Nat :=
  let (i,k) := ends ((mesh w).getD default) e
  (min i k,max i k)

def key (a : Input) (j : Nat) (s : Slot) : Nat × Nat :=
  let l := legs a j s.1
  let i := l.idxOf s.2
  if l.contains s.2 then (0,match j with
    | 0 => i
    | 1 => i/2
    | 2 => 0
    | _ => if i == 0 || i == 3 then 0 else 1)
  else if s.2 == a.mark then (1,s.1.toNat) else (2,s.2)

def separateEnds (a : Input) (j : Nat) :=
  (routes a j).all fun t => key a j (false,t.1) == key a j (true,t.2)

structure Rail where
  w : Web
  o : Bool
  x : Nat
  y : Nat

def rail (a : Input) (j : Nat) (s : Slot) : Rail :=
  let w := graph a j s.1
  let r := sorted w s.2
  ⟨w,s.1,r.1,r.2⟩

namespace Rail
variable (d : Rail)
def u := node d.w d.o 0 d.x
def v := node d.w d.o 0 d.y
def p := node d.w d.o 2 d.x
def q := node d.w d.o 2 d.y
def first (s : Slot) : Cell := ⟨s,d.u,d.v,d.q⟩
def second (s : Slot) : Cell := ⟨s,d.u,d.q,d.p⟩
def core (A : Cell) :=
  let x := d.p
  let y := d.q
  (nodes A).all fun p => p == x || p == y || p.h == 3
def inBand (s : Slot) (A : Cell) := A == d.first s || A == d.second s || d.core A

def fork (a : Input) (j : Nat) (S : List Cell) (s : Slot) (p : Node) :=
  S.any fun B => (nodes B).contains p && key a j B.owner != key a j s

def checked (a : Input) (j : Nat) (S : List Cell) (s : Slot) :=
  let l := d.u
  let r := d.v
  fork a j S s l && fork a j S s r &&
    (S.all fun B => !(pair B l r) || B.owner == s) &&
    (ribbon a j s).all (d.inBand s)

end Rail

def rails (a : Input) (j : Nat) :=
  let S := scene a j
  separateEnds a j && (slots a j).all fun s => (rail a j s).checked a j S s

variable {a : Input} {j : Nat} {s t : Slot} {A : Cell}

theorem same_key (k : separateEnds a j = true) (h : Related a j s t) : key a j s = key a j t := by
  induction h with
  | rel s t u =>
    cases u with
    | thru i l m => exact eq_of_beq (List.all_eq_true.mp k (i,l) m)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ p q => exact p.trans q

theorem at_rail (h : rails a j = true) (hs : Present a j s) :
    (rail a j s).checked a j (scene a j) s = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 s (slot_iff.mpr hs)

theorem band_ok (h : rails a j = true) (hs : Present a j s) (m : A ∈ ribbon a j s) :
    (rail a j s).inBand s A = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (at_rail h hs)).2 _ m

theorem first_in (a : Input) (j : Nat) (s : Slot) :
    (rail a j s).first s ∈ ribbon a j s := by
  unfold ribbon
  dsimp only
  exact List.mem_cons_self

theorem second_in (a : Input) (j : Nat) (s : Slot) :
    (rail a j s).second s ∈ ribbon a j s := by
  unfold ribbon
  dsimp only
  exact List.mem_cons_of_mem _ List.mem_cons_self

noncomputable section
def blend (u v : PL.Plane) (t : ℝ) := (1-t) • u + t • v

namespace Rail
variable (d : Rail)
def left := PL.xy d.u.point
def right := PL.xy d.v.point
def along (s : ℝ) := blend d.left d.right s
def Arc (x : PL.Plane) := ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ d.along s = x

theorem u_eq : d.u.point = PL.atLevel d.left (level d.o 0) := by
  change d.u.point = PL.atLevel (PL.xy d.u.point) (level d.o 0)
  cases d with
  | mk w o x y => cases o <;> norm_num [u,node,projected,Node.point,band,PL.atLevel,PL.xy,level]

theorem v_eq : d.v.point = PL.atLevel d.right (level d.o 0) := by
  change d.v.point = PL.atLevel (PL.xy d.v.point) (level d.o 0)
  cases d with
  | mk w o x y => cases o <;> norm_num [v,node,projected,Node.point,band,PL.atLevel,PL.xy,level]

theorem p_eq : d.p.point = PL.atLevel d.left (level d.o 1) := by
  cases d with
  | mk w o x y => cases o <;> norm_num [left,u,p,node,projected,Node.point,band,PL.atLevel,PL.xy,level]

theorem q_eq : d.q.point = PL.atLevel d.right (level d.o 1) := by
  cases d with
  | mk w o x y => cases o <;> norm_num [right,v,q,node,projected,Node.point,band,PL.atLevel,PL.xy,level]

theorem bottom (s : ℝ) : mix d.u.point d.v.point s = PL.atLevel (d.along s) (level d.o 0) := by
  rw [u_eq,v_eq]
  simp [mix,along,blend,PL.atLevel]
  ring

theorem rectangle (s : Slot) {r t : ℝ} (hr : 0 ≤ r) (lr : r ≤ 1) (ht : 0 ≤ t) (lt : t ≤ 1) :
    PL.atLevel (d.along r) (level d.o t) ∈ Closed (d.first s) ∨
    PL.atLevel (d.along r) (level d.o t) ∈ Closed (d.second s) := by
  rcases le_total t r with l|l
  · left
    refine ⟨1-r,r-t,t,sub_nonneg.mpr lr,sub_nonneg.mpr l,ht,by ring,?_⟩
    simp only [first,d.u_eq,d.v_eq,d.q_eq]
    ext <;> simp [Tri.bary,PL.atLevel,along,blend,level] <;> first | ring1 | split_ifs <;> ring
  · right
    refine ⟨1-t,r,t-r,sub_nonneg.mpr lt,hr,sub_nonneg.mpr l,by ring,?_⟩
    simp only [second,d.u_eq,d.q_eq,d.p_eq]
    ext <;> simp [Tri.bary,PL.atLevel,along,blend,level] <;> first | ring1 | split_ifs <;> ring

end Rail
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
