/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellStack
import JFlat.PathResult

/-! Uncolored cuts. Overlaps are conditions on sets of the sphere.
Only after choosing a boundary coloring do we retain or omit each
labelled piece. A repeated label may occur at two different ports. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {a b r t : ℝ} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}

abbrev Sketch := List (ℕ × Set Space)
abbrev Ink := ℕ → Prop

def select (I : Ink) (i : ℕ) (S : Set Space) := {x | I i ∧ x ∈ S}

def showAt (I : Ink) : Sketch → Set Space
  | [] => ∅
  | (i,S) :: R => select I i S ∪ showAt I R

theorem shown {R : Sketch} {I : Ink} :
    x ∈ showAt I R ↔ ∃ e ∈ R, I e.1 ∧ x ∈ e.2 := by
  induction R with
  | nil => simp [showAt]
  | cons e R ih =>
    rcases e with ⟨i,S⟩
    simp [showAt,select,ih]

theorem lit {I : Ink} {i : ℕ} (p : I i) (S : Set Space) : select I i S = S := by
  ext; simp [select,p]

theorem dark {I : Ink} {i : ℕ} (p : ¬I i) (S : Set Space) : select I i S = ∅ := by
  ext; simp [select,p]

/-- Every external segment meeting the disk is incident to a gate
at that point with the same port label. -/
def Lands (R : Sketch) (D : Set Space) (G : Sketch) :=
  ∀ e ∈ R, e.2 ∩ D ⊆ showAt (· = e.1) G

theorem Lands.seen {R G : Sketch} (p : Lands R S G) (I : Ink) :
    showAt I R ∩ S ⊆ showAt I G := by
  rintro x ⟨h,k⟩
  obtain ⟨e,b,l,t⟩ := shown.mp h
  obtain ⟨j,z,o,u⟩ := shown.mp (p e b ⟨t,k⟩)
  exact shown.mpr ⟨j,z,o.symm ▸ l,u⟩

inductive CellTree : Set Space → Prop
  | block {S : Set Space} : Block S → S.Nonempty → CellTree S
  | weld {S T : Set Space} : CellTree S → CellTree T → CellTree (S ∩ T) → CellTree (S ∪ T)

theorem CellTree.count (p : CellTree S) : Covered S ∧ Sweep.euler S = 1 := by
  induction p with
  | block b e => exact ⟨Pieces.single b,Sweep.read (solid b.1 b.2 e)⟩
  | weld _ _ _ i j k => exact ⟨i.1.join j.1,by rw [i.1.add j.1,i.2,j.2,k.2]; decide⟩

theorem separate (u : CellTree S) (v : CellTree T) (k : Disjoint S T) :
    Sweep.euler (S ∪ T) = 2 := by
  rw [u.count.1.add v.count.1,u.count.2,v.count.2,disjoint_iff_inter_eq_empty.mp k,
    Sweep.read (blank 3)]
  decide

structure Board where
  outer : Sketch
  inner : Sketch
  panel : Sketch

namespace Board
variable {F : Board}

def read (F : Board) (I : Ink) : Beam := ⟨showAt I F.outer,showAt I F.inner,showAt I F.panel⟩

structure Drawn (F : Board) : Prop where
  edges : ∀ e ∈ F.outer, Wires e.2 ∧ OnSphere e.2
  faces : ∀ e ∈ F.panel, PL.Polyhedral e.2 ∧ OnSphere e.2

theorem displayed {R : Sketch} (I : Ink) {P : Set Space → Prop}
    (blank : P ∅) (join : ∀ {X Y}, P X → P Y → P (X ∪ Y))
    (p : ∀ e ∈ R, P e.2 ∧ OnSphere e.2) : P (showAt I R) ∧ OnSphere (showAt I R) := by
  induction R with
  | nil => exact ⟨blank,fun _ h => h.elim⟩
  | cons e R ih =>
    obtain ⟨i,S⟩ := e
    have v := p _ (List.mem_cons_self ..)
    have q := ih (fun a h => p _ (List.mem_cons_of_mem _ h))
    rw [showAt]
    by_cases i' : I i
    · rw [lit i']
      exact ⟨join v.1 q.1,v.2.union q.2⟩
    · rwa [dark i',empty_union]

theorem Drawn.valid (d : Drawn F) {I : Ink}
    (h : showAt I F.outer ⊆ showAt I F.inner ∪ showAt I F.panel) : (F.read I).Valid := by
  have r := displayed I (P := Wires) .nil (fun x y => x.join y) d.edges
  have s := displayed I (P := PL.Polyhedral) .empty (fun x y => .join x y) d.faces
  exact ⟨r.1,r.2,s.1,s.2,h⟩

end Board

def retain (c : Paint) (k : ℕ) : Ink := fun e => hue c e ≠ k
def all : Ink := fun _ => True

theorem zero : Sweep.euler (∅ : Set Space) = 0 := Sweep.read (blank 3)
theorem none_gain (S : Set Space) :
    Sweep.euler (∅ : Set Space) - Sweep.euler (S ∩ ∅) = 0 := by simp

end
end JFlat.Disk.Unbounded.Shell

/-! Local instructions on an uncolored sphere. X and Y denote
continued arcs. In the triangle they meet at the lower vertex.
In the zip they lie on opposite wings and miss one another. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}

def two (R : Sketch) (a e f : ℕ) (E F D : Set Space) : Board :=
  ⟨(e,E)::(f,F)::R,(a,E)::R,[(f,D)]⟩

def three (R : Sketch) (a c₀ e f g : ℕ) (E F G D : Set Space) : Board :=
  ⟨(e,E)::(f,F)::(g,G)::R,(a,E)::(c₀,F)::R,[(g,D)]⟩

def four (R : Sketch) (a c₀ e f g h : ℕ) (E F G H D : Set Space) : Board :=
  ⟨(e,E)::(f,F)::(g,G)::(h,H)::R,(a,E)::(c₀,G)::R,[(f,D)]⟩

def wings (R : Sketch) (a b e : ℕ) (X Y E F G H U : Set Space) : Board :=
  ⟨(a,E)::(b,F)::(e,U)::R,(a,X)::(b,Y)::R,[(a,G),(b,H)]⟩

def last (n : ℕ) (X D : Set Space) : Board := ⟨[(n,X)],[],[(n,D)]⟩

structure Bigon (R : Sketch) (a b : ℕ) (E F D : Set Space) : Prop where
  disk : CellTree D
  arc : CellTree E
  first : E ⊆ D
  second : F ⊆ D
  contact : Lands R D [(a,E),(b,E)]

structure Triangle (R : Sketch) (a b c₀ : ℕ) (E F G D : Set Space) : Prop where
  disk : CellTree D
  left : CellTree E
  right : CellTree F
  first : E ⊆ D
  second : F ⊆ D
  third : G ⊆ D
  contact : Lands R D [(a,E),(c₀,F),(b,E ∩ F)]

structure Square (R : Sketch) (a b c₀ d : ℕ) (E F G H D : Set Space) : Prop where
  disk : CellTree D
  left : CellTree E
  right : CellTree G
  apart : Disjoint E G
  first : E ⊆ D
  second : F ⊆ D
  third : G ⊆ D
  fourth : H ⊆ D
  contact : Lands R D [(a,E),(b,E),(c₀,G),(d,G)]

structure Zip (R : Sketch) (a d b c₀ : ℕ) (X Y E F G H U : Set Space) : Prop where
  left : CellTree G
  right : CellTree H
  common : CellTree (G ∩ H)
  low : CellTree X
  high : CellTree Y
  left_arc : X ⊆ G
  right_arc : Y ⊆ H
  first : E ⊆ G
  second : F ⊆ H
  seam : U ⊆ G ∩ H
  apart : Disjoint X H
  far : Disjoint Y G
  left_ports : Lands R G [(a,X),(d,X)]
  right_ports : Lands R H [(b,Y),(c₀,Y)]

inductive Move : Patch → Board → Prop
  | zip {R : Sketch} {a d b c₀ e n : ℕ} {X Y E F G H U : Set Space} : Zip R a d b c₀ X Y E F G H U →
      Move ⟨[e],[a,d,b,c₀],n⟩ (wings R a b e X Y E F G H U)
  | bigon {R : Sketch} {a b e f n : ℕ} {E F D : Set Space} : Bigon R a b E F D → Move ⟨[e,f],[a,b],n⟩ (two R a e f E F D)
  | triangle {R : Sketch} {a b c₀ e f g n : ℕ} {E F G D : Set Space} : Triangle R a b c₀ E F G D →
      Move ⟨[e,f,g],[a,b,c₀],n⟩ (three R a c₀ e f g E F G D)
  | square {R : Sketch} {a b c₀ d e f g h n : ℕ} {E F G H D : Set Space} : Square R a b c₀ d E F G H D →
      Move ⟨[e,f,g,h],[a,b,c₀,d],n⟩ (four R a c₀ e f g h E F G H D)

def Fresh (Q : Board) (I : Ink) :=
  showAt I Q.outer ⊆ showAt I Q.inner ∪ showAt I Q.panel

structure Proper (z : Patch) (c : Paint) : Prop where
  agree : EqualOn (hue c) (joins z)
  colors : ∃ q, model z = some q ∧ Tait q.tile.ridges (hue c)

theorem Move.full {Q : Board} (m : Move z Q) : Fresh Q all := by
  cases m with
  | zip j =>
    have l := j.first
    have r := j.second
    have s := j.seam
    simp only [Fresh,wings,showAt,select,all,Set.subset_def,mem_ofPred_eq,mem_union,mem_empty_iff_false]
    grind
  | bigon j =>
    have r := j.second
    simp only [Fresh,two,showAt,select,all,Set.subset_def,mem_ofPred_eq,mem_union,mem_empty_iff_false]
    grind
  | triangle j =>
    have r := j.third
    simp only [Fresh,three,showAt,select,all,Set.subset_def,mem_ofPred_eq,mem_union,mem_empty_iff_false]
    grind
  | square j =>
    have r := j.second
    have s := j.fourth
    simp only [Fresh,four,showAt,select,all,Set.subset_def,mem_ofPred_eq,mem_union,mem_empty_iff_false]
    grind

end
end JFlat.Disk.Unbounded.Shell

/-! The bigon panel has the color of the removed rim. The overlap is
the continued arc precisely when that arc survives. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}

def Computes (z : Patch) (Q : Board) (c : Paint) (k : ℕ) :=
  Fresh Q (retain c k) ∧ (Q.read (retain c k)).gain = rule z c k

theorem Bigon.count (p : Bigon R a b E F D)
    (q : Proper ⟨[e,f],[a,b],n⟩ c) (_hk : k < 3) :
    Computes ⟨[e,f],[a,b],n⟩ (two R a e f E F D) c k := by
  obtain ⟨u,v⟩ := q
  simp [EqualOn,joins,model,Tile.ridges] at u v
  have ridge := v (e,f,a) (by simp)
  dsimp only at ridge
  have ab : hue c a = hue c b := by tauto
  have ex := p.contact.seen (retain c k)
  have ed := p.first
  have fd := p.second
  have meet : (select (retain c k) a E ∪ showAt (retain c k) R) ∩ D =
      select (retain c k) a E := by
    ext x
    have m : x ∈ showAt (retain c k) R ∩ D → _ := fun i => ex (a := x) i
    simp [showAt,select,retain,← ab] at m
    simp [select,retain]
    have s : x ∈ E → x ∈ D := fun i => ed i
    tauto
  constructor
  · simp [Fresh,two,showAt,select,retain,Set.subset_def]
    grind
  · simp only [Beam.gain,Board.read,two,showAt,union_empty,rule]
    by_cases h : hue c f = k
    · have u : hue c a ≠ k := by omega
      rw [dark (show ¬retain c k f by exact not_not.mpr h),none_gain,ite_eq_right u]
    · rw [lit (show retain c k f from h),meet,p.disk.count.2]
      by_cases i : hue c a = k
      · rw [dark (show ¬retain c k a by exact not_not.mpr i),zero,ite_eq_left i]; decide
      · rw [lit (show retain c k a from i),p.arc.count.2,ite_eq_right i]; decide

end
end JFlat.Disk.Unbounded.Shell

/-! The third port of a triangle can contact both continued arcs at
their common endpoint. If the panel survives, exactly one arc does. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}

theorem Triangle.count (p : Triangle R a b c₀ E F G D)
    (q : Proper ⟨[e,f,g],[a,b,c₀],n⟩ c) (hk : k < 3) :
    Computes ⟨[e,f,g],[a,b,c₀],n⟩ (three R a c₀ e f g E F G D) c k := by
  obtain ⟨_,v⟩ := q
  simp [model,Tile.ridges] at v
  have i := v (g,a,e) (by simp)
  have j := v (e,b,f) (by simp)
  have l := v (f,c₀,g) (by simp)
  have r := v (a,b,c₀) (by simp)
  dsimp only at i j l r
  have ed := p.first
  have fd := p.second
  have gd := p.third
  constructor
  · simp [Fresh,three,showAt,select,retain,Set.subset_def]
    grind
  · simp only [Beam.gain,Board.read,three,showAt,union_empty,rule]
    by_cases h : hue c g = k
    · rw [dark (show ¬retain c k g by exact not_not.mpr h),none_gain]
    rw [lit (show retain c k g from h),p.disk.count.2]
    have ex := p.contact.seen (retain c k)
    by_cases ka : hue c a = k
    · have kc : hue c c₀ ≠ k := by omega
      rw [dark (show ¬retain c k a by exact not_not.mpr ka),empty_union,
        lit (show retain c k c₀ from kc)]
      have z : (F ∪ showAt (retain c k) R) ∩ D = F := by
        ext x
        have m : x ∈ showAt (retain c k) R ∩ D → _ := fun o => ex (a := x) o
        simp [showAt,select,retain,ka,kc] at m
        have s : x ∈ F → x ∈ D := fun o => fd o
        simp only [mem_inter_iff,mem_union]
        tauto
      rw [z,p.right.count.2]; decide
    · have kc : hue c c₀ = k := by omega
      rw [lit (show retain c k a from ka),dark (show ¬retain c k c₀ by exact not_not.mpr kc),
        empty_union]
      have z : (E ∪ showAt (retain c k) R) ∩ D = E := by
        ext x
        have m : x ∈ showAt (retain c k) R ∩ D → _ := fun o => ex (a := x) o
        simp [showAt,select,retain,ka,kc] at m
        have s : x ∈ E → x ∈ D := fun o => ed o
        simp only [mem_inter_iff,mem_union]
        tauto
      rw [z,p.left.count.2]; decide

end
end JFlat.Disk.Unbounded.Shell

/-! The two clips of a square are disjoint. They can both disappear,
both survive, or leave one interval. The horizontal panel is shared. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}

theorem loose {a b : ℕ} (p : CellTree X) (q : CellTree Y) (s : Disjoint X Y)
    (c : Paint) (k : ℕ) :
    Sweep.euler (select (retain c k) a X ∪ select (retain c k) b Y) =
    keep c k a + keep c k b := by
  by_cases l : hue c a = k <;> by_cases r : hue c b = k <;>
    simp [select,retain,l,r,keep,zero,p.count.2,q.count.2,separate p q s]

theorem Square.count (p : Square R a b c₀ d E F G H D)
    (q : Proper ⟨[e,f,g,h],[a,b,c₀,d],n⟩ c) (hk : k < 3) :
    Computes ⟨[e,f,g,h],[a,b,c₀,d],n⟩ (four R a c₀ e f g h E F G H D) c k := by
  obtain ⟨u,v⟩ := q
  simp [EqualOn,joins,model,Tile.ridges] at u v
  have i := v (a,e,f) (by simp)
  have j := v (c₀,g,f) (by simp)
  dsimp only at i j
  obtain ⟨ab,cd,fh⟩ := u
  have ed := p.first
  have fd := p.second
  have gd := p.third
  have hd := p.fourth
  constructor
  · simp [Fresh,four,showAt,select,retain,Set.subset_def]
    grind
  · simp only [Beam.gain,Board.read,four,showAt,union_empty,rule]
    by_cases m : hue c f = k
    · rw [dark (show ¬retain c k f by exact not_not.mpr m),none_gain]
      split_ifs <;> omega
    have ex := p.contact.seen (retain c k)
    have meet : (select (retain c k) a E ∪ (select (retain c k) c₀ G ∪ showAt (retain c k) R)) ∩ D =
        select (retain c k) a E ∪ select (retain c k) c₀ G := by
      ext x
      have w : x ∈ showAt (retain c k) R ∩ D → _ := fun o => ex (a := x) o
      simp [showAt,select,retain,← ab,← cd] at w
      have l : x ∈ E → x ∈ D := fun o => ed o
      have r : x ∈ G → x ∈ D := fun o => gd o
      simp [select,retain]
      tauto
    rw [lit (show retain c k f from m),p.disk.count.2,meet,loose p.left p.right p.apart]
    unfold keep
    split_ifs <;> omega

end
end JFlat.Disk.Unbounded.Shell

/-! In a reversed zip the two wings meet along the old seam.
Their union has Euler count one. The two lower arcs do not meet. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}

theorem Zip.count (p : Zip R a d b c₀ X Y E F G H U)
    (q : Proper ⟨[e],[a,d,b,c₀],n⟩ c) (hk : k < 3) :
    Computes ⟨[e],[a,d,b,c₀],n⟩ (wings R a b e X Y E F G H U) c k := by
  obtain ⟨u,v⟩ := q
  simp [EqualOn,joins,model,Tile.ridges] at u v
  have i := v (a,b,e) (by simp)
  dsimp only at i
  obtain ⟨ad,bc⟩ := u
  have l := p.first
  have r := p.second
  have s := p.seam
  constructor
  · simp [Fresh,wings,showAt,select,retain,Set.subset_def]
    grind
  · simp only [Beam.gain,Board.read,wings,showAt,union_empty,rule]
    have ex := p.left_ports.seen (retain c k)
    have ey := p.right_ports.seen (retain c k)
    have meet : (select (retain c k) a X ∪ (select (retain c k) b Y ∪ showAt (retain c k) R)) ∩
          (select (retain c k) a G ∪ select (retain c k) b H) =
        select (retain c k) a X ∪ select (retain c k) b Y := by
      ext x
      have w : x ∈ showAt (retain c k) R ∩ G → _ := fun o => ex (a := x) o
      have t : x ∈ showAt (retain c k) R ∩ H → _ := fun o => ey (a := x) o
      simp [showAt,select,retain,← ad] at w
      simp [showAt,select,retain,← bc] at t
      have m : x ∈ X → x ∈ G := fun o => p.left_arc o
      have n : x ∈ Y → x ∈ H := fun o => p.right_arc o
      simp [select,retain]
      grind only
    have both := CellTree.weld p.left p.right p.common
    have sep : Disjoint X Y := p.apart.mono_right p.right_arc
    rw [meet,loose p.low p.high sep]
    have ink : Sweep.euler (select (retain c k) a G ∪ select (retain c k) b H) = 1 := by
      by_cases m : hue c a = k
      · have t : hue c b ≠ k := by omega
        simp [select,retain,m,t,p.right.count.2]
      by_cases t : hue c b = k
      · simp [select,retain,m,t,p.left.count.2]
      simp [select,retain,m,t,both.count.2]
    rw [ink]
    unfold keep
    split_ifs <;> omega

theorem Move.computes {Q : Board} (p : Move z Q) (q : Proper z c) (hk : k < 3) :
    Computes z Q c k := by
  cases p with
  | zip r => exact r.count q hk
  | bigon r => exact r.count q hk
  | triangle r => exact r.count q hk
  | square r => exact r.count q hk

end
end JFlat.Disk.Unbounded.Shell
