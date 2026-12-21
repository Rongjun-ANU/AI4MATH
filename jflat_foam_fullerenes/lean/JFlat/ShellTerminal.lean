/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellOrdinary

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Terminal
variable {o p₀ q₁ u₀ u₁ u₂ u₃ : Space}

/-- A single embedded strand between two ports, with no condition
on its parametrization beyond the closed interval. -/
def Strand (x y : Space) (S : Set Space) :=
  ∃ f : ℝ → Space, Continuous f ∧ InjOn f (Icc (-1) 1) ∧
    f (-1) = x ∧ f 1 = y ∧ f '' Icc (-1) 1 = S

theorem Strand.flip (d : Strand x y S) : Strand y x S := by
  obtain ⟨f,h,i,a,b,rfl⟩ := d
  refine ⟨fun t => f (-t),by fun_prop,?_,by simpa,by simpa,?_⟩
  · intro u m v n e
    exact neg_injective (i (by simp at m ⊢; grind) (by simp at n ⊢; grind) e)
  · ext v
    constructor
    · rintro ⟨t,m,rfl⟩
      exact ⟨-t,by simp at m ⊢; grind,rfl⟩
    · rintro ⟨t,m,rfl⟩
      exact ⟨-t,by simp at m ⊢; grind,by simp⟩

theorem Strand.chain (d : Strand x y S) (k : Strand y o T) (j : ∀ z ∈ S, z ∈ T → z = y) :
    Strand x o (S ∪ T) := by
  obtain ⟨f,h,i,a,b,rfl⟩ := d
  obtain ⟨g,h',i',a',b',rfl⟩ := k
  let F := fun t : ℝ => if t ≤ 0 then f (2*t+1) else g (2*t-1)
  have neg {t : ℝ} (m : t ≤ 0) : F t = f (2*t+1) := by simp [F,m]
  have pos {t : ℝ} (m : 0 ≤ t) : F t = g (2*t-1) := by
    rcases m.eq_or_lt with rfl|l
    · simp [F,b,a']
    · simp [F,not_le.mpr l]
  have l {t : ℝ} (m : t ∈ Icc (-1:ℝ) 1) (e : t ≤ 0) :
      2*t+1 ∈ Icc (-1:ℝ) 1 := by simp at m ⊢; constructor <;> linarith
  have r {t : ℝ} (m : t ∈ Icc (-1:ℝ) 1) (e : 0 ≤ t) :
      2*t-1 ∈ Icc (-1:ℝ) 1 := by simp at m ⊢; constructor <;> linarith
  have cross {t v : ℝ} (m : t ∈ Icc (-1:ℝ) 1) (n : v ∈ Icc (-1:ℝ) 1)
      (e : t ≤ 0) (a₀ : 0 ≤ v) (eq : F t = F v) : t = v := by
    rw [neg e,pos a₀] at eq
    have u := j _ ⟨_,l m e,rfl⟩ ⟨_,r n a₀,eq.symm⟩
    have q := i (l m e) (show (1:ℝ) ∈ Icc (-1) 1 by norm_num) (u.trans b.symm)
    have p := i' (r n a₀) (show (-1:ℝ) ∈ Icc (-1) 1 by norm_num)
      (eq.symm.trans (u.trans a'.symm))
    linarith
  refine ⟨F,?_,?_,by norm_num [F,a],by norm_num [F,b'],?_⟩
  · exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      (by intro t e; change t = 0 at e; simp [e,b,a'])
  · intro t m v n eq
    rcases le_total t 0 with u|u <;> rcases le_total v 0 with z|z
    · rw [neg u,neg z] at eq
      linarith [i (l m u) (l n z) eq]
    · exact cross m n u z eq
    · exact (cross n m z u eq.symm).symm
    · rw [pos u,pos z] at eq
      linarith [i' (r m u) (r n z) eq]
  · ext w
    constructor
    · rintro ⟨t,m,rfl⟩
      rcases le_total t 0 with u|u
      · exact .inl ⟨_,l m u,(neg u).symm⟩
      · exact .inr ⟨_,r m u,(pos u).symm⟩
    · rintro (⟨t,m,rfl⟩|⟨t,m,rfl⟩) <;> simp only [mem_Icc] at m
      · refine ⟨(t-1)/2,⟨by linarith,by linarith⟩,?_⟩
        rw [neg (by linarith)]
        congr 1
        ring
      · refine ⟨(t+1)/2,⟨by linarith,by linarith⟩,?_⟩
        rw [pos (by linarith)]
        congr 1
        ring

end Terminal
end Joint
end
end JFlat.Disk.Unbounded.Shell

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Terminal
variable {o p₀ q₁ u₀ u₁ u₂ u₃ : Space}

/-- The two strands are traversed by opposite halves of the diamond.
The only coincidences between the halves are their two endpoints. -/
theorem Strand.circle (d : Strand x y S) (k : Strand x y T)
    (j : ∀ z ∈ S, z ∈ T → z = x ∨ z = y) : Nonempty (PL.Rim ≃ₜ ↥(S ∪ T)) := by
  obtain ⟨f,h,i,a,b,rfl⟩ := d
  obtain ⟨g,h',i',a',b',rfl⟩ := k
  let F := fun t : PL.Rim => if t.val.2 ≤ 0 then f t.val.1 else g t.val.1
  have point (t : PL.Rim) : t.val.1 ∈ Icc (-1:ℝ) 1 :=
    abs_le.mp (by linarith [t.property,abs_nonneg t.val.2])
  have both (t : PL.Rim) (e : t.val.2 = 0) : f t.val.1 = g t.val.1 := by
    have m := t.property
    rw [e,abs_zero,add_zero] at m
    rcases (abs_eq zero_le_one).mp m with v|v <;> simp [v,a,a',b,b']
  have cont : Continuous F := Continuous.if_le (by fun_prop) (by fun_prop)
    (by fun_prop) continuous_const both
  have neg {t : PL.Rim} (m : t.val.2 ≤ 0) : F t = f t.val.1 := by simp [F,m]
  have pos {t : PL.Rim} (m : 0 ≤ t.val.2) : F t = g t.val.1 := by
    unfold F
    split
    next v => exact both t (le_antisymm v m)
    · rfl
  have cross {t v : PL.Rim} (e : t.val.2 ≤ 0) (u : 0 ≤ v.val.2) (eq : F t = F v) : t = v := by
    rw [neg e,pos u] at eq
    have m := point t
    have n := point v
    have et := t.property
    have ev := v.property
    rw [abs_of_nonpos e] at et
    rw [abs_of_nonneg u] at ev
    rcases j _ ⟨_,m,rfl⟩ ⟨_,n,eq.symm⟩ with z|z
    · have l := i m (show (-1:ℝ) ∈ Icc (-1) 1 by norm_num) (z.trans a.symm)
      have r := i' n (show (-1:ℝ) ∈ Icc (-1) 1 by norm_num) (eq.symm.trans (z.trans a'.symm))
      rw [l,abs_neg,abs_one] at et
      rw [r,abs_neg,abs_one] at ev
      exact Subtype.ext (Prod.ext (l.trans r.symm) (by linarith))
    · have l := i m (show (1:ℝ) ∈ Icc (-1) 1 by norm_num) (z.trans b.symm)
      have r := i' n (show (1:ℝ) ∈ Icc (-1) 1 by norm_num) (eq.symm.trans (z.trans b'.symm))
      rw [l,abs_one] at et
      rw [r,abs_one] at ev
      exact Subtype.ext (Prod.ext (l.trans r.symm) (by linarith))
  have inj : Function.Injective F := by
    intro t v eq
    have et := t.property
    have ev := v.property
    rcases le_total t.val.2 0 with u|u <;> rcases le_total v.val.2 0 with z|z
    · rw [neg u,neg z] at eq
      have r := i (point t) (point v) eq
      rw [r,abs_of_nonpos u] at et
      rw [abs_of_nonpos z] at ev
      exact Subtype.ext (Prod.ext r (by linarith))
    · exact cross u z eq
    · exact (cross z u eq.symm).symm
    · rw [pos u,pos z] at eq
      have r := i' (point t) (point v) eq
      rw [r,abs_of_nonneg u] at et
      rw [abs_of_nonneg z] at ev
      exact Subtype.ext (Prod.ext r (by linarith))
  have onto : Set.range F = f '' Icc (-1) 1 ∪ g '' Icc (-1) 1 := by
    ext w
    constructor
    · rintro ⟨t,rfl⟩
      rcases le_total t.val.2 0 with u|u
      · exact .inl ⟨_,point t,(neg u).symm⟩
      · exact .inr ⟨_,point t,(pos u).symm⟩
    · rintro (⟨t,m,rfl⟩|⟨t,m,rfl⟩) <;> have a := abs_le.mpr m
      · refine ⟨⟨(t,|t|-1),?_⟩,neg (by dsimp; linarith)⟩
        dsimp
        rw [abs_of_nonpos (sub_nonpos.mpr a)]
        ring
      · refine ⟨⟨(t,1-|t|),?_⟩,pos (by dsimp; linarith)⟩
        dsimp
        rw [abs_of_nonneg (sub_nonneg.mpr a)]
        ring
  rw [← onto]
  let _ : CompactSpace PL.Rim := isCompact_iff_compactSpace.mp PL.rim_compact
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofInjective F inj) (cont.subtype_mk _)⟩

end Terminal
end Joint
end
end JFlat.Disk.Unbounded.Shell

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Terminal
variable {o p₀ q₁ u₀ u₁ u₂ u₃ : Space}

def Paired (w : Web) := ∀ i ∈ edges w, (w.flatMap labels).count i = 2

theorem occ_labels {u v : Web} (m : Occurrences u v) :
    (u.flatMap labels).Perm (v.flatMap labels) := by
  induction m with
  | empty => exact .refl _
  | @next x y xs ys k _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    apply List.Perm.append _ ih
    rcases k with rfl|rfl|rfl
    · exact .refl _
    · exact List.perm_append_comm (l₁:=[y.2.1,y.2.2]) (l₂:=[y.1])
    · exact List.perm_append_comm (l₁:=[y.2.2]) (l₂:=[y.1,y.2.1])

theorem terminal_web (s : Step w z [] [z.cap]) :
    (w.flatMap labels).Perm ((corners z).flatMap labels) ∧ hub z = [] ∧
    (w.flatMap Rotation.flags).Perm ((corners z).flatMap Rotation.flags) := by
  obtain ⟨c,k,r,h,d,o,_,b⟩ := s.cut
  have j := congrArg Prod.fst b
  simp [spliceAll] at j
  obtain ⟨rfl,t⟩ := j
  rw [List.append_nil] at d
  rw [corners,h,Option.getD_some]
  exact ⟨(d.flatMap (f:=labels) (g:=labels) (fun _ _ => .refl _)).trans (occ_labels o).symm,t,
    (d.flatMap (f:=Rotation.flags) (g:=Rotation.flags)
      (fun _ _ => .refl _)).trans (Rotation.same_flags o).symm⟩

theorem terminal_count (s : Step w z [] [z.cap]) (m : Paired w) (i : ℕ) (k : i ∈ z.x) :
    z.x.count i = 2 := by
  have d := m i (s.labels.1 (List.mem_append_right _ k))
  rw [(terminal_web s).1.count_eq] at d
  have u := s.apart _ k
  obtain ⟨c,_,_,r,_⟩ := s.cut
  rw [corners,r,Option.getD_some] at d
  unfold sectors at r
  split at r <;> simp only [Option.some.injEq,reduceCtorEq] at r
  all_goals subst c
  all_goals
    simp_all [labels,List.count_cons]
    grind

end Terminal
end Joint
end
end JFlat.Disk.Unbounded.Shell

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Terminal
variable {o p₀ q₁ u₀ u₁ u₂ u₃ : Space}

theorem terminal_ports (s : Step w z [] [z.cap]) (m : Paired w) (e : z.x = [a,b]) : a = b := by
  have y := terminal_count s m a (by simp [e])
  simp [e,List.count_cons] at y
  grind

theorem terminal_four (s : Step w z [] [z.cap]) (m : Paired w)
    (e : z.x = [a,b,c₀,d]) (t : strands z = [(a,b),(c₀,d)]) :
    a ≠ b ∧ (a = c₀ ∧ b = d ∨ a = d ∧ b = c₀) := by
  have f (i : ℕ) (j : i ∈ z.x) := s.terminal i (s.labels.1 (List.mem_append_right _ j)) (s.apart _ j)
  have g := (f a (by simp [e])).trans (f c₀ (by simp [e])).symm
  have u := terminal_count s m a (by simp [e])
  have v := terminal_count s m b (by simp [e])
  have q := terminal_count s m c₀ (by simp [e])
  clear f
  simp only [t,rep,e,List.count_cons,List.count_nil,beq_iff_eq] at g u v q
  grind

theorem terminal_outside (s : Step w z [] [z.cap]) (u : Uses w R) :
    ∀ x, x ∈ showAt all (outside R z.r) ↔ ∃ i ∈ z.x, x ∈ edge R i := by
  intro x
  constructor
  · rintro k
    obtain ⟨i,mi,_,h⟩ := shown.mp k
    obtain ⟨a,b⟩ := List.mem_filter.mp mi
    have t := u _ a
    obtain ⟨c,_,_,r,_⟩ := s.cut
    have p := (terminal_web s).1
    rw [corners,r,Option.getD_some] at p
    obtain ⟨o,k,v⟩ := edge_iff.mp t
    obtain ⟨y,m,q⟩ := List.mem_flatMap.mp (p.mem_iff.mp (List.mem_flatMap.mpr ⟨_,k,v⟩))
    have d := (sector_ports r).1 (edge_iff.mpr ⟨_,m,q⟩)
    exact ⟨i.1,(List.mem_append.mp d).resolve_left (of_decide_eq_true b),edge_in a rfl h⟩
  · rintro ⟨i,m,t⟩
    rw [← untouched (s.apart i m)] at t
    exact seen_iff.mpr ⟨i,trivial,t⟩

end Terminal
end Joint
end
end JFlat.Disk.Unbounded.Shell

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Terminal
variable {o p₀ q₁ u₀ u₁ u₂ u₃ : Space}

def Loop (S : Set Space) := Nonempty (PL.Rim ≃ₜ S)

theorem four (s : Strand u₀ u₁ S) (t : Strand u₂ u₃ T) (r : Strand u₀ u₂ U)
    (v : Strand u₁ u₃ V) (a : ∀ x ∈ S, x ∈ T → False)
    (b : ∀ x ∈ S, x ∈ U → x = u₀) (c : ∀ x ∈ S, x ∈ V → x = u₁)
    (d : ∀ x ∈ T, x ∈ U → x = u₂) (e : ∀ x ∈ T, x ∈ V → x = u₃)
    (f : ∀ x ∈ U, x ∈ V → False) : Loop (S ∪ (T ∪ (U ∪ V))) := by
  rw [show S ∪ (T ∪ (U ∪ V)) = (S ∪ V) ∪ (U ∪ T) by ext; simp; tauto]
  apply (s.chain v c).circle (r.chain t (fun x h k => d x k h))
  rintro x (i|i) (k|k)
  · exact .inl (b x i k)
  · exact (a x i k).elim
  · exact (f x k i).elim
  · exact .inr (e x k i)

/-- Edge parametrizations between given vertices. The only vertices
on an edge are its endpoints. A drawing can subdivide edges freely. -/
def Embedded (w : Web) (R : Sketch) (V : Set Space) :=
  ∃ atFlag : Vertex → Space,
    ∀ u ∈ w.flatMap Rotation.flags, ∀ v ∈ w.flatMap Rotation.flags,
      v ∉ Rotation.flags u → atFlag u ≠ atFlag v ∧
      ∀ i ∈ labels u, i ∈ labels v → Strand (atFlag u) (atFlag v) (edge R i) ∧
        ∀ x ∈ edge R i, x ∈ V → x = atFlag u ∨ x = atFlag v

def Ends (V : Set Space) (R : Sketch) (i : ℕ) (x y : Space) :=
  Strand x y (edge R i) ∧ ∀ z ∈ edge R i, z ∈ V → z = x ∨ z = y

theorem Ends.swap (t : Ends V R e x y) : Ends V R e y x :=
  ⟨t.1.flip,fun _ m k => (t.2 _ m k).symm⟩

theorem Ends.contact (s : Drawing w R V) (a : Ends V R e u₀ u₁)
    (b : Ends V R f u₂ u₃) (t : e ≠ f) :
    ∀ x ∈ edge R e, x ∈ edge R f → (x = u₀ ∨ x = u₁) ∧ (x = u₂ ∨ x = u₃) := by
  intro x j k
  have m := s.simple e f t ⟨j,k⟩
  exact ⟨a.2 x j m,b.2 x k m⟩

theorem four_edges (s : Drawing w R V) (r : Ends V R e u₀ u₁) (t : Ends V R g u₂ u₃)
    (p : Ends V R a u₀ u₂) (q : Ends V R b u₁ u₃)
    (m : [e,g,a,b].Nodup) (n : [u₀,u₁,u₂,u₃].Nodup) :
    Loop (edge R e ∪ (edge R g ∪ (edge R a ∪ edge R b))) := by
  simp at m n
  have j := r.contact s t (by grind)
  have k := r.contact s p (by grind)
  have l := r.contact s q (by grind)
  have o := t.contact s p (by grind)
  have i := t.contact s q (by grind)
  have h := p.contact s q (by grind)
  apply four r.1 t.1 p.1 q.1 <;> grind

end Terminal
end Joint
end
end JFlat.Disk.Unbounded.Shell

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Terminal
variable {o p₀ q₁ u₀ u₁ u₂ u₃ : Space}

theorem corners_drawn (s : Step w z v l) (h : z.r.length ≠ 1)
    (i : Embedded w R V) :
    ∃ π : Vertex → Space, ∀ u ∈ corners z, ∀ t ∈ corners z, u ≠ t →
      π u ≠ π t ∧ ∀ e ∈ labels u, e ∈ labels t → Ends V R e (π u) (π t) := by
  obtain ⟨π,d⟩ := i
  refine ⟨π,fun u m t n r => d _ (Rotation.occurs s m) _ (Rotation.occurs s n) ?_⟩
  exact fun a => r (Rotation.distinct_vertices s h m n a)

theorem two_edges {z₀ : ℕ} (s : Step w ⟨[e,f],[a,b],z₀⟩ [] [z₀])
    (m : Paired w) (d : Drawing w R V) (i : Embedded w R V) (B : Set Space) :
    Loop (showAt all (removeRim R ⟨[e,f],[a,b],z₀⟩ B).inner) := by
  have k : a = b := terminal_ports s m rfl
  subst b
  obtain ⟨π,t⟩ := corners_drawn s (by simp) i
  have h := s.rim
  have u := s.apart
  simp at h u
  have o := t (f,a,e) (by simp [corners,sectors]) (e,a,f) (by simp [corners,sectors])
    (by simp; grind)
  have x := o.2 e (by simp [labels]) (by simp [labels])
  have y := o.2 a (by simp [labels]) (by simp [labels])
  have g : showAt all (outside R [e,f]) = edge R a := by
    ext j
    exact (terminal_outside s d.uses j).trans (by simp)
  change Loop (select all a (edge R e) ∪ showAt all (outside R [e,f]))
  rw [g,lit (by trivial : all a)]
  exact x.1.circle y.1 (fun z u v => (x.contact d y (by grind) _ u v).1)

end Terminal
end Joint
end
end JFlat.Disk.Unbounded.Shell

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Terminal
variable {o p₀ q₁ u₀ u₁ u₂ u₃ : Space}

theorem square_edges (s : Step w ⟨[e,f,g,h],[a,b,c₀,d],n⟩ [] [n])
    (m : Paired w) (dg : Drawing w R V) (i : Embedded w R V) (B : Set Space) :
    Loop (showAt all (removeRim R ⟨[e,f,g,h],[a,b,c₀,d],n⟩ B).inner) := by
  obtain ⟨q,j⟩ := terminal_four (a:=a) (b:=b) (c₀:=c₀) (d:=d) s m rfl rfl
  obtain ⟨π,t⟩ := corners_drawn s (by simp) i
  have y := s.rim
  have u := s.apart
  simp at y u
  have a01 := t (h,a,e) (by simp [corners,sectors]) (e,b,f)
    (by simp [corners,sectors]) (by simp; grind)
  have a02 := t (h,a,e) (by simp [corners,sectors]) (f,c₀,g)
    (by simp [corners,sectors]) (by simp; grind)
  have a03 := t (h,a,e) (by simp [corners,sectors]) (g,d,h)
    (by simp [corners,sectors]) (by simp; grind)
  have a12 := t (e,b,f) (by simp [corners,sectors]) (f,c₀,g)
    (by simp [corners,sectors]) (by simp; grind)
  have a13 := t (e,b,f) (by simp [corners,sectors]) (g,d,h)
    (by simp [corners,sectors]) (by simp; grind)
  have a23 := t (f,c₀,g) (by simp [corners,sectors]) (g,d,h)
    (by simp [corners,sectors]) (by simp; grind)
  have outer : showAt all (outside R [e,f,g,h]) = edge R a ∪ edge R b := by
    ext v
    rw [show [e,f,g,h] = (Patch.mk [e,f,g,h] [a,b,c₀,d] n).r from rfl,terminal_outside s dg.uses]
    simp
    grind
  change Loop (select all a (edge R e) ∪ (select all c₀ (edge R g) ∪ showAt all (outside R [e,f,g,h])))
  rw [outer,lit (by trivial : all a),lit (by trivial : all c₀)]
  have o := a01.2 e (by simp [labels]) (by simp [labels])
  have p := a23.2 g (by simp [labels]) (by simp [labels])
  have nd : [e,g,a,b].Nodup := by simp; grind
  rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact four_edges dg o p (a02.2 a (by simp [labels]) (by simp [labels]))
      (a13.2 b (by simp [labels]) (by simp [labels])) nd (by simp; grind)
  · exact four_edges dg o p.swap (a03.2 a (by simp [labels]) (by simp [labels]))
      (a12.2 b (by simp [labels]) (by simp [labels])) nd (by simp; grind)

theorem polygon_loop (s : Step w z [] [z.cap]) (h : z.r.length ≠ 1) (m : Paired w)
    (d : Drawing w R V) (i : Embedded w R V) (B : Set Space) :
    Loop (showAt all (removeRim R z B).inner) := by
  have a := (terminal_web s).2.1
  obtain ⟨k,_,_,j,_⟩ := s.cut
  obtain ⟨r,x,n⟩ := z
  dsimp at h j a
  unfold sectors at j
  split at j
  · simp_all
  · rename_i h₀ h₁
    dsimp only at h₀ h₁
    subst r x
    exact two_edges s m d i B
  · rename_i h₀ h₁
    dsimp only at h₀ h₁
    subst r x
    simp [hub] at a
  · rename_i h₀ h₁
    dsimp only at h₀ h₁
    subst r x
    exact square_edges s m d i B
  · contradiction

end Terminal
end Joint
end
end JFlat.Disk.Unbounded.Shell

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Terminal
variable {o p₀ q₁ u₀ u₁ u₂ u₃ : Space}

/-- Geometry at the four ports. Each exterior strand meeting two
ports has the specified interval parametrization. The exposed ends
are the only intersections with the new strands. -/
def CutEnds (R : Sketch) (a d b c : ℕ) (X Y : Set Space) :=
  ∃ p q r t, Strand p q X ∧ Strand r t Y ∧
    (a = c → Strand p t (edge R a)) ∧ (d = b → Strand q r (edge R d)) ∧
    (∀ x ∈ X, x ∈ edge R a → x = p) ∧ (∀ x ∈ X, x ∈ edge R d → x = q) ∧
    (∀ x ∈ Y, x ∈ edge R b → x = r) ∧ (∀ x ∈ Y, x ∈ edge R c → x = t) ∧
    (∀ i ∈ R, ∀ x ∈ i.2, x ∉ V)

theorem simple_zip (s : Step w ⟨[e],[a,d,b,c₀],n⟩ [] [n]) (u : Unlooped w) : a ≠ b := by
  obtain ⟨p,m,h⟩ := List.mem_flatMap.mp (Rotation.occurs s
    (u:=(e,a,b)) (by simp [corners,sectors]))
  have k := u _ m
  simp [Rotation.flags,turn] at h
  simp [labels] at k
  grind

theorem zip_edges {A₀ G₀ : Set Space}
    (s : Step w ⟨[e],[a,d,b,c₀],n⟩ [] [n]) (m : Paired w) (u : Unlooped w)
    (j : Eye w R a d b c₀ e A₀ D B C U X Y G₀ H V)
    (dg : Drawing w (stubs R a d b c₀ e A₀ D B C U) V)
    (i : CutEnds (V:=V) R a d b c₀ X Y) :
    Loop (showAt all (wings R a b e X Y (A₀ ∪ D) (B ∪ C) G₀ H U).inner) := by
  obtain ⟨p,k⟩ := terminal_four (a:=a) (b:=d) (c₀:=b) (d:=c₀) s m rfl rfl
  obtain ⟨rfl,rfl⟩ := k.resolve_left (fun a => simple_zip s u a.1)
  obtain ⟨p₀,p₁,p₂,p₃,f,g,r,t,v,y,l,o,k⟩ := i
  have pre := old_edge A₀ D B C U a d d a e R
  have ext : showAt all R = edge R a ∪ edge R d := by
    ext x
    constructor
    · intro y
      obtain ⟨z,b,_,h⟩ := shown.mp y
      have q := dg.uses z (by simp [stubs,b])
      obtain ⟨w,i,j₀⟩ := edge_iff.mp q
      have c := (terminal_web s).1.mem_iff.mp (List.mem_flatMap.mpr ⟨_,i,j₀⟩)
      simp [corners,sectors,labels] at c
      have n := j.clear z b
      have h' : x ∈ edge R z.1 := edge_in b rfl h
      exact (show z.1 = a ∨ z.1 = d by grind).elim
        (fun eq => .inl (eq ▸ h')) (fun eq => .inr (eq ▸ h'))
    · rintro (h|h)
      · exact seen_iff.mpr ⟨a,trivial,h⟩
      · exact seen_iff.mpr ⟨d,trivial,h⟩
  change Loop (select all a X ∪ (select all d Y ∪ showAt all R))
  rw [ext,lit (by trivial : all a),lit (by trivial : all d)]
  refine four f g.flip (r rfl) (t rfl) (fun x h b => Set.disjoint_left.mp j.apart h (j.right_arc b))
    v y o l ?_
  intro x b h
  obtain ⟨g,f,_,o⟩ := shown.mp b
  exact k _ f x o (dg.simple a d p ⟨pre _ b,pre _ h⟩)

end Terminal
end Joint
end
end JFlat.Disk.Unbounded.Shell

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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Terminal
variable {o p₀ q₁ u₀ u₁ u₂ u₃ : Space}

/-- For an initial smoothing use the two incident sectors of the
given edge. When there is no subsequent web the two residual arcs
are entirely outside the original vertices. -/
inductive Smoothing : Web → Sketch → Set Space → Patch → Board → Prop
  | make {w : Web} {R : Sketch} {a d b c e n : ℕ} {A D B C U X Y G H V : Set Space}
      (eye : Eye w R a d b c e A D B C U X Y G H V)
      (ends : n ≠ 0 → CutEnds (V:=V) R a d b c X Y) :
      Smoothing w (stubs R a d b c e A D B C U) V ⟨[e],[a,d,b,c],n⟩
        (wings R a b e X Y (A ∪ D) (B ∪ C) G H U)

theorem Smoothing.window (j : Smoothing w R V z Q) : Window w R V z Q := by
  cases j with
  | make f _ => exact .smooth f

theorem Smoothing.loop (j : Smoothing w R V z Q) (s : Step w z [] [z.cap])
    (nz : z.cap ≠ 0) (m : Paired w) (u : Unlooped w) (d : Drawing w R V) :
    Loop (showAt all Q.inner) := by
  cases j with
  | make f k => exact zip_edges s m u f d (k nz)

end Terminal
end Joint
end
end JFlat.Disk.Unbounded.Shell
