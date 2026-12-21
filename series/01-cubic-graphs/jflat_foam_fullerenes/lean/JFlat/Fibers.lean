/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Parity
import JFlat.Push

namespace JFlat.Disk.Roots
noncomputable section
open Parity

def Term.tag (v : Term) : Tag := (v.c0,v.c1,v.c2)

def fits (a : Input) (j : ℕ) (x : Fibers) : Prop :=
  ∀ i < a.colors[j]!.size, ∀ z ∈ x i, aligns z.tag (table a j)[i]! = true

def pagesOf (e : Expression) (c : Paint) : List Term :=
  e.terms.flatMap fun u => record u.dots (Cells.readCells u.path c)

def book (a : Input) (j : ℕ) (e : Expression) : Fibers :=
  fun i => pagesOf e (a.colors[j]!)[i]!

def selected (a : Input) (j : ℕ) (e : Expression) :=
  tested a j (table a j) e = true

theorem accepted {a : Input} {j : ℕ} {e : Expression} (he : selected a j e)
    (u : Word) (hu : u ∈ e.terms) (i : ℕ) (hi : i < a.colors[j]!.size) :
    pathAt u.path (a.colors[j]!)[i]! (table a j)[i]! = true := by
  have g := List.all_eq_true.mp he u hu
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp g).2 ⟨i,hi⟩ (List.mem_finRange _)

theorem aligns_even {x y : Term} {v : Tag} (hx : aligns x.tag v = true)
    (hy : aligns y.tag v = true) : (x.attach y).even := by
  simp only [aligns,Term.tag,Term.even,Term.attach,Bool.and_eq_true,beq_iff_eq] at *
  omega

theorem aligns_change {x : Term} {u v : Tag} {e : Interface.Link}
    (hx : aligns x.tag u = true) (hy : aligns (delta e u) v = true) :
    aligns ((elbow e).attach x).tag v = true := by
  simp only [aligns,delta,Term.tag,Term.attach,elbow,Bool.and_eq_true,beq_iff_eq] at *
  omega

theorem disk_parity {a : Input} {j : ℕ} {e : Expression} (he : selected a j e) :
    fits a j (book a j e) := by
  intro i hi z hz
  obtain ⟨u,hu,g⟩ := List.mem_flatMap.mp hz
  have t := (Bool.and_eq_true_iff.mp (accepted he u hu i hi)).2
  cases h : Cells.readCells u.path (a.colors[j]!)[i]! with
  | none => simp [h,record] at g
  | some q =>
    obtain ⟨cs,co⟩ := q
    simp only [h,record,List.mem_singleton] at g
    rw [g]
    rw [h] at t
    exact (Bool.and_eq_true_iff.mp t).2

theorem saddle_parity {a : Input} {j : ℕ} {x : Fibers}
    (ok : edge a j (table a j) (table a ((j+1)%4)) = true)
    (hx : fits a j x) : fits a ((j+1)%4) (across a j x) := by
  intro i _ z hz
  obtain ⟨e,he,g⟩ := List.mem_flatMap.mp hz
  have q := List.all_eq_true.mp ok _ he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at q
  by_cases p : e.dst = i
  · rw [ite_eq_left p] at g
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp g
    subst i
    exact aligns_change (hx _ q.1.1 _ hw) q.2
  · rw [ite_eq_right p] at g
    contradiction

theorem seam_even {a : Input} {j : ℕ} {x y : Fibers} (hx : fits a j x) (hy : fits a j y) :
    ∀ v ∈ cut a.colors[j]!.size x y, v.even := by
  intro v hv
  obtain ⟨i,hi,u⟩ := List.mem_flatMap.mp hv
  obtain ⟨p,hp,b⟩ := List.mem_flatMap.mp u
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp b
  exact aligns_even (hx i (List.mem_range.mp hi) _ hp) (hy i (List.mem_range.mp hi) _ hq)

variable {K : Type} [Field K] (r : Roots K)

theorem disk_entries {a : Input} {j : ℕ} {e : Expression} (he : selected a j e)
    (i : ℕ) (hi : i < a.colors[j]!.size) :
    r.entriesOf (book a j e) i = r.valueSum e (a.colors[j]!)[i]! := by
  let c := (a.colors[j]!)[i]!
  have aux (l : List Word) (hl : ∀ u ∈ l, u ∈ e.terms) :
      r.total (l.flatMap fun u => record u.dots (Cells.readCells u.path c)) =
      (l.map fun u => r.fieldValue u.dots (sewn u.path c)).sum := by
    induction l with
    | nil => simp [total]
    | cons u l ih =>
      have good : Cells.readCells u.path c = sewn u.path c :=
        eq_of_beq (Bool.and_eq_true_iff.mp
          (accepted he u (hl _ (List.mem_cons_self ..)) i hi)).1
      rw [List.flatMap_cons,r.total_append,r.disk_sum,good,ih (fun w hw =>
        hl _ (List.mem_cons_of_mem _ hw)),List.map_cons,List.sum_cons]
  exact aux e.terms fun _ h => h

end
end JFlat.Disk.Roots
