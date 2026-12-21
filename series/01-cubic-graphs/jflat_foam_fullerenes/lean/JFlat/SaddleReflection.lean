/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.TileTransfer

/-! Sliding the four seams across a closed pairing, before evaluation.
All multiplicities of colors on both sides and in the middle are kept.
The input lists on the two outside pieces can come from any testers. -/
namespace JFlat.Disk.Spherical.Fixed.Slide
open Interface Roots

variable {t : Frame} {j n : Nat} {x y : Fibers}

theorem empty {α : Type} {i : Nat} (l : List Nat) (f : Nat → List α)
    (h : i ∉ l) :
    (l.flatMap fun k => if i = k then f k else []) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro k hk
  rw [ite_eq_right (show i ≠ k from fun e => h (e.symm ▸ hk))]

theorem single {α : Type} {i : Nat} (l : List Nat) (f : Nat → List α)
    (u : l.Nodup) (h : i ∈ l) :
    (l.flatMap fun k => if i = k then f k else []) = f i := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨v,w⟩ := List.nodup_cons.mp u
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with e|e
    · subst i
      rw [ite_eq_left rfl,empty l f v,List.append_nil]
    · rw [ite_eq_right (show i ≠ a from fun q => v (q ▸ e)),List.nil_append,ih w e]

def sandwich (es : List Interface.Link) (x y : Fibers) : List Term :=
  es.flatMap fun e => (x e.src).flatMap fun a => (y e.dst).map ((elbow e).attach a).attach

def forward (es : List Interface.Link) (x : Fibers) : Fibers :=
  fun i => es.flatMap fun e => if e.dst = i then (x e.src).map (elbow e).attach else []

def backward (es : List Interface.Link) (y : Fibers) : Fibers :=
  fun i => es.flatMap fun e => if e.src = i then (y e.dst).map (elbow e).attach else []

theorem from_source {es : List Interface.Link} (h : ∀ e ∈ es, e.dst < n) :
    (Roots.cut n (forward es x) y).Perm (sandwich es x y) := by
  let f := fun (i : Nat) (e : Interface.Link) => if e.dst = i then
    (x e.src).flatMap (fun a => (y i).map ((elbow e).attach a).attach) else []
  have r := swap_lists (List.range n) es f
  refine (List.Perm.of_eq ?_).trans (r.trans (List.Perm.of_eq ?_))
  · apply List.flatMap_congr
    intro i _
    simp only [forward,List.flatMap_assoc]
    apply List.flatMap_congr
    intro e _
    dsimp only [f]
    split
    · rw [List.flatMap_map]
    · rfl
  · apply List.flatMap_congr
    intro e he
    exact single (List.range n) (fun i => (x e.src).flatMap
      (fun a => (y i).map ((elbow e).attach a).attach)) List.nodup_range
      (List.mem_range.mpr (h e he))

theorem turn (e : Interface.Link) (a b : Term) :
    a.attach ((elbow e).attach b) = ((elbow e).attach a).attach b := by
  simp [Term.attach,elbow,add_assoc,add_left_comm]

theorem from_target {es : List Interface.Link} (h : ∀ e ∈ es, e.src < n) :
    (Roots.cut n x (backward es y)).Perm (sandwich es x y) := by
  let f := fun (i : Nat) (e : Interface.Link) => if e.src = i then
    (x i).flatMap (fun a => (y e.dst).map ((elbow e).attach a).attach) else []
  have r := swap_lists (List.range n) es f
  refine List.Perm.trans ?_ (r.trans (List.Perm.of_eq ?_))
  · apply List.Perm.flatMap_left
    intro i _
    let inner := fun (a : Term) (e : Interface.Link) =>
      if e.src = i then (y e.dst).map ((elbow e).attach a).attach else []
    refine (List.Perm.of_eq ?_).trans ((swap_lists (x i) es inner).trans (List.Perm.of_eq ?_))
    · apply List.flatMap_congr
      intro a _
      simp only [backward,List.map_flatMap]
      apply List.flatMap_congr
      intro e _
      dsimp only [inner]
      split <;> simp [Function.comp_def,turn]
    · apply List.flatMap_congr
      intro e _
      by_cases v : e.src = i <;> simp [f,inner,v]
  · apply List.flatMap_congr
    intro e he
    exact single (List.range n) (fun i => (x i).flatMap
      (fun a => (y e.dst).map ((elbow e).attach a).attach)) List.nodup_range
      (List.mem_range.mpr (h e he))

theorem reflection (hj : j < 4) (ok : check t j = true) (x y : Fibers) :
    (Roots.cut t.input.colors[(j+1)%4]!.size (Middle.advance t.input j x) y).Perm
      (Roots.cut t.input.colors[j]!.size x (backward (interfaces t.input j) y)) := by
  have bounds (e : Interface.Link) (h : e ∈ interfaces t.input j) :
      e.src < t.input.colors[j]!.size ∧ e.dst < t.input.colors[(j+1)%4]!.size := by
    have k := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 e h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at k
    exact k.1.1
  rw [Middle.advance_eq (Y:=x) hj ok (fun _ _ => rfl)]
  exact (from_source (es:=interfaces t.input j) (x:=x) (y:=y) (n:=t.input.colors[(j+1)%4]!.size)
    (fun e he => (bounds e he).2)).trans
    (from_target (fun e he => (bounds e he).1)).symm

end JFlat.Disk.Spherical.Fixed.Slide
