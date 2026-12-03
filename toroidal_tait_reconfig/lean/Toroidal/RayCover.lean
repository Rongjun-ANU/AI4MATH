import Toroidal.RayMatching

namespace Toroidal.Rays
open Dir
variable {a b : ℤ} [Finite (TorusCell a b)]

/-- The edge of each difference color is the actual directed path to the other side. -/
noncomputable def opposite (c : Labels a b) (hc : Proper c) (k : Dir) :
    BranchOn c false ≃ BranchOn c true := (ray_matching c hc k).choose

theorem opposite_iff (c : Labels a b) (hc : Proper c) (k : Dir) (u v) :
    opposite c hc k u = v ↔ Relation.ReflTransGen (RayStep c false k) u.1 v.1 :=
  (ray_matching c hc k).choose_spec u v

abbrev End (c : Labels a b) := BranchOn c false ⊕ BranchOn c true

def rotate : Dir → Dir | flat => left | left => up | up => flat

theorem rotation_at_branch : ∀ f : Dir → Dir, Function.Bijective f → (∀ d, f d≠d) →
    ∀ d, other (rotate d) (f (rotate d)) = rotate (other d (f d)) := by decide

noncomputable def cross (c : Labels a b) (hc : Proper c) (d : Dir) : End c → End c
  | .inl u => .inr (opposite c hc d u)
  | .inr v => .inl ((opposite c hc d).symm v)

theorem cross_twice (c : Labels a b) (hc : Proper c) (d : Dir) (x : End c) :
    cross c hc d (cross c hc d x)=x := by cases x <;> simp [cross]

/-- The theta graph has two vertices and the same three ports at each. -/
def side {c : Labels a b} : End c → Bool | .inl _ => false | .inr _ => true
def projectDart {c : Labels a b} (h : End c × Dir) : Bool × Dir := (side h.1,h.2)
def baseFace (h : Bool × Dir) : Bool × Dir := (!h.1, rotate h.2)
noncomputable def face (c : Labels a b) (hc : Proper c) (h : End c × Dir) : End c × Dir :=
  (cross c hc h.2 h.1,rotate h.2)

theorem cover_dart (c : Labels a b) (hc : Proper c) :
    Function.Semiconj projectDart (face c hc) baseFace := by
  rintro ⟨x,d⟩; cases x <;> rfl

private theorem theta_six : ∀ x y : Bool × Dir, ∃! i : Fin 6, (baseFace^[i.val]) x=y := by
  unfold ExistsUnique
  decide

/-- The six successive darts of each boundary walk project bijectively
to the six darts on the boundary of the theta graph's unique face. -/
theorem six_darts (c : Labels a b) (hc : Proper c) (h : End c × Dir) (y : Bool × Dir) :
    ∃! i : Fin 6, projectDart ((face c hc)^[i.val] h)=y := by
  have sim (i : Fin 6) := (cover_dart c hc).iterate_right i.val h
  simp_rw [sim]
  exact theta_six _ _

private def sideIndex (s : Bool) : ZMod 2 := if s then 1 else 0
private def colorIndex : Dir → ZMod 3 | flat => 0 | left => 1 | up => 2

/-- Divisibility applies to the actual face permutation of the suppressed support. -/
theorem closed_face_length (c : Labels a b) (hc : Proper c) (h : End c × Dir) (n : ℕ)
    (hn : 0<n) (cl : (face c hc)^[n] h=h) : 6∣n ∧ 6≤n := by
  let atStep := fun i => projectDart ((face c hc)^[i] h)
  have step (i) : atStep (i+1) = baseFace (atStep i) := by
    change projectDart ((face c hc)^[i+1] h) = baseFace (projectDart ((face c hc)^[i] h))
    rw [Function.iterate_succ_apply']
    exact cover_dart c hc _
  have s : ∀ p : Bool × Dir, sideIndex (baseFace p).1=sideIndex p.1+1 := by decide
  have d : ∀ p : Bool × Dir, colorIndex (baseFace p).2=colorIndex p.2+1 := by decide
  have ret : atStep n=atStep 0 := by simp [atStep,cl]
  exact face_length n hn (fun i => sideIndex (atStep i).1) (fun i => colorIndex (atStep i).2)
    (fun i _ => by rw [step,s]) (fun i _ => by rw [step,d])
    (congrArg (fun p => sideIndex p.1) ret) (congrArg (fun p => colorIndex p.2) ret)

/-- Orbits of the boundary traversal in the oriented suppressed graph. -/
abbrev Boundary (c : Labels a b) (hc : Proper c) :=
  Quot (fun h j : End c × Dir => face c hc h=j)

def record (c : Labels a b) (hc : Proper c) (h : End c × Dir) :
    Boundary c hc × (Bool × Dir) := (Quot.mk _ h,projectDart h)

theorem boundary_surjective (c : Labels a b) (hc : Proper c) : Function.Surjective (record c hc) := by
  rintro ⟨f,y⟩
  induction f using Quot.inductionOn with
  | _ h =>
    have same (n : ℕ) : (Quot.mk _ ((face c hc)^[n] h) : Boundary c hc)=Quot.mk _ h := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have glued : Quot.mk (fun x y : End c × Dir => face c hc x=y) ((face c hc)^[n] h) =
            Quot.mk _ (face c hc ((face c hc)^[n] h)) :=
          Quot.sound (show face c hc ((face c hc)^[n] h) = face c hc ((face c hc)^[n] h) from rfl)
        exact glued.symm.trans ih
    obtain ⟨i,hi,_⟩ := six_darts c hc h y
    exact ⟨(face c hc)^[i.val] h,Prod.ext (same _) hi⟩

/-- Each boundary component contains all six base darts. The number of
boundary components is therefore at most half the number of branches. -/
theorem boundary_count (c : Labels a b) (hc : Proper c) :
    Nat.card (Boundary c hc) ≤ Nat.card (BranchOn c false) := by
  have : Finite (End c × Dir) := by unfold End; infer_instance
  have bound := Nat.card_le_card_of_surjective _ (boundary_surjective c hc)
  have sides := Nat.card_congr (opposite c hc flat)
  have dir : Nat.card Dir=3 := by rw [Nat.card_eq_fintype_card]; decide
  have bool : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  simp only [End,Nat.card_prod,Nat.card_sum,bool,dir,← sides] at bound
  omega

end Toroidal.Rays
