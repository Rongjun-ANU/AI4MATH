/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Facets

namespace JFlat.Disk

inductive Occurrences : Web → Web → Prop
  | empty : Occurrences [] []
  | next {x y : Vertex} {xs ys : Web}
      (order : x = y ∨ x = turn y ∨ x = turn (turn y))
      (rest : Occurrences xs ys) : Occurrences (x::xs) (y::ys)

/-- The recorded list has a disjoint list of actual vertex occurrences
in the web, including the correct cyclic sector at each position. -/
theorem consume {vs w r : Web} (h : remove vs w = some r) :
    ∃ used, w.Perm (used ++ r) ∧ Occurrences vs used := by
  induction vs generalizing w with
  | nil =>
    simp [remove] at h
    exact ⟨[],by simp [h],.empty⟩
  | cons v vs ih =>
    cases e : w.find? (cyclic v) with
    | none => simp [remove,e] at h
    | some u =>
      simp only [remove,e] at h
      obtain ⟨used,perm,found⟩ := ih h
      have c := List.find?_some e
      simp only [cyclic,Bool.or_eq_true,beq_iff_eq,or_assoc] at c
      exact ⟨u::used,(List.perm_cons_erase (List.mem_of_find?_eq_some e)).trans
        (perm.cons u),.next c found⟩

/-- A completely explicit local replacement and its surviving exterior.
For the square and the zip, the pairs of the recorded port order are
adjacent. For the triangle the patch shrinks to one oriented vertex. -/
def Surgery (r : Web) (z : Patch) (result : Web × List Nat) : Prop :=
  match z.r, z.x with
  | [_], [a,d,b,c] => z.x.Nodup ∧ splice r [(a,d),(b,c)] = result
  | [_,_], [a,b] => splice r [(a,b)] = result
  | [_,_,_], [a,b,c] => z.x.Nodup ∧ (r ++ [(a,b,c)], ([] : List Nat)) = result
  | [_,_,_,_], [a,b,c,d] => splice r [(a,b),(c,d)] = result
  | _,_ => False

structure Support (w : Web) (z : Patch) (result : Web × List Nat) : Prop where
  sphereCheck : (smallFace w).isSome = true
  rim : z.r.Nodup
  ports : ∀ x ∈ z.x, x ∉ z.r
  decomposition : ∃ vs used rest, sectors z = some vs ∧
    w.Perm (used ++ rest) ∧ Occurrences vs used ∧
    (∀ v ∈ rest, ∀ e ∈ labels v, e ∉ z.r) ∧ Surgery rest z result

theorem support_of_descend {w : Web} {z : Patch} {result : Web × List Nat}
    (h : descend w z = some result) : Support w z result := by
  unfold descend at h
  simp only [guard, bind, Option.bind, pure, failure] at h
  by_cases good : ((smallFace w).isSome && decide z.r.Nodup &&
      z.x.all (fun x => !z.r.contains x)) = true
  · simp only [good,ite_true] at h
    cases e : sectors z with
    | none => simp [e] at h
    | some vs =>
      cases u : remove vs w with
      | none => simp [e,u] at h
      | some r =>
        obtain ⟨used,perm,occ⟩ := consume u
        by_cases outside : (r.all fun v => (labels v).all fun x => !z.r.contains x) = true
        · simp only [e,u,outside,ite_true] at h
          simp at good outside
          refine ⟨?_,good.1.2,good.2,vs,used,r,e,perm,occ,(fun v => outside v.1 v.2.1 v.2.2),?_⟩
          · simpa using good.1.1
          · unfold Surgery
            split <;> simp_all <;> split at h <;> simp_all
        · simp only [e,u] at h
          rw [ite_eq_right outside] at h
          contradiction
  · rw [ite_eq_right good] at h
    contradiction


/-- A recursive presentation by the actual oriented local sectors.
The terminal constructor fills precisely one circle. The second
constructor allows only boundary-preserving steps without loose circles. -/
inductive Assembly : Web → Path → Prop
  | terminal {w : Web} {z : Patch} (bigon : z.r.length = 2) (endLabel : z.cap ≠ 0)
      (face : Support w z ([],[z.cap])) : Assembly w [z]
  | surround {w v : Web} {z : Patch} {p : Path} (noCap : z.cap = 0)
      (face : Support w z (v,[])) (inner : Assembly v p) : Assembly w (z::p)

theorem assembly_collars : Collars Assembly where
  fill _ _ l c d := .terminal l c (support_of_descend d)
  extend _ _ _ _ c d _ ih := .surround c (support_of_descend d) ih

theorem marked_assembly {w : Web} {b : Bool} (hw : (w,b) ∈ marked)
    {p : Path} (hp : p ∈ paths w b) : Assembly w p :=
  (marked_realization assembly_collars hw hp).1

/-- This is the interface to the local PL constructions. No input
mentions the reduction checker, path selection, or marked examples. -/
structure Templates (R : Web → Path → Prop) : Prop where
  finalDisk : ∀ w z, z.r.length = 2 → z.cap ≠ 0 → Support w z ([],[z.cap]) → R w [z]
  addCollar : ∀ w v z p, z.cap = 0 → Support w z (v,[]) → R v p → R w (z::p)

theorem Templates.collars {R : Web → Path → Prop} (h : Templates R) : Collars R where
  fill w z l c d := h.finalDisk w z l c (support_of_descend d)
  extend w v z p c d _ ih := h.addCollar w v z p c (support_of_descend d) ih

end JFlat.Disk
