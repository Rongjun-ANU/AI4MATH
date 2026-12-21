/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Field

namespace JFlat.Disk

/-- Ordered incident sectors of the support. With outgoing rim edge r,
the cyclic order must be (previous, exterior, r). A zip has a tree
neighborhood, and hence two sectors instead of a circular rim. -/
def sectors (z : Patch) : Option Web :=
  match z.r, z.x with
  | [e], [a,d,b,c] => some [(e,a,b),(e,c,d)]
  | [e,f], [a,b] => some [(f,a,e),(e,b,f)]
  | [e,f,g], [a,b,c] => some [(g,a,e),(e,b,f),(f,c,g)]
  | [e,f,g,h], [a,b,c,d] => some [(h,a,e),(e,b,f),(f,c,g),(g,d,h)]
  | _,_ => none

def cyclic (a b : Vertex) : Bool := a == b || a == turn b || a == turn (turn b)

/-- Consume separate occurrences. A repeated sector cannot use one vertex
twice. Identifications among exterior stubs are left intact. -/
def remove : Web → Web → Option Web
  | [], w => some w
  | v::vs, w => do
    let u ← w.find? (cyclic v)
    remove vs (w.erase u)

theorem remove_length {vs w r : Web} (h : remove vs w = some r) :
    w.length = vs.length + r.length := by
  induction vs generalizing w with
  | nil =>
    simp [remove] at h
    simp [h]
  | cons v vs ih =>
    cases e : w.find? (cyclic v) with
    | none => simp [remove,e] at h
    | some u =>
      simp only [remove, e] at h
      have k := ih h
      have hu := List.mem_of_find?_eq_some e
      have l := List.length_erase_of_mem hu
      have pos := List.length_pos_of_mem hu
      rw [List.length_cons]
      omega

/-- Replay the specified support independently of the face selected by
the path generator. The rotation must be spherical at every level.
A square may use either cyclic starting point, so only the recorded
adjacent pairs are spliced. -/
def descend (w : Web) (z : Patch) : Option (Web × List Nat) := do
  guard ((smallFace w).isSome && z.r.Nodup && z.x.all fun x => !z.r.contains x)
  let vs ← sectors z
  let r ← remove vs w
  guard (r.all fun v => (labels v).all fun e => !z.r.contains e)
  match z.r, z.x with
  | [_], [a,d,b,c] =>
    guard (z.x.Nodup)
    return splice r [(a,d),(b,c)]
  | [_,_], [a,b] => return splice r [(a,b)]
  | [_,_,_], [a,b,c] =>
    guard (z.x.Nodup)
    return (r ++ [(a,b,c)], [])
  | [_,_,_,_], [a,b,c,d] => return splice r [(a,b),(c,d)]
  | _,_ => none

/-- Only the first step of an L0 path is a zip. The last bigon must
leave exactly one recorded terminal circle. -/
inductive Movie : Web → Bool → Path → Prop
  | cap {w : Web} {z : Patch} (bigon : z.r.length = 2) (nonzero : z.cap ≠ 0)
      (disk : descend w z = some ([],[z.cap])) : Movie w false [z]
  | layer {w v : Web} {b : Bool} {z : Patch} {p : Path}
      (zip : (z.r.length == 1) = b) (noCap : z.cap = 0)
      (supported : descend w z = some (v,[])) (inner : Movie v false p) :
      Movie w b (z::p)

def checked (w : Web) (first : Bool) : Path → Bool
  | [] => false
  | z::p =>
    if z.cap == 0 then
      (z.r.length == 1) == first &&
      match descend w z with
      | some (v,[]) => checked v false p
      | _ => false
    else !first && p.isEmpty && z.r.length == 2 && descend w z == some ([],[z.cap])

theorem sound {w : Web} {b : Bool} {p : Path} (h : checked w b p = true) :
    Movie w b p := by
  induction p generalizing w b with
  | nil => contradiction
  | cons z p ih =>
    rw [checked] at h
    split at h
    next c =>
      obtain ⟨zip,h⟩ := Bool.and_eq_true_iff.mp h
      split at h
      next v hv => exact .layer (eq_of_beq zip) (eq_of_beq c) hv (ih h)
      next => contradiction
    next c =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff,
        beq_iff_eq] at h
      obtain ⟨⟨⟨rfl,rfl⟩,len⟩,e⟩ := h
      exact .cap len (by simpa using c) e

theorem one_circle {w : Web} {b : Bool} {p : Path} (h : Movie w b p) :
    p.countP (fun z => z.cap != 0) = 1 := by
  induction h with
  | cap _ nz _ => simp [nz]
  | layer _ z _ _ ih => simp [z,ih]

/-- To realize a whole movie it suffices to supply a terminal filling
and the local extension in one fresh collar, uniformly in the inner foam. -/
structure Collars (R : Web → Path → Prop) : Prop where
  fill : ∀ w z, z.r.length = 2 → z.cap ≠ 0 →
    descend w z = some ([],[z.cap]) → R w [z]
  extend : ∀ w v z p, z.cap = 0 → descend w z = some (v,[]) →
    Movie v false p → R v p → R w (z::p)

theorem realize {w : Web} {b : Bool} {p : Path} (m : Movie w b p)
    {R : Web → Path → Prop} (localRules : Collars R) : R w p := by
  induction m with
  | cap l c d => exact localRules.fill _ _ l c d
  | layer _ c s i ih => exact localRules.extend _ _ _ _ c s i ih

end JFlat.Disk
