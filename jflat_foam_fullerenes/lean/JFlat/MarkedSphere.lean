/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellConstruction

/-! A face table is checked independently of the choice of the shortest
face in the enumeration. Each oriented flag occurs once. Every new face
in the traversal touches a previous face at a turn. -/
namespace JFlat.Disk.Unbounded.Shell.Joint.Tables
open Rotation
variable {w q r : Web} {u v a : Vertex} {fs : List Web}

def cycle (w : Web) (a : Vertex) : Vertex → Web → Bool
  | u, [] => next w u == some a
  | u, v::q => next w u == some v && cycle w a v q

theorem cycle_spec (h : cycle w a u q = true) :
    ∀ v ∈ u::q, Travels w u v ∧ Travels w v a ∧ ∃ z ∈ a::u::q, next w v = some z := by
  induction q generalizing u with
  | nil =>
    simp only [cycle,beq_iff_eq] at h
    intro v hv
    cases List.mem_singleton.mp hv
    exact ⟨.refl,.single h,a,by simp,h⟩
  | cons t q ih =>
    simp only [cycle,Bool.and_eq_true,beq_iff_eq] at h
    have l := ih h.2
    intro v hv
    rcases List.mem_cons.mp hv with rfl|m
    · exact ⟨.refl,.head h.1 (l t (by simp)).2.1,t,by simp,h.1⟩
    obtain ⟨b,c,z,d,f⟩ := l v m
    exact ⟨.head h.1 b,c,z,by simp at d ⊢; tauto,f⟩

def orbit (w : Web) : Web → Bool
  | [] => false
  | u::q => decide (u::q).Nodup && cycle w u u q

def Face (w q : Web) := q ≠ [] ∧ q.Nodup ∧ ∀ u ∈ q, ∀ v, Travels w u v ↔ v ∈ q

theorem orbit_spec (h : orbit w q = true) : Face w q := by
  cases q with
  | nil => contradiction
  | cons a q =>
    simp only [orbit,Bool.and_eq_true,decide_eq_true_eq] at h
    have t := cycle_spec h.2
    refine ⟨by simp,h.1,?_⟩
    intro u m v
    constructor
    · intro b
      induction b with
      | refl => exact m
      | tail _ s ih =>
        obtain ⟨z,hz,e⟩ := (t _ ih).2.2
        cases Option.some.inj (e.symm.trans s)
        simpa using hz
    · exact fun l => (t _ m).2.1.trans (t _ l).1

def adjacent (q r : Web) := q.any fun x => r.contains (turn x) || r.contains (turn (turn x))

def joined : List Web → Bool
  | [] => true
  | q::fs => (fs.isEmpty || adjacent q fs.flatten) && joined fs

abbrev Route (w : Web) := Relation.ReflTransGen (fun x y => turn x = y ∨ next w x = some y)

theorem follow (h : Travels w u v) : Route w u v := by
  induction h with
  | refl => exact .refl
  | tail _ t ih => exact ih.tail (.inr t)

theorem turn_back (u : Vertex) : Route w (turn u) u :=
  .head (.inl rfl) (.single (.inl rfl))

theorem contact (h : adjacent q r = true) (w : Web) :
    ∃ u ∈ q, ∃ v ∈ r, Route w u v ∧ Route w v u := by
  simp only [adjacent,List.any_eq_true,Bool.or_eq_true,List.contains_iff_mem] at h
  obtain ⟨u,m,b|b⟩ := h
  · exact ⟨u,m,_,b,.single (.inl rfl),turn_back u⟩
  · exact ⟨u,m,_,b,turn_back (turn (turn u)),.single (.inl rfl)⟩

theorem joined_spec (d : ∀ q ∈ fs, Face w q) (h : joined fs = true) :
    ∀ u ∈ fs.flatten, ∀ v ∈ fs.flatten, Route w u v := by
  induction fs with
  | nil => simp
  | cons q fs ih =>
    have f := (d q (by simp)).2.2
    have c (x : Vertex) (a : x ∈ q) (y : Vertex) (b : y ∈ q) := follow ((f x a y).mpr b)
    simp only [joined,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff] at h
    have back := ih (fun p m => d p (by simp [m])) h.2
    rcases h.1 with rfl|j
    · simpa using c
    obtain ⟨x,m,y,n,l,r⟩ := contact j w
    simp only [List.flatten_cons,List.mem_append]
    rintro u (a|a) v (b|b)
    · exact c u a v b
    · exact (c u a x m).trans (l.trans (back y n v b))
    · exact (back u a y n).trans (r.trans (c x m v b))
    · exact back u a v b

def verify (w : Web) (fs : List Web) : Bool :=
  !w.isEmpty && w.all (fun v => decide (labels v).Nodup) &&
    (edges w).all (fun e => (w.flatMap labels).count e == 2) &&
    decide (fs.flatten.Perm (w.flatMap flags)) && fs.all (orbit w) && joined fs &&
    w.length + fs.length == (edges w).length + 2

theorem verify_sound (h : verify w fs = true) : SphereTable w fs := by
  simp only [verify,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := h
  have l := fun q m => orbit_spec (e q m)
  exact ⟨by intro k; simp [k] at a,b,c,fun _ u _ v =>
    joined_spec l f _ (d.mem_iff.mpr u) _ (d.mem_iff.mpr v),d,l,g⟩

/-- Proposal generation. A bad traversal, including one that runs out
of fuel, must still pass the independent check above. -/
def run (w : Web) (a : Vertex) : ℕ → Vertex → Web
  | 0, _ => []
  | n+1, u => u :: (match next w u with
    | none => []
    | some v => if v == a then [] else run w a n v)

def propose (w : Web) : List Web := Id.run do
  let mut rest := w.flatMap flags
  let mut fs := []
  let mut seen := []
  for _ in [:rest.length] do
    if rest.isEmpty then break
    let u := (rest.find? fun v => adjacent [v] seen).getD rest.head!
    let q := run w u (3*w.length) u
    fs := q::fs
    rest := rest.filter (fun v => !q.contains v)
    seen := q ++ seen
  return fs

def sphere (w : Web) := verify w (propose w)

theorem planar (h : sphere w = true) : PlanarWeb w := ⟨_,verify_sound h⟩

end JFlat.Disk.Unbounded.Shell.Joint.Tables
