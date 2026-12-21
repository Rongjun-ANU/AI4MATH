/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedSphere
import JFlat.GeometricGram

/-! The executable splice keeps the least old edge number. The
unbounded construction keeps the representative of the first strand.
Track their correspondence through the whole path before comparing
the original coloring records, including the terminal disk. -/
namespace JFlat.Disk.Unbounded.Shell.Joint.Tables
variable {w v : Web} {b : Bool} {p : Path} {z : Patch} {l : List ℕ}

def relabel (f : ℕ → ℕ) (z : Patch) : Patch :=
  let y := Patch.mk (z.r.map f) (z.x.map f) 0
  { y with cap := if z.cap == 0 then 0 else rep (strands y) (f z.cap) }

def renamed : (ℕ → ℕ) → Path → Path
  | _, [] => []
  | f, z::p =>
    let y := relabel f z
    y :: renamed (rep (strands y) ∘ f) p

theorem lengths (f : ℕ → ℕ) (p : Path) :
    ((renamed f p).map fun z => z.r.length) = p.map fun z => z.r.length := by
  induction p generalizing f with
  | nil => rfl
  | cons z p ih => simp only [renamed,List.map_cons,ih,relabel,List.length_map]

theorem counts (f : ℕ → ℕ) (p : Path) (n : ℕ) :
    (renamed f p).countP (fun z => z.r.length == n) = p.countP (fun z => z.r.length == n) := by
  induction p generalizing f with
  | nil => rfl
  | cons z p ih => simp only [renamed,List.countP_cons,ih,relabel,List.length_map]

theorem degree (p : Path) (ds : List ℕ) :
    (Word.mk (renamed id p) ds).deg = (Word.mk p ds).deg := by
  simp only [Word.deg,counts]

def descendAt (w : Web) (z : Patch) : Option (Web × List ℕ) := do
  let vs ← sectors z
  let rest ← remove vs w
  guard (z.r.Nodup && z.x.all (fun e => !z.r.contains e) &&
    rest.all (fun a => (labels a).all fun e => !z.r.contains e))
  return spliceAll z rest

theorem descend_spec (d : descendAt w z = some (v,l)) : Step w z v l := by
  cases s : sectors z with
  | none => simp [descendAt,s] at d
  | some vs =>
    cases k : remove vs w with
    | none => simp [descendAt,s,k] at d
    | some r =>
      obtain ⟨u,a,t⟩ := consume k
      simp only [descendAt,s,k,guard,bind,Option.bind,pure,failure] at d
      by_cases h : (decide z.r.Nodup && z.x.all (fun e => !z.r.contains e) &&
          r.all (fun a => (labels a).all fun e => !z.r.contains e)) = true
      · rw [ite_eq_left h] at d
        simp at h
        exact ⟨h.1.1,h.1.2,vs,u,r,s,a,t,fun x => h.2 x.1 x.2.1 x.2.2,Option.some.inj d⟩
      · rw [ite_eq_right h] at d
        contradiction

def walk : Web → Bool → Path → Bool
  | _, _, [] => false
  | w, b, z::p =>
    sphere w && ((z.r.length == 1) == b) &&
    (match descendAt w z with
    | none => false
    | some (v,l) =>
      if z.cap == 0 then l.isEmpty && walk v false p
      else v.isEmpty && l == [z.cap] && p.isEmpty)

theorem walk_sound (h : walk w b p = true) : History w b p := by
  induction p generalizing w b with
  | nil => contradiction
  | cons z p ih =>
    rw [walk] at h
    obtain ⟨a,t⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u,g⟩ := Bool.and_eq_true_iff.mp a
    cases d : descendAt w z with
    | none => simp [d] at t
    | some vl =>
      obtain ⟨v,l⟩ := vl
      simp only [d,beq_iff_eq] at t
      split at t
      next nc =>
        obtain ⟨e,q⟩ := Bool.and_eq_true_iff.mp t
        cases List.isEmpty_iff.mp e
        exact .add (planar u) (eq_of_beq g) nc (descend_spec d) (ih q)
      next nz =>
        simp only [Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at t
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := t
        exact .fill (planar u) (eq_of_beq g) nz (descend_spec d)

def compare (w : Web) (b : Bool) (cs : List Paint) (p : Path) :=
  let q := renamed id p
  walk w b q && cs.all (fun c => sewn q c == sewn p c)

def checkCorner (w : Web) (b : Bool) :=
  let cs := (enumerate w).toList
  (paths w b).all (compare w b cs)

def checkMarked := Disk.marked.all fun x => checkCorner x.1 x.2

structure Matched (w : Web) (b : Bool) (p : Path) : Prop where
  history : History w b (renamed id p)
  read : ∀ c ∈ (enumerate w).toList, sewn (renamed id p) c = sewn p c

theorem of_check (ok : checkMarked = true) (m : (w,b) ∈ Disk.marked) (hp : p ∈ paths w b) :
    Matched w b p := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok _ m) _ hp
  simp only [compare,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  exact ⟨walk_sound h.1,h.2⟩

end JFlat.Disk.Unbounded.Shell.Joint.Tables
