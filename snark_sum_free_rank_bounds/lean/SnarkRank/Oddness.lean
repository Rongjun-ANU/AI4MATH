import SnarkRank.Blanusa
/-! Edge deletion and oddness in cubic star presentations.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Colour
open Bl
abbrev Hue := BitVec 2
/-- Colours 0,1,2. Value 3 means the edge has been deleted. -/
def OK (x y : Hue) := x = 3 ∨ x ≠ y
def proper (a b c : Hue) := OK a b ∧ OK b c ∧ OK c a
theorem perm (a b c : Hue) (h : proper a b c) :
    proper a c b ∧ proper b a c ∧ proper b c a ∧ proper c a b ∧ proper c b a := by
  unfold proper OK at *
  decide +revert

def Paints {m} (ss : List (Star m)) (f : Fin m → Hue) :=
  ∀ s ∈ ss, proper (f s.1) (f s.2.1) (f s.2.2)

def Delete {m} (ss : List (Star m)) (n : Nat) :=
  ∃ (f : Fin m → Hue) (bad : List (Fin m)), Paints ss f ∧
    (∀ e, f e = 3 → e ∈ bad) ∧ bad.length ≤ n

/-- A circuit is indexed by a cyclic sequence of edges. Use position 0 as
the unique deleted position of each odd circuit. -/
structure Cover (m : Nat) where
  count : Nat
  len : Fin count → Nat
  size : ∀ i, 3 ≤ len i
  edge : Fin count → Nat → Fin m
  loc : Fin m → Option (Fin count × Nat)
  index : ∀ i j, j < len i → loc (edge i j) = some (i,j)
  inverse : ∀ e i j, loc e = some (i,j) → j < len i ∧ edge i j = e

namespace Cover
variable {m : Nat} (C : Cover m)
def corner (a b c : Fin m) :=
  C.loc c = none ∧ ∃ i j, j < C.len i ∧ C.loc a = some (i,j) ∧
    C.loc b = some (i,if j+1 = C.len i then 0 else j+1)

def compatible (ss : List (Star m)) :=
  ∀ s ∈ ss, let a := s.1; let b := s.2.1; let c := s.2.2
    C.corner a b c ∨ C.corner a c b ∨ C.corner b a c ∨
    C.corner b c a ∨ C.corner c a b ∨ C.corner c b a

def edges (s : Star m) := [s.1,s.2.1,s.2.2]

/-- Every successive pair must actually meet, including the last and
first edges. This rules out a repeated turn at both ends of an edge. -/
def follows (ss : List (Star m)) :=
  ∀ i j, j < C.len i → ∃ s ∈ ss, C.edge i j ∈ edges s ∧
    C.edge i (if j+1 = C.len i then 0 else j+1) ∈ edges s

def valid (ss : List (Star m)) := C.compatible ss ∧ C.follows ss

def odds := (List.finRange C.count).filter fun i => C.len i % 2 == 1
def oddCount := C.odds.length

def alt (n j : Nat) : Hue :=
  if n%2 = 1 ∧ j = 0 then 3 else if j%2 = 0 then 0 else 1

def paint (e : Fin m) : Hue :=
  match C.loc e with
  | none => 2
  | some (i,j) => alt (C.len i) j

theorem alternate (n j : Nat) (hj : j < n) :
    proper (alt n j) (alt n (if j+1 = n then 0 else j+1)) 2 := by
  unfold proper OK alt
  repeat' split
  all_goals first | decide | omega

theorem atCorner {a b c} (h : C.corner a b c) : proper (C.paint a) (C.paint b) (C.paint c) := by
  obtain ⟨hc,i,j,hj,ha,hb⟩ := h
  simpa only [paint,ha,hb,hc] using alternate _ _ hj

theorem colours {ss} (h : C.valid ss) : Paints ss C.paint := by
  intro s hs
  rcases h.1 s hs with a|a|a|a|a|a
  · exact C.atCorner a
  · exact (perm _ _ _ (C.atCorner a)).1
  · exact (perm _ _ _ (C.atCorner a)).2.1
  · exact (perm _ _ _ (C.atCorner a)).2.2.2.1
  · exact (perm _ _ _ (C.atCorner a)).2.2.1
  · exact (perm _ _ _ (C.atCorner a)).2.2.2.2

theorem delete {ss} (h : C.valid ss) : Delete ss C.oddCount := by
  refine ⟨C.paint,C.odds.map (fun i => C.edge i 0),C.colours h,?_,by simp [oddCount]⟩
  intro e he
  unfold paint at he
  cases eq : C.loc e with
  | none => simp [eq] at he
  | some p =>
    rcases p with ⟨i,j⟩
    rw [eq] at he
    have hp : C.len i % 2 = 1 ∧ j = 0 := by
      change alt (C.len i) j = 3 at he
      unfold alt at he
      split at he
      · assumption
      · split at he <;> contradiction
    obtain ⟨odd,rfl⟩ := hp
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [odd]⟩,
      (C.inverse e i _ eq).2⟩
end Cover

def Resistance {m} (ss : List (Star m)) (r : Nat) :=
  Delete ss r ∧ ∀ t, Delete ss t → r ≤ t
def Oddness {m} (ss : List (Star m)) (o : Nat) :=
  (∃ C : Cover m, C.valid ss ∧ C.oddCount = o) ∧
  ∀ C : Cover m, C.valid ss → o ≤ C.oddCount

theorem res_le_odd {m} {ss : List (Star m)} {r o} (hr : Resistance ss r)
    (ho : Oddness ss o) : r ≤ o := by
  obtain ⟨C,hc,rfl⟩ := ho.1
  exact hr.2 _ (C.delete hc)
end SnarkRank.Colour
