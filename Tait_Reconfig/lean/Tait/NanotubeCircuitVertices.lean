import Tait.NanotubeGraphColorings

namespace Tait.Nanotube.GraphRows
open Tait.Nanotube Tait.Nanotube.Connectivity

def vertexProper (s i o : Option Color) : Prop :=
  ∃ a b c, s=some a ∧ i=some b ∧ o=some c ∧ a≠b ∧ b≠c ∧ c≠a

def lineAt (s e : Word) (initial : Color) (j : Nat) : Prop :=
  vertexProper s[j]? (initial::e)[j]? e[j]?

def beforeEdge (e : Word) : Nat → Option Color
  | 0 => e.getLast?
  | n+1 => e[n]?

/-- The physical vertex with cyclic position j has its spoke, the preceding
circuit edge, and the circuit edge starting at j. -/
def atVertex (s e : Word) (j : Nat) : Prop := vertexProper s[j]? (beforeEdge e j) e[j]?

private theorem walk_at {s e : Word} {i l : Color} (h : Walk s i e l) {j : Nat} (hj : j<s.length) :
    lineAt s e i j := by
  induction h generalizing j with
  | nil => simp at hj
  | @cons a i o last ss ee proper tail ih =>
    cases j with
    | zero => exact ⟨a,i,o,rfl,rfl,rfl,proper⟩
    | succ j => exact ih (Nat.lt_of_succ_lt_succ hj)

private theorem toWalk (s e : Word) (i : Color) (width : s.length=e.length)
    (h : ∀ j, j<s.length → lineAt s e i j) : ∃ last, Walk s i e last := by
  induction s generalizing e i with
  | nil =>
    cases e with
    | nil => exact ⟨i,.nil _⟩
    | cons => simp at width
  | cons a ss ih =>
    cases e with
    | nil => simp at width
    | cons o ee =>
      have triple := h 0 (by simp)
      simp [lineAt,vertexProper] at triple
      obtain ⟨last,tail⟩ := ih ee o (Nat.succ.inj width)
        (fun j hj => h (j+1) (Nat.succ_lt_succ hj))
      exact ⟨last,.cons triple tail⟩

private theorem at_agrees {s e : Word} {i : Color} (h : e.getLast?=some i) (j : Nat) :
    atVertex s e j ↔ lineAt s e i j := by
  cases j <;> simp [atVertex,lineAt,beforeEdge,h]

/-- Circuit validity is equivalent to ordinary cubic propriety at every
vertex. The check includes the wraparound edge of the circuit. -/
theorem circuit_iff_vertices (s e : Word) :
    ProperCircuit s e ↔ s.length=e.length ∧ ∀ j, j<s.length → atVertex s e j := by
  constructor
  · rintro ⟨i,h⟩
    refine ⟨h.length_eq,?_⟩
    intro j hj
    cases e with
    | nil => have hh:=h.length_eq; simp at hh; simp [hh] at hj
    | cons o es =>
      have last : (o::es).getLast?=some i := by simpa using h.last_edge
      exact (at_agrees last j).mpr (walk_at h hj)
  · rintro ⟨len,localH⟩
    cases e with
    | nil => simp at len; subst s; exact ⟨.red,.nil _⟩
    | cons o es =>
      let i := (o::es).getLast (by simp)
      have sel : (o::es).getLast?=some i := List.getLast?_eq_some_getLast (by simp)
      obtain ⟨last,h⟩ := toWalk s _ i len (fun j hj => (at_agrees sel j).mp (localH j hj))
      have fin : (o::es).getLast?=some last := by simpa using h.last_edge
      exact ⟨i,(Option.some.inj (fin.symm.trans sel)) ▸ h⟩

end Tait.Nanotube.GraphRows
