import ParityTunneling.BlockSwitches
import ParityTunneling.FiveFoldQuotient
import ParityTunneling.SixOrbits
import Mathlib.Data.Fintype.Card

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Marked disjoint windows produce distinct vertices of the actual color
quotient. A witness names the complete replacement and its physical cycle. -/
namespace ParityTunneling.BlockSwitches
open Tait.Nanotube Tait.Nanotube.Connectivity
abbrev Source (w L : Nat) := {x // x∈closedCodes w L (sector w)}

def Eligible (L pos : Nat) := ∃ off n, pos=off+1 ∧ L=off+(2*n+2)
def Marked (w : Nat) (x : Code) {b : Nat} (pos : Fin b → Nat) := {j : Fin b // markedAt w (pos j) x=true}

def Witnessed {w L : Nat} {Q : Type} (project : Source w L → Q) (x : Source w L) (q : Q) : Prop :=
  q≠project x ∧ ∃ y : Source w L, project y=q ∧
    y.val.head?=x.val.head? ∧ y.val.getLast?=x.val.getLast? ∧ residue y.val=residue x.val ∧
    ∃ pos, Eligible L pos ∧ Replacement w pos x.val y.val

theorem replacement_ne {w pos x y} (h : Replacement w pos x y) : x≠y := by
  obtain ⟨pre,l,t,a,b,tail,_,rfl,rfl,ne,_⟩ := h
  intro eq
  obtain ⟨rfl,eq'⟩ := List.cons.inj (List.append_cancel_left eq)
  obtain ⟨rfl,_⟩ := List.cons.inj eq'
  exact ne rfl

private theorem pack {w L b : Nat} (hw : w=5 ∨ w=6) {Q : Type} (project : Source w L → Q)
    (fixed : ∀ x y : Source w L, x.val.head?=y.val.head? → project x=project y → x=y)
    (x : Source w L) (pos : Fin b → Nat) (bounded : ∀ j, Eligible L (pos j))
    (separated : ∀ i j, i<j → pos i+2≤pos j) :
    Nonempty (Marked w x.val pos ↪ {q // Witnessed project x q}) := by
  classical
  have one (i : Marked w x.val pos) : ∃ y : Source w L,
      Replacement w (pos i.val) x.val y.val ∧ residue y.val=residue x.val ∧
      y.val.head?=x.val.head? ∧ y.val.getLast?=x.val.getLast? := by
    obtain ⟨off,n,position,depth⟩ := bounded i.val
    have hx : x.val∈closedCodes w (off+(2*n+2)) (sector w) := by rw [← depth]; exact x.property
    have hm : markedAt w (off+1) x.val=true := by rw [← position]; exact i.property
    obtain ⟨z,hz,repl,phase,pole,cap⟩ := closed_switch hw hx hm
    refine ⟨⟨z,by rwa [depth]⟩,?_,phase,pole,cap⟩
    simpa only [position] using repl
  choose next data using one
  let f (i : Marked w x.val pos) : {q // Witnessed project x q} :=
    ⟨project (next i),fun same => replacement_ne (data i).1
      (congrArg Subtype.val (fixed _ _ (data i).2.2.1 same)).symm,
      next i,rfl,(data i).2.2.1,(data i).2.2.2,(data i).2.1,_,bounded i.val,(data i).1⟩
  refine ⟨⟨f,?_⟩⟩
  intro i j eq
  have same := fixed (next i) (next j) ((data i).2.2.1.trans (data j).2.2.1.symm) (congrArg Subtype.val eq)
  have codes := congrArg Subtype.val same
  rcases lt_trichotomy i.val j.val with lt|eq'|gt
  · exact False.elim (disjoint_replacements (data i).1 (data j).1 (separated _ _ lt) codes)
  · exact Subtype.ext eq'
  · exact False.elim (disjoint_replacements (data j).1 (data i).1 (separated _ _ gt) codes.symm)

def fiveProject {L} (x : Source 5 L) : FiveFoldQuotient.QuotientColoring L :=
  Quotient.mk (FiveFoldQuotient.orbitSetoid L) ⟨x.val,(FiveFoldQuotient.end_spec.mp x.property).1⟩

theorem five_injection {L b} (x : Source 5 L) (pos : Fin b → Nat)
    (bounded : ∀ j, Eligible L (pos j)) (separated : ∀ i j, i<j → pos i+2≤pos j) :
    Nonempty (Marked 5 x.val pos ↪ {q // Witnessed fiveProject x q}) := by
  apply pack (Or.inl rfl) _ _ x pos bounded separated
  intro a b pole eq
  exact Subtype.ext (congrArg (fun z : FiveFoldQuotient.Vertex L => z.val) (FiveFoldQuotient.fixed_pole_injective
    ⟨a.val,(FiveFoldQuotient.end_spec.mp a.property).1⟩
    ⟨b.val,(FiveFoldQuotient.end_spec.mp b.property).1⟩ pole eq))

noncomputable def sixProject {L} (x : Source 6 L) : SixOrbits.Orbits L .balanced := SixOrbits.orbit x

theorem six_injection {L b} (x : Source 6 L) (pos : Fin b → Nat)
    (bounded : ∀ j, Eligible L (pos j)) (separated : ∀ i j, i<j → pos i+2≤pos j) :
    Nonempty (Marked 6 x.val pos ↪ {q // Witnessed sixProject x q}) :=
  pack (Or.inr rfl) sixProject (fun a b pole same => SixOrbits.fixed_pole_injective (L:=L) (s:=.balanced) a b pole same)
    x pos bounded separated
end ParityTunneling.BlockSwitches
