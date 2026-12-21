import ParityTunneling.PhysicalMoves

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Single two-color components in physical row coordinates for arbitrary tube width. -/
namespace ParityTunneling.WidthMoves
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows PhysicalMoves
def spoke (w L row i : Nat) : Key := if row=0 then Key.cut 0 i else if row=L+1 then .cut L i else
  let f := (row-1)%2==0
  let slot := (slots w f)[i]?.getD ⟨false,0⟩
  .cut (if slot.lower then row else row-1) slot.column
def incidence (w L row i : Nat) : List Key :=
  let pole := row=0 ∨ row=L+1
  let n := if pole then w else 2*w
  if row>L+1 ∨ i≥n then [] else [spoke w L row i,.ring row ((i+n-1)%n),.ring row i]

def Meets (w L : Nat) (a b : Key) := ∃ row i, a∈incidence w L row i ∧ b∈incidence w L row i
def Related (w L : Nat) (x : EdgeColoring) (o : Color) (a b : Key) :=
  Meets w L a b ∧ active o (read x a)=true ∧ active o (read x b)=true
noncomputable def switched (w L : Nat) (x : EdgeColoring) (o : Color) (root e : Key) : Option Color :=
  open Classical in if Path (Related w L x o) root e then (read x e).map (flip o) else read x e

def SingleAt (w L : Nat) (x y : EdgeColoring) := ∃ o r,
  active o (read x r)=true ∧ ∀ e, read y e=switched w L x o r e

private theorem links_preserved {w L x y o r} (move : ∀ e, read y e=switched w L x o r e) :
    Related w L y o=Related w L x o := by
  have keep : ∀ (c : Color) (v : Option Color), active c (v.map (flip c))=active c v := by decide
  have mask (e) : active o (read y e)=active o (read x e) := by
    rw [move,switched]; split <;> first | apply keep | rfl
  funext a b
  simp only [Related,mask]

theorem symmetric {w L x y} (h : SingleAt w L x y) : SingleAt w L y x := by
  obtain ⟨o,r,act,move⟩ := h
  have same := links_preserved move
  have root : Path (Related w L x o) r r := .refl _
  refine ⟨o,r,?_,fun e => ?_⟩
  · rw [move,switched,if_pos root]
    exact ((by decide : ∀ c v, active c (Option.map (flip c) v)=active c v) o _).trans act
  · unfold switched
    rw [same,move,switched]
    by_cases yes : Path (Related w L x o) r e
    · simp only [if_pos yes]
      exact (by decide : ∀ (o : Color) (v : Option Color), v=(v.map (flip o)).map (flip o)) o _
    · simp [yes]


theorem six_single {L x y} : SingleAt 6 L x y ↔ PhysicalMoves.Single L x y := Iff.rfl
end ParityTunneling.WidthMoves
