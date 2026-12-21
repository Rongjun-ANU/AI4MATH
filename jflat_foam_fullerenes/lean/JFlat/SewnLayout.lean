/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnTransfer

/-! Exact location of the two short edges, the four stubs and both
    smoothings in the marked webs. The exterior need only be counted
    once. No enumeration of tester colorings enters these checks. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
open Roots Interface

def unordered (w : Web) := (w.flatMap labels).eraseDups

theorem unordered_perm (w : Web) : (edges w).Perm (unordered w) := List.mergeSort_perm _ _

def outerEdges (ws : Array Web) (m : Nat) (ps : Bits) :=
  (unordered ws[0]!).filter fun e => e != m && !ps.toList.contains e

def layout (ws : Array Web) (m : Nat) (ps : Bits) (n p q r s : Nat) : Prop :=
  let l := outerEdges ws m ps
  ps = #[p,q,r,s] ∧
  ((m,p,q) ∈ ws[0]! ∨ (q,m,p) ∈ ws[0]! ∨ (p,q,m) ∈ ws[0]!) ∧
  (m,q,r) ∈ ws[1]! ∧
  ws[0]!.length = n+2 ∧ (unordered ws[0]!).Perm (l ++ [m,p,q,r,s]) ∧
  ws[1]!.length = n+2 ∧ (unordered ws[1]!).Perm (l ++ [m,p,q,r,s]) ∧
  ws[2]!.length = n ∧ (unordered ws[2]!).Perm (l ++ [min p q,min r s]) ∧
  ws[3]!.length = n ∧ (unordered ws[3]!).Perm (l ++ [min p s,min q r])

instance layout_decidable (ws : Array Web) (m : Nat) (ps : Bits) (n p q r s : Nat) :
    Decidable (layout ws m ps n p q r s) := by
  unfold layout
  dsimp only
  repeat' first | refine @instDecidableAnd _ _ ?_ ?_ | infer_instance

def Model (a : Input) := ∃ n p q r s, layout a.web a.mark a.ports n p q r s

variable {a : Input} {j i : Nat} {o : Bool} {t : Frame} {d : Quad} {lift : Bool}

theorem of_source {w : Web} {m n p q r s : Nat} (h : t.source w m d lift = true)
    (k : layout ((corners w m).getD default).1 m ((corners w m).getD default).2 n p q r s) :
    Model t.input := by
  simp only [Frame.source,Bool.and_eq_true,beq_iff_eq] at h
  rw [h.1.1.1.1.2] at k
  exact ⟨_,_,_,_,_,by rw [h.1.1.1.1.1]; exact k⟩

set_option maxHeartbeats 2000000 in
theorem c30_layout : layout ((corners JFlat.c30 15).getD default).1 15
    ((corners JFlat.c30 15).getD default).2 28 2 14 16 17 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem w4_layout : layout ((corners JFlat.w4 4).getD default).1 4
    ((corners JFlat.w4 4).getD default).2 26 1 12 13 5 := by
  decide +kernel

theorem c30_model (h : t.source JFlat.c30 15 d lift = true) : Model t.input := of_source h c30_layout
theorem w4_model (h : t.source JFlat.w4 4 d lift = true) : Model t.input := of_source h w4_layout

namespace Model
variable (H : Model a)

include H in
/-- Recover the short edge from the two legs at its endpoint. -/
theorem short {b : Nat} (hb : b < 2) {c : Paint} (h : Exhaust.Tait a.web[b]! (hue c)) :
    let l := (portsAt a.ports.toList b).map (hue c)
    hue c a.mark + l[b]! + l[b+1]! = 3 ∧ a.mark ∈ edges a.web[b]! := by
  obtain ⟨n,p,q,r,s,x,v,w,_,e,_,f,_⟩ := H
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · refine ⟨?_,(unordered_perm _).mem_iff.mpr (e.mem_iff.mpr (by simp))⟩
    simp [portsAt,x]
    rcases v with u | u | u <;> have k := Middle.balance h u <;> omega
  · refine ⟨?_,(unordered_perm _).mem_iff.mpr (f.mem_iff.mpr (by simp))⟩
    simpa [portsAt,x] using Middle.balance h w

end Model
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
