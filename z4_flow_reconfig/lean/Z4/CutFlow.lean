-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Cut
import Z4.Incidence
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace Tube
open Cyclic
theorem capFlux {a : Row} (h : Cap a) : zero a := by
  unfold Cap OK zero total plus digit parity Vt at *
  dsimp only at *
  cut_sat

theorem vertFlux {a b : Row} (h : Vert a b) (z : zero a) : zero b := by
  unfold Vert zero total plus digit parity Vt at *
  dsimp only at *
  cut_sat

theorem bandFlux {a b : Row} (h : Band a b) (z : zero a) : zero b := by
  unfold Band OK zero total plus digit parity Vt at *
  dsimp only at *
  cut_sat

theorem cutZero {n : Nat} {t : Rows} (h : Legal n t) (j : Nat) (hj : j ≤ n+1) :
    zero (t.y j) := by
  induction j with
  | zero => exact vertFlux (h.v 0 hj) (capFlux h.top)
  | succ j ih =>
    apply vertFlux (h.v _ hj)
    have e := h.step j (by omega)
    unfold joinRow at e
    split at e
    · have a := (bits _).mp (bandFlux e (ih (by omega)))
      apply (bits _).mpr
      unfold Roll flux at *
      dsimp only at a
      omega
    · exact bandFlux e (ih (by omega))

def pureJoin (n j : Nat) (x y : Row) :=
  if offset n j then dry x (Roll y) else dry x y

theorem align {n j : Nat} {x y : Row} (h : pureJoin n j x y) (z : zero x) :
    ∃ x', dry x' y ∧ zero x' := by
  unfold pureJoin at h
  split at h
  · refine ⟨⟨x.c,x.d,x.e,x.a,x.b⟩,?_,?_⟩
    · unfold dry Band OK Roll at *
      dsimp only at *
      cut_sat
    · have a := (bits _).mp z
      apply (bits _).mpr
      unfold flux at *
      dsimp only
      omega
  · exact ⟨_,h,z⟩

def fourPure (n j : Nat) (t : Rows) :=
  (∀ i, j ≤ i → i ≤ j+3 → pureJoin n i (t.y i) (t.x (i+1))) ∧
  (∀ i, j < i → i ≤ j+3 → seam (t.x i) (t.y i))

theorem obstruction {n : Nat} {f : Pos n → Z} (h : Valid (graph n) ZR f)
    (j : Nat) (hj : j+3 ≤ n) : ¬ fourPure n j (read f) := by
  rintro ⟨d,s⟩
  obtain ⟨a,p,z⟩ := align (d j le_rfl (by omega)) (cutZero (readLegal h) j (by omega))
  have other (i : Nat) (l : j < i) (u : i ≤ j+3) :
      dry ((read f).y i) ((read f).x (i+1)) := by
    have v := d i (by omega) u
    simpa [pureJoin,offset,show i ≠ 0 by omega] using v
  exact fourBelts _ _ _ _ _ _ _ _ p (s (j+1) (by omega) (by omega))
    (other (j+1) (by omega) (by omega)) (s (j+2) (by omega) (by omega))
    (other (j+2) (by omega) (by omega)) (s (j+3) (by omega) (by omega))
    (other (j+3) (by omega) (by omega)) ((bits _).mp z)
end Tube
