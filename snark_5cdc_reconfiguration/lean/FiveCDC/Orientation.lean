-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.PetersenTheorem
namespace FiveCDC.P
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

-- The bit at an edge records traversal from its first endpoint.
def outAt (a d : M) (u : V) (j : Port) : Bool :=
  let e := star u j
  bits a e && (bits d e == decide ((ends e).1 = u))
def balanced (a d : M) : Prop :=
  d &&& a = d ∧ ∀ u : V,
    (outAt a d u 0).toNat + (outAt a d u 1).toNat + (outAt a d u 2).toNat =
    (through a u).toNat
instance (a d : M) : Decidable (balanced a d) := by unfold balanced; infer_instance

def Coherent (x : Index) := ∃ D : Col → M, (∀ i, balanced (val x i) (D i)) ∧
    union5 D = 32767 ∧ union5 (fun i => val x i ^^^ D i) = 32767

theorem included {a d : M} (h : balanced a d) (e : E) :
    (bits d e && bits a e) = bits d e := by
  have q := congrArg (fun m => bits m e) h.1
  simpa [bits] using q

theorem unique_direction {a d f : M} (c : Circuit petersen (bits a))
    (h : balanced a d) (k : balanced a f) : d = f ∨ d = a ^^^ f := by
  let z := addB (bits d) (bits f)
  have incl : Sub z (bits a) := by
    intro e
    exact (show ∀ x y r : Bool, (x && r) = x → (y && r) = y →
      (x ^^ y) = true → r = true by decide) _ _ _ (included h e) (included k e)
  have diffAt (u : V) (j : Port) :
      z (star u j) = (outAt a d u j ^^ outAt a f u j) :=
    (show ∀ x y r b : Bool, (x && r) = x → (y && r) = y →
      (x ^^ y) = ((r && (x == b)) ^^ (r && (y == b))) by decide)
      _ _ _ (decide ((ends (star u j)).1 = u)) (included h _) (included k _)
  have ev : petersen.even z := by
    intro u
    rw [diffAt,diffAt,diffAt]
    exact (show ∀ r s t i j k : Bool, r.toNat + s.toNat + t.toNat = i.toNat + j.toNat + k.toNat →
        ((r ^^ i) ^^ (s ^^ j) ^^ (t ^^ k)) = false by decide)
        _ _ _ _ _ _ ((h.2 u).trans (k.2 u).symm)
  by_cases e : z = zeroB
  · left; apply bits_inj; funext i
    exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ (congrFun e i)
  · right; apply bits_inj; rw [bits_xor]; funext i
    exact (show ∀ x y r : Bool, (x ^^ y) = r → x = (r ^^ y) by decide)
      _ _ _ (congrFun (c.2.2 z ev incl e) i)

theorem directions : ∀ b : Bool, ∀ u : Fin 25, ∀ i : Col,
    balanced (val (b,u) i) (val (b,u) i ^^^ arrow (b,u) i) := by decide +kernel

theorem coherent_iff (x : Index) : Coherent x ↔ Orientable x := by
  constructor
  · rintro ⟨D,h,a,b⟩
    have full : ∀ a b c d e : Bool, ∃ r : Fin 32, ∀ i : Col, r.val.testBit i.val =
        (match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e) := by decide +kernel
    let g := fun i => decide (D i ≠ arrow x i)
    obtain ⟨r,k⟩ := full (g 0) (g 1) (g 2) (g 3) (g 4)
    have w : oriented x r = D := by
      funext i
      have eq : r.val.testBit i.val = g i := by rw [k]; fin_cases i <;> rfl
      unfold oriented
      rw [eq]
      by_cases d : D i = arrow x i
      · simp [g,d]
      · rw [ite_eq_left (by simp [g,d])]
        exact ((unique_direction (cycles x i) (h i) (show balanced (val x i) (arrow x i)
          from (faces_are_circuits x.1 x.2 i).2)).resolve_left d).symm
    exact ⟨r,by rw [w]; exact a, by rw [w]; exact b⟩
  · rintro ⟨r,a,b⟩
    refine ⟨oriented x r,fun i => ?_,a,b⟩
    unfold oriented
    split
    · exact directions x.1 x.2 i
    · exact (faces_are_circuits x.1 x.2 i).2

theorem switches_change_coherence {x y : Index} (h : Adj (point x) (point y)) :
    Coherent x ↔ ¬Coherent y := by rw [coherent_iff,coherent_iff]; exact reverses h

end FiveCDC.P
