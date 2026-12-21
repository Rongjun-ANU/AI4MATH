-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Family
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace Cyclic
noncomputable section
local instance : Fintype (Option P) :=
  ⟨{none,some 0,some 1,some 2},by
    rintro (_|i)
    · simp
    · fin_cases i <;> decide⟩

def selected (r : Option P) (i : P) := ∃ j : P, r = some j ∧ j ≠ i
def oddMark (x : Z) (r : Option P) := selected r x.1
def flip (x : Z) : Option P → Z
  | none => x
  | some r => if r = x.1 then (x.1,!x.2) else (third r x.1,x.2)

instance (r : Option P) (i : P) : Decidable (selected r i) := by unfold selected; infer_instance
instance (x : Z) (r : Option P) : Decidable (oddMark x r) := by unfold oddMark; infer_instance

theorem flipStar : (∀ x : Z, ∀ r i, zv x i ≠ zv (flip x r) i ↔ selected r i) ∧
    (∀ x y : Z, ∀ r, (∀ i, zv x i ≠ zv y i ↔ selected r i) → y = flip x r) ∧
    (∀ x y : Z, (∃ i, zv x i = zv y i) → ∃ r, y = flip x r) := by decide

def pass (x : Z) (r : Option P) (i : P) (y : Z) (s : Option P) (j : P) :=
  (selected r i ↔ selected s j) ∧ (selected r i →
    ((oddMark x r ↔ oddMark y s) ∧ (i = x.1 → y.2 = !x.2)))

theorem flipEdge (x y : Z) (i j : P) (r s : Option P) (h : zv y j = zr (zv x i)) :
    zv (flip y s) j = zr (zv (flip x r) i) ↔ pass x r i y s j := by
  revert h
  unfold pass
  revert x y i j r s
  decide

variable {V : Type} {G : Net V}
def legalSwitch (G : Net V) (f : V → Z) (r : V → Option P) :=
  ∀ v i, let d := G.link (v,i)
         pass (f v) (r v) i (f d.1) (r d.1) d.2

theorem switchRule {f : V → Z} (hf : Valid G ZR f) (r : V → Option P) :
    (∃ g, Valid G ZR g ∧ ∀ v i, Diff ZR f g v i ↔ selected (r v) i) ↔ legalSwitch G f r := by
  constructor
  · rintro ⟨g,hg,e⟩ v i
    have eq (v) := flipStar.2.1 (f v) (g v) (r v) (e v)
    apply (flipEdge _ _ _ _ _ _ (hf v i)).mp
    rw [← eq,← eq]
    exact hg v i
  · intro h
    exact ⟨fun v => flip (f v) (r v),fun v i => (flipEdge _ _ _ _ _ _ (hf v i)).mpr (h v i),
      fun v i => flipStar.1 _ _ _⟩

theorem uniform {f g : V → Z} {r : V → Option P} (h : legalSwitch G f r)
    (a : ∀ v i, Diff ZR f g v i ↔ selected (r v) i) (c : Single G ZR f g)
    (v i w j) (p : selected (r v) i) (q : selected (r w) j) :
    oddMark (f v) (r v) ↔ oddMark (f w) (r w) :=
  c (fun t => oddMark (f t) (r t))
    (fun t k e => ((h t k).2 ((a t k).mp e)).1) v i w j ((a v i).mpr p) ((a w j).mpr q)

theorem markPair [Fintype V] {f g : V → Z} (h : cost ZR f g = 0) :
    ∃ r : V → Option P, ∀ v i, Diff ZR f g v i ↔ selected (r v) i := by
  have a (v : V) := flipStar.2.2 (f v) (g v) ((cost_zero _).mp h v)
  refine ⟨fun v => Classical.choose (a v),fun v i => ?_⟩
  change zv (f v) i ≠ zv (g v) i ↔ _
  rw [Classical.choose_spec (a v)]
  exact flipStar.1 _ _ _

abbrev CubeV := Bool × Bool × Bool
def cube : Net CubeV where
  link := fun d => ((corners (!d.1.1,d.1.2.1,d.1.2.2) (d.1.1,!d.1.2.1,d.1.2.2)
    (d.1.1,d.1.2.1,!d.1.2.2) d.2),d.2)
  inv := by intro x; revert x; decide
  free := by decide
def cubeZ (v : CubeV) : Z := (2,xor v.1 v.2.1)
def cubeY (v : CubeV) : Z := (2,xor (xor v.1 v.2.1) v.2.2)
def cubeX (v : CubeV) : Z := (0,xor (xor v.1 v.2.1) v.2.2)
theorem cubeEscape :
    (∀ v, (cubeZ (cube.link (v,2)).1).2 = (cubeZ v).2) ∧
    Path cube ZR 0 cubeZ cubeX ∧ (∀ v, (cubeZ v).1 ≠ (cubeX v).1) := by
  have a : Valid cube ZR cubeZ := by unfold Valid; decide
  have b : Valid cube ZR cubeY := by unfold Valid; decide
  have c : Valid cube ZR cubeX := by unfold Valid; decide
  refine ⟨by decide,.join (path_of_cost _ _ a b ?_) (path_of_cost _ _ b c ?_),by decide⟩
  · exact ((cost_zero _).mpr (by decide)).le
  · exact ((cost_zero _).mpr (by decide)).le
end
end Cyclic
