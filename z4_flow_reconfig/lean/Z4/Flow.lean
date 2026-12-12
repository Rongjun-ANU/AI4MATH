-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Orientation
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Cyclic
open scoped Classical
noncomputable section
abbrev Z := P × Bool
def unit (s : Bool) : Int := if s then 1 else -1
def zv (x : Z) (i : P) : Int := if i = x.1 then 2 else unit x.2
def zr (a : Int) := if a = 2 then 2 else -a
def ZR : Rule Z := ⟨zv,zr⟩

theorem decompose (x y z : Int) (hx : x = 1 ∨ x = -1 ∨ x = 2)
    (hy : y = 1 ∨ y = -1 ∨ y = 2) (hz : z = 1 ∨ z = -1 ∨ z = 2)
    (h : (x+y+z)%4 = 0) :
    ∃ w : Z, zv w 0 = x ∧ zv w 1 = y ∧ zv w 2 = z := by
  have key : ∀ a b c : Int, (a = 1 ∨ a = -1 ∨ a = 2) →
      (b = 1 ∨ b = -1 ∨ b = 2) → (c = 1 ∨ c = -1 ∨ c = 2) →
      (a+b+c)%4 = 0 → ∃ w : Z, zv w 0 = a ∧ zv w 1 = b ∧ zv w 2 = c := by
    rintro a b c (rfl|rfl|rfl) (rfl|rfl|rfl) (rfl|rfl|rfl) <;> decide
  exact key x y z hx hy hz h

theorem zstar : ∀ w : Z, (zv w 0 + zv w 1 + zv w 2)%4 = 0 ∧
    (∀ u : Z, (∀ i, zv u i = zv w i) → u = w) := by decide

theorem zpair : ∀ x y : Z, ∀ i j : P,
    zv y j = zr (zv x i) ↔ ((i = x.1 ↔ j = y.1) ∧ (i ≠ x.1 → y.2 = !x.2)) := by decide

theorem branched : ∀ x y : Z, (∀ i, zv x i ≠ zv y i) ↔ x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by decide

structure I where
  red : Z
  raw : P → Int
  bounded : ∀ i, -3 ≤ raw i ∧ raw i ≤ 3 ∧ (raw i - zv red i)%4 = 0
  sum : raw 0 + raw 1 + raw 2 = 0

def IR : Rule I := ⟨I.raw,fun a => -a⟩
def π {V : Type} (u : V → I) := fun v => (u v).red

theorem reprRange (z : Z) (i : P) :
    zv z i = 1 ∨ zv z i = -1 ∨ zv z i = 2 := by
  unfold zv unit; split_ifs <;> simp

theorem genuine (u : I) (i : P) : u.raw i ≠ 0 := by
  have := u.bounded i
  have := reprRange u.red i
  omega

theorem encodeInt (a : P → Int) (h : ∀ i, -3 ≤ a i ∧ a i ≤ 3 ∧ a i ≠ 0)
    (e : a 0 + a 1 + a 2 = 0) : ∃ x : I, x.raw = a := by
  let r := fun i => (a i + 1)%4 - 1
  have hr (i) : r i = 1 ∨ r i = -1 ∨ r i = 2 := by
    have := h i
    unfold r
    omega
  obtain ⟨z,h₀,h₁,h₂⟩ := decompose _ _ _ (hr 0) (hr 1) (hr 2) (by unfold r; omega)
  have hz : ∀ i, zv z i = r i := by intro i; fin_cases i <;> assumption
  refine ⟨⟨z,a,fun i => ⟨(h i).1,(h i).2.1,?_⟩,e⟩,rfl⟩
  rw [hz]; unfold r; omega

variable {V : Type} {G : Net V}
theorem matching {f : V → Z} (hf : Valid G ZR f) :
    Matching G (fun v => (f v).1) :=
  fun v i => ((zpair _ _ _ _).mp (hf v i)).1

theorem project {u : V → I} (hu : Valid G IR u) : Valid G ZR (π u) := by
  intro v i
  let d := G.link (v,i)
  change zv (u d.1).red d.2 = zr (zv (u v).red i)
  have hh : (u d.1).raw d.2 = -(u v).raw i := hu v i
  have := (u d.1).bounded d.2
  have := (u v).bounded i
  have := reprRange (u v).red i
  have := reprRange (u d.1).red d.2
  unfold zr; split <;> omega

theorem sameRaw (x y : I) (i : P) (e : x.raw i = y.raw i) :
    zv x.red i = zv y.red i := by
  have := x.bounded i
  have := y.bounded i
  have := reprRange x.red i
  have := reprRange y.red i
  omega

theorem fiberLocal (x y : I) (e : x.red = y.red) : ∃ i, x.raw i = y.raw i := by
  have hh (i : P) : (x.raw i - y.raw i)%4 = 0 ∧
      -6 ≤ x.raw i - y.raw i ∧ x.raw i - y.raw i ≤ 6 := by
    have h := x.bounded i
    rw [e] at h
    have := y.bounded i
    omega
  by_contra h
  have either (i : P) : x.raw i - y.raw i = 4 ∨ x.raw i - y.raw i = -4 := by
    have hne : x.raw i ≠ y.raw i := fun e => h ⟨i,e⟩
    have hi := hh i
    omega
  have ha := x.sum
  have hb := y.sum
  rcases either 0 with h0|h0 <;> rcases either 1 with h1|h1 <;>
    rcases either 2 with h2|h2 <;> omega

variable [Fintype V]
theorem projectPath {u v : V → I} {b : Nat} (h : Path G IR b u v) :
    Path G ZR b (π u) (π v) := by
  induction h with
  | stay hf => exact .stay (project hf)
  | join _ _ h₁ h₂ => exact .join h₁ h₂
  | step hf hg hb _ =>
    apply path_of_cost G ZR (project hf) (project hg)
    exact le_trans (cost_mono (fun _ i e r => e (sameRaw _ _ i r))) hb

theorem inFiber {u v : V → I} {b : Nat} (hu : Valid G IR u)
    (hv : Valid G IR v) (h : π u = π v) : Path G IR b u v := by
  apply path_of_cost G IR hu hv
  have eq := (cost_zero IR (f := u) (g := v)).mpr fun x => fiberLocal _ _ (congrFun h x)
  exact eq.le.trans (Nat.zero_le _)

end
end Cyclic
