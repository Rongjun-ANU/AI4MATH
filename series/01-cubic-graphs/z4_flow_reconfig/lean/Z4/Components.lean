-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Lift
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Cyclic
open scoped Classical
noncomputable section
variable {V : Type} {G : Net V}

def shift (x y : Z) (i : P) : Int :=
  (if i = y.1 then unit x.2 else 0) - (if i = x.1 then unit x.2 else 0)

theorem shiftSum : ∀ x y : Z, shift x y 0 + shift x y 1 + shift x y 2 = 0 := by decide

theorem shiftBound (x : I) (y : Z) (s : x.red.2 = y.2) (i : P) :
    let r := x.raw i + shift x.red y i; -3 ≤ r ∧ r ≤ 3 ∧ (r - zv y i)%4 = 0 := by
  have h := x.bounded i
  dsimp only [shift,zv,unit] at h ⊢
  rw [s] at h ⊢
  split_ifs at * <;> omega

def move (x : I) (y : Z) (s : x.red.2 = y.2) : I :=
  ⟨y,fun i => x.raw i + shift x.red y i,shiftBound x y s,by
    have e := shiftSum x.red y
    have a := x.sum
    omega⟩

theorem oddLift {u : V → I} {g : V → Z} (hu : Valid G IR u) (hg : Valid G ZR g)
    (s : ∀ w, (π u w).2 = (g w).2) :
    ∃ v, Valid G IR v ∧ π v = g ∧ ∀ w i, Diff IR u v w i → Diff ZR (π u) g w i := by
  let f := π u
  have hf := project hu
  let v := fun w => move (u w) (g w) (s w)
  refine ⟨v,?_,rfl,?_⟩
  · intro w i
    let a := (G.link (w,i)).1
    let j := (G.link (w,i)).2
    have h : (u a).raw j = -(u w).raw i := hu w i
    have em : i = (f w).1 ↔ j = (f a).1 := matching hf w i
    have en : i = (g w).1 ↔ j = (g a).1 := matching hg w i
    have opp : i ≠ (f w).1 ∨ i ≠ (g w).1 → (f a).2 = !(f w).2 := by
      rintro (r|r)
      · exact ((zpair _ _ _ _).mp (hf w i)).2 r
      · rw [show (f a).2 = _ from s a,show (f w).2 = _ from s w]
        exact ((zpair _ _ _ _).mp (hg w i)).2 r
    change (u a).raw j + shift (f a) (g a) j = -((u w).raw i + shift (f w) (g w) i)
    unfold shift
    simp only [h,← em,← en]
    by_cases e : i = (f w).1 ∧ i = (g w).1
    · simp only [ite_eq_left e.1,ite_eq_left e.2]; omega
    · rw [opp (by by_cases hh : i = (f w).1; exact .inr (fun a => e ⟨hh,a⟩); exact .inl hh),unit_flip]
      split_ifs <;> omega
  · intro w i he eq
    apply he
    change zv (f w) i = zv (g w) i at eq
    change (u w).raw i = (u w).raw i + shift (f w) (g w) i
    have key : ∀ x y : Z, ∀ i, zv x i = zv y i → shift x y i = 0 := by decide
    rw [key _ _ _ eq,add_zero]

variable [Fintype V]
theorem liftZero {u v : V → I} (hu : Valid G IR u) (hv : Valid G IR v)
    (h : cost ZR (π u) (π v) ≤ 0) : Path G IR 0 u v := by
  let f := π u
  let g := π v
  let t := fun w => ((f w).1,(g w).2)
  have hf := project hu
  have hg := project hv
  have agree (w) (ne : (f w).1 ≠ (g w).1) : (f w).2 = (g w).2 := by
    obtain ⟨i,hi⟩ := (cost_zero ZR).mp (Nat.eq_zero_of_le_zero h) w
    exact Classical.byContradiction fun e => (branched _ _).mpr ⟨ne,e⟩ i hi
  have ht : Valid G ZR t := by
    intro w i
    let a := (G.link (w,i)).1
    let j := (G.link (w,i)).2
    have l : i = (f w).1 ↔ j = (f a).1 := matching hf w i
    have r : i = (g w).1 ↔ j = (g a).1 := matching hg w i
    refine (zpair (t w) (t a) i j).mpr ⟨l,?_⟩
    intro e
    change i ≠ (f w).1 at e
    change (g a).2 = !(g w).2
    by_cases p : i = (g w).1
    · rw [← agree w (by rw [← p]; exact e.symm),
          ← agree a (by rw [← r.mp p]; exact Ne.symm (mt l.mpr e))]
      exact ((zpair _ _ _ _).mp (hf w i)).2 e
    exact ((zpair _ _ _ _).mp (hg w i)).2 p
  obtain ⟨a,ha,ea⟩ := lifts ht
  have signs : ∀ w, (π a w).2 = (g w).2 := by rw [ea]; exact fun _ => rfl
  obtain ⟨c,hc,ec,sub⟩ := oddLift ha hg signs
  have low : cost ZR (π a) g = 0 := by
    rw [ea,cost_zero]
    intro w
    by_contra missing
    have hn : ∀ i, zv (t w) i ≠ zv (g w) i := fun i e => missing ⟨i,e⟩
    exact ((branched _ _).mp hn).2 rfl
  exact .join (sameMatch hu ha (by rw [ea]; exact fun _ => rfl))
    (.join (path_of_cost G IR ha hc ((cost_mono sub).trans low.le)) (inFiber hc hv ec))

def Compatible (G : Net V) (b : Nat) := ∀ f g, Valid G ZR f → Valid G ZR g →
  cost ZR f g ≤ b → ∃ q, Matching G q ∧ (∀ w, q w ≠ (f w).1) ∧ ∀ w, q w ≠ (g w).1

theorem components {b : Nat} (ass : b = 0 ∨ Compatible G b) {u v : V → I}
    (hu : Valid G IR u) (hv : Valid G IR v) :
    Path G IR b u v ↔ Path G ZR b (π u) (π v) := by
  refine ⟨projectPath,fun h => ?_⟩
  suffices ∀ f g, Path G ZR b f g → ∀ a c, Valid G IR a → Valid G IR c →
      π a = f → π c = g → Path G IR b a c from this _ _ h _ _ hu hv rfl rfl
  intro f g p
  induction p with
  | stay hf => exact fun _ _ ha hc ea ec => inFiber ha hc (ea.trans ec.symm)
  | step hf hg hb _ =>
    intro a c ha hc ea ec
    rcases ass with rfl|ass
    · rw [← ea,← ec] at hb; exact liftZero ha hc hb
    obtain ⟨q,hq,l,r⟩ := ass _ _ hf hg hb
    exact bridge ha hc ea ec hb q hq l r
  | join l _ hl hr =>
    intro a c ha hc ea ec
    obtain ⟨w,hw,ew⟩ := lifts l.ends.2
    exact .join (hl a w ha hw ea ew) (hr w c hw hc ew ec)

theorem downward {b : Nat} (h : Connected G IR b) : Connected G ZR b := by
  intro f g hf hg
  obtain ⟨u,hu,rfl⟩ := lifts hf
  obtain ⟨v,hv,rfl⟩ := lifts hg
  exact projectPath (h _ _ hu hv)

theorem connectivity {b : Nat} (h : b = 0 ∨ Compatible G b) :
    Connected G IR b ↔ Connected G ZR b :=
  ⟨downward,fun a _ _ hu hv => (components h hu hv).mpr (a _ _ (project hu) (project hv))⟩
end
end Cyclic
