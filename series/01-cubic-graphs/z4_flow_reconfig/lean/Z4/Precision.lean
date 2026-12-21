-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Family
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Cyclic
open Finset
open scoped Classical
noncomputable section
theorem kleinXor : ∀ a b c : Fin 4,
    (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ ((a.val ^^^ b.val) ^^^ c.val) = 0) ↔
      ∃ x : K, kv x 0 = a.val ∧ kv x 1 = b.val ∧ kv x 2 = c.val := by decide
theorem kleinInj : ∀ x y : K, (∀ i, kv x i = kv y i) → x = y := by decide
theorem intInj {x y : I} (e : x.raw = y.raw) : x = y := by
  have h := (zstar y.red).2 x.red (fun i => sameRaw x y i (congrFun e i))
  cases x; cases y
  simp only at h e
  cases e; cases h; rfl

variable {V X : Type} [Fintype V] {G : Net V}
inductive Within (G : Net V) (R : Rule X) (b : Nat) (Q : V → X → Prop) :
    (V → X) → (V → X) → Prop where
  | step {f g} : Valid G R f → Valid G R g → (∀ v, Q v (f v)) → (∀ v, Q v (g v)) →
      cost R f g ≤ b → Single G R f g → Within G R b Q f g
  | join {f g h} : Within G R b Q f g → Within G R b Q g h → Within G R b Q f h

theorem walkWithin (G : Net V) (R : Rule X) (Q : V → X → Prop) {b : Nat} {f g : V → X}
    (a : ∀ v, Q v (f v)) (c : ∀ v, Q v (g v))
    (hf : Valid G R f) (hg : Valid G R g) (h : cost R f g ≤ b) :
    Within G R b Q f g := by
  classical
  let supp := fun (x y : V → X) => univ.filter (fun v => ∃ i, Diff R x y v i)
  suffices ∀ n, ∀ x y : V → X, Valid G R x → Valid G R y → (∀ v, Q v (x v)) → (∀ v, Q v (y v)) → cost R x y ≤ b →
      (supp x y).card ≤ n → Within G R b Q x y from this _ f g hf hg a c h (le_refl _)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hx hy ax ay hb hn
    by_cases hc : Single G R x y
    · exact .step hx hy ax ay hb hc
    unfold Single at hc
    simp only [not_forall] at hc
    push Not at hc
    obtain ⟨S,cut,v,i,w,j,hv,hw,sep⟩ := hc
    let z := fun a => if S a then y a else x a
    have hz : Valid G R z := by
      intro a p
      have l := hx a p
      have r := hy a p
      dsimp [z] at *
      by_cases e : R.val (x a) p = R.val (y a) p
      · split <;> split <;> first | assumption | exact l.trans (congrArg R.rev e) | exact r.trans (congrArg R.rev e.symm)
      · rw [← propext (cut a p e)]
        split <;> assumption
    have az (v) : Q v (z v) := by unfold z; split; exact ay v; exact ax v
    have left : ∀ a p, Diff R x z a p → Diff R x y a p ∧ S a := by
      intro a p
      by_cases e : S a <;> simp [Diff,z,e]
    have right : ∀ a p, Diff R z y a p → Diff R x y a p ∧ ¬ S a := by
      intro a p
      by_cases e : S a <;> simp [Diff,z,e]
    have smaller (u t : V → X) (sub : ∀ a p, Diff R u t a p → Diff R x y a p)
        (same : ∀ a p c q, Diff R u t a p → Diff R u t c q → (S a ↔ S c))
        (hu : Valid G R u) (ht : Valid G R t) (au : ∀ v, Q v (u v)) (at₀ : ∀ v, Q v (t v)) : Within G R b Q u t := by
      have lt : supp u t ⊂ supp x y := by
        simp only [Finset.ssubset_def, Finset.subset_iff, supp, mem_filter, mem_univ, true_and]
        refine ⟨fun a ⟨p,hp⟩ => ⟨p, sub a p hp⟩, fun hh => ?_⟩
        obtain ⟨p,hp⟩ := hh (x := v) ⟨i,hv⟩
        obtain ⟨q,hq⟩ := hh (x := w) ⟨j,hw⟩
        rcases sep with ⟨l,r⟩ | ⟨l,r⟩
        · exact r ((same v p w q hp hq).mp l)
        · exact l ((same v p w q hp hq).mpr r)
      exact ih _ (lt_of_lt_of_le (card_lt_card lt) hn) u t hu ht au at₀ ((cost_mono sub).trans hb) (le_refl _)
    exact .join (smaller x z (fun a p e => (left a p e).1)
      (fun a p c q e d => iff_of_true (left a p e).2 (left c q d).2) hx hz ax az)
      (smaller z y (fun a p e => (right a p e).1)
      (fun a p c q e d => iff_of_false (right a p e).2 (right c q d).2) hz hy az ay)


theorem fibre {u v : V → I} (hu : Valid G IR u) (hv : Valid G IR v)
    (h : π u = π v) : Within G IR 0 (fun w x => x.red = π u w) u v :=
  walkWithin _ _ _ (fun _ => rfl) (fun w => (congrFun h w).symm) hu hv
    ((cost_zero IR).mpr fun w => fiberLocal _ _ (congrFun h w)).le

theorem commonZero {f g : V → Z} (hf : Valid G ZR f) (hg : Valid G ZR g)
    (h : cost ZR f g ≤ 0) :
    ∃ u v, Valid G IR u ∧ Valid G IR v ∧ π u = f ∧ π v = g ∧
      ∀ w i, Diff IR u v w i ↔ Diff ZR f g w i := by
  let t := fun w => ((f w).1,(g w).2)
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
  obtain ⟨q,hq,nq⟩ := complement hf
  obtain ⟨a,c,ha,hc,ea,ec,eq⟩ := common hf ht hq nq nq
  obtain ⟨d,hd,ed,sub⟩ := oddLift hc hg (fun w => by rw [ec])
  refine ⟨a,d,ha,hd,ea,ed,fun w i => ⟨?_,?_⟩⟩
  · intro ne e
    have fact : ∀ x y : Z, ∀ p, zv x p = zv y p → zv (x.1,y.2) p = zv y p := by decide
    have l : zv (t w) i = zv (g w) i := fact _ _ _ e
    have u : ¬ Diff IR a c w i := mt (eq w i).mp (fun k => k (Eq.trans e l.symm))
    have v : ¬ Diff IR c d w i := mt (sub w i) (by rw [ec]; exact fun k => k l)
    exact ne (Eq.trans (Classical.byContradiction u) (Classical.byContradiction v))
  · intro ne e
    apply ne
    rw [← ea,← ed]
    exact sameRaw _ _ _ e
end
end Cyclic
