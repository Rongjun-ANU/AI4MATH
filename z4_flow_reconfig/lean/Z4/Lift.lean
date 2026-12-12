-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Flow
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Cyclic
open scoped Classical
noncomputable section

variable {V : Type} {G : Net V}

-- One may prescribe the small representative on any matching in the factor.
def assign (x : Z) (q : P) (d : Bool) (i : P) : Int :=
  if i = x.1 then 2 * unit d else
  if i = q then unit x.2 else -unit x.2 - 2 * unit d

theorem assignGood : ∀ (x : Z) (q : P) (d : Bool), q ≠ x.1 →
    (∀ i, -3 ≤ assign x q d i ∧ assign x q d i ≤ 3 ∧
        (assign x q d i - zv x i)%4 = 0) ∧
    assign x q d 0 + assign x q d 1 + assign x q d 2 = 0 := by decide

theorem unit_flip (b : Bool) : unit (!b) = -unit b := by cases b <;> rfl

theorem small {f : V → Z} {q : V → P} (hf : Valid G ZR f)
    (hq : Matching G q) (ne : ∀ v, q v ≠ (f v).1) :
    ∀ o : Orient G q, ∃ u, Valid G IR u ∧ π u = f ∧
      ∀ v, (u v).raw = assign (f v) (q v) (o.out v (f v).1) := by
  intro o
  let d := fun v => o.out v (f v).1
  let u : V → I := fun v => ⟨f v,assign (f v) (q v) (d v),
    (assignGood _ _ _ (ne v)).1,(assignGood _ _ _ (ne v)).2⟩
  refine ⟨u,?_,rfl,fun _ => rfl⟩
  intro v i
  let w := (G.link (v,i)).1
  let j := (G.link (v,i)).2
  change assign (f w) (q w) (d w) j = -assign (f v) (q v) (d v) i
  have e : i = (f v).1 ↔ j = (f w).1 := matching hf v i
  have l : i = q v ↔ j = q w := hq v i
  have sign : i ≠ (f v).1 → (f w).2 = !(f v).2 := ((zpair _ _ _ _).mp (hf v i)).2
  by_cases a : i = (f v).1
  · have hd : d w = !d v := by
      unfold d
      rw [← e.mp a, ← a]
      exact o.edge v i (by rw [a]; exact (ne v).symm)
    simp [assign,e.mp a,a,hd,unit_flip]; omega
  have sj := sign a
  by_cases c : i = q v
  · simp [assign,l.mp c,c,sj,unit_flip,ne v,ne w]
  have turn (v : V) (i : P) (p : i ≠ q v) (r : i ≠ (f v).1) : d v = !o.out v i := by
    have k := (thirdFacts (q v) i p.symm).2.2.2.2 (f v).1 (ne v).symm r.symm
    unfold d
    rw [k]; exact o.turn v i p
  have ee : o.out w j = !o.out v i := o.edge v i c
  have hd : d w = !d v := by rw [turn w j (mt l.mpr c) (mt e.mpr a),turn v i c a,ee]
  simp only [assign,ite_eq_right (mt e.mpr a),ite_eq_right (mt l.mpr c),ite_eq_right a,ite_eq_right c,sj,hd,unit_flip]
  omega

def another (x : Z) (b : P → Bool) : P :=
  if x.1 ≠ 0 ∧ b 0 = x.2 then 0 else if x.1 ≠ 1 ∧ b 1 = x.2 then 1 else 2

theorem anotherGood : ∀ (x : Z) (b : P → Bool),
    (∀ i, i ≠ x.1 → b (third x.1 i) = !b i) →
    ∀ i, (i = another x b ↔ i ≠ x.1 ∧ b i = x.2) := by
  intro x b
  have test : ∀ (x : Z) (a c d : Bool),
      let t := fun (i : P) => if i = 0 then a else if i = 1 then c else d
      (∀ i, i ≠ x.1 → t (third x.1 i) = !t i) →
      ∀ i, (i = another x t ↔ i ≠ x.1 ∧ t i = x.2) := by decide
  have h : b = fun i => if i = 0 then b 0 else if i = 1 then b 1 else b 2 := by
    funext i; fin_cases i <;> rfl
  rw [h]
  exact test _ _ _ _

theorem complement {f : V → Z} (hf : Valid G ZR f) :
    ∃ q, Matching G q ∧ ∀ v, q v ≠ (f v).1 := by
  obtain ⟨o⟩ := orient _ _ (matching hf)
  let q := fun v => another (f v) (o.out v)
  have key (v i) : i = q v ↔ i ≠ (f v).1 ∧ o.out v i = (f v).2 :=
    anotherGood _ _ (o.turn v) i
  refine ⟨q,?_,fun v => ((key v _).mp rfl).1⟩
  intro v i
  dsimp only
  rw [key,key]
  have e := matching hf v i
  dsimp only at e
  by_cases h : i = (f v).1
  · exact iff_of_false (fun k => k.1 h) (fun k => k.1 (e.mp h))
  have sign := ((zpair _ _ _ _).mp (hf v i)).2 h
  rw [o.edge v i h,sign]
  simp [h,mt e.mpr h]

theorem lifts {f : V → Z} (hf : Valid G ZR f) : ∃ u, Valid G IR u ∧ π u = f := by
  obtain ⟨_,hq,ne⟩ := complement hf
  obtain ⟨o⟩ := orient _ _ hq
  obtain ⟨u,hu,e,_⟩ := small hf hq ne o
  exact ⟨u,hu,e⟩

theorem common {f g : V → Z} {q : V → P}
    (hf : Valid G ZR f) (hg : Valid G ZR g) (hq : Matching G q)
    (nf : ∀ v, q v ≠ (f v).1) (ng : ∀ v, q v ≠ (g v).1) :
    ∃ u v, Valid G IR u ∧ Valid G IR v ∧ π u = f ∧ π v = g ∧
      ∀ w i, Diff IR u v w i ↔ Diff ZR f g w i := by
  obtain ⟨o⟩ := orient G q hq
  obtain ⟨u,hu,eu,a⟩ := small hf hq nf o
  obtain ⟨v,hv,ev,b⟩ := small hg hq ng o
  refine ⟨u,v,hu,hv,eu,ev,?_⟩
  intro w i
  constructor
  · intro h e
    apply h
    change (u w).raw i = (v w).raw i
    change zv (f w) i = zv (g w) i at e
    rw [a,b]
    have localEq : ∀ (x y : Z) (p i : P) (l r : Bool), p ≠ x.1 → p ≠ y.1 →
        (x.1 = y.1 → l = r) → zv x i = zv y i → assign x p l i = assign y p r i := by
      decide
    exact localEq _ _ _ _ _ _ (nf w) (ng w) (fun h => congrArg (o.out w) h) e
  · intro h e
    apply h
    rw [← eu,← ev]
    exact sameRaw _ _ i e

variable [Fintype V]

theorem bridge {f g : V → Z} {u v : V → I} {b : Nat}
    (hu : Valid G IR u) (hv : Valid G IR v) (eu : π u = f) (ev : π v = g)
    (hb : cost ZR f g ≤ b) (q : V → P) (hq : Matching G q)
    (nf : ∀ w, q w ≠ (f w).1) (ng : ∀ w, q w ≠ (g w).1) : Path G IR b u v := by
  subst f g
  obtain ⟨a,c,ha,hc,ea,ec,eq⟩ := common (project hu) (project hv) hq nf ng
  exact .join (inFiber hu ha ea.symm) (.join
    (path_of_cost G IR ha hc ((cost_mono (fun w i => (eq w i).mp)).trans hb))
    (inFiber hc hv ec))

theorem sameMatch {u v : V → I} {b : Nat}
    (hu : Valid G IR u) (hv : Valid G IR v)
    (eq : ∀ w, (π u w).1 = (π v w).1) : Path G IR b u v := by
  obtain ⟨q,hq,ne⟩ := complement (project hu)
  apply bridge hu hv rfl rfl _ q hq ne (fun w => by rw [← eq]; exact ne w)
  have h := (cost_zero ZR (f := π u) (g := π v)).mpr
    (fun w => ⟨(π u w).1, by change zv _ _ = zv _ _; simp [zv,eq w]⟩)
  exact h.le.trans (Nat.zero_le _)
end
end Cyclic
