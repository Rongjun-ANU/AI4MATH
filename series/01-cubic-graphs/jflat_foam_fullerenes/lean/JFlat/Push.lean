/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Closing

/-! The saddle changes a coloring by the list of compatible middle
sections. Scattering over a list of links acts linearly on any formal
sum of lifts, including one with more than one extension. -/
namespace JFlat.Disk.Roots
noncomputable section
open Interface

variable {K : Type} [Field K] (r : Roots K)

theorem action_add (a : Input) (j : ℕ) (x y : ℕ → K) :
    r.action a j (x+y) = r.action a j x + r.action a j y := by
  funext i
  rw [Pi.add_apply]
  unfold action
  generalize interfaces a j = l
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    have eadd : r.summand (x+y) i e = r.summand x i e + r.summand y i e := by
      by_cases h : e.dst = i <;> simp [summand,h,mul_add]
    rw [eadd]
    ac_rfl

theorem action_congr {t : Frame} {j : ℕ} (h : check t j = true)
    {x y : ℕ → K} (e : ∀ i < t.input.colors[j]!.size, x i = y i) :
    r.action t.input j x = r.action t.input j y := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  funext i
  unfold action
  congr 1
  exact List.map_congr_left fun l hl => by
    have bound : l.src < t.input.colors[j]!.size := (h.2 l hl).1.1.1
    rw [summand,summand,e _ bound]

variable {A B : Boundary} {D : Saddle A B} {t : Frame} {j : ℕ}

/-- A census statement on the unweighted restrictions of one foam.
The additive hull and every evaluated saddle coordinate are conclusions. -/
structure MiddleData (D : Saddle A B) (t : Frame) (j : ℕ)
    (X : Inventory A) (Y : Inventory B) : Prop where
  shifts : ∀ x, Y.degree (D.glue x) = X.degree x + shift[j]!
  restricts : ∀ x i, i < t.input.colors[(j+1)%4]!.size →
    (Y.colors (D.glue x) i).Perm (across t.input j (X.colors x) i)

variable {X : Inventory A} {Y : Inventory B}

theorem MiddleData.push (data : MiddleData D t j X Y) (ok : check t j = true)
    {x d v} (h : r.Represents X t.input.colors[j]!.size x d v) :
    r.Represents Y t.input.colors[(j+1)%4]!.size
      (D.onFree x) (d + shift[j]!) (r.action t.input j v) := by
  induction h with
  | one a =>
    have u : D.onFree (A.gen a) = B.gen (D.glue a) := by
      simp [Saddle.onFree,Boundary.gen,Finsupp.linearCombination_single]
    rw [u,← data.shifts]
    apply Represents.change (.one _)
    intro i hi
    rw [← r.middle_formula]
    exact ((data.restricts a i hi).map r.contribution).sum_eq
  | add _ _ ih ik =>
    rw [map_add,r.action_add]
    exact .add ih ik
  | change _ e ih =>
    rw [← r.action_congr ok e]
    exact ih

def record (dots : List ℕ) : Option (Array ℤ × Array ℕ) → List Term
  | none => []
  | some (cs,colors) => [⟨cs[0]!,cs[1]!,cs[2]!,colors.toList.zip dots⟩]

theorem disk_sum (d : List ℕ) (m : Option (Array ℤ × Array ℕ)) :
    r.total (record d m) = r.fieldValue d m := by
  cases m with
  | none => rfl
  | some z => cases z; simp [total,record,contribution,fieldValue]

structure DiskData (t : Frame) (j : ℕ) (X : Inventory A) : Prop where
  fill : ∀ u : Word, Assembly t.input.web[j]! u.path →
    u.dots ∈ dots (u.path.countP fun z => z.r.length == 2) →
    ∃ f, X.degree f = u.deg ∧ ∀ i < t.input.colors[j]!.size,
      (X.colors f i).Perm (record u.dots (sewn u.path (t.input.colors[j]!)[i]!))

theorem DiskData.disk (data : DiskData t j X) (u : Word)
    (m : Assembly t.input.web[j]! u.path)
    (ds : u.dots ∈ dots (u.path.countP fun z => z.r.length == 2)) :
    ∃ x, r.Represents X t.input.colors[j]!.size x u.deg
      (fun i => r.fieldValue u.dots (sewn u.path (t.input.colors[j]!)[i]!)) := by
  obtain ⟨f,d,s⟩ := data.fill u m ds
  refine ⟨A.gen f,?_⟩
  rw [← d]
  apply Represents.change (.one _)
  intro i hi
  rw [← r.disk_sum]
  exact ((s i hi).map r.contribution).sum_eq

end
end JFlat.Disk.Roots
