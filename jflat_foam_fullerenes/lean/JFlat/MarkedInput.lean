/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Ordinary

/-! Recover the input and actual boundary cardinalities from the
successful computations. The three W4 frames share exactly one input
including every label and every sample, before any matrix operation. -/
namespace JFlat.Disk.MarkedInput
open Spherical.Fixed

theorem bindok {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b :=
  Option.bind_eq_some_iff.mp h

theorem frameok {a : Input} {w : Array Sample} {t : Frame} (h : frame a w = some t) :
    t.input = a := by
  unfold frame at h
  obtain ⟨_,_,eq⟩ := bindok h
  cases Option.some.inj eq
  rfl

theorem w_input {r s e : Frame} (h : wFrames = some (r,s,e)) :
    makeInput w4 4 = some r.input ∧ r.input = s.input ∧ r.input = e.input := by
  unfold wFrames at h
  obtain ⟨a,p,q⟩ := bindok h
  obtain ⟨w,_,u⟩ := bindok q
  obtain ⟨t,ht,v⟩ := bindok u
  obtain ⟨m,hm,x⟩ := bindok v
  obtain ⟨n,hn,k⟩ := bindok x
  cases Option.some.inj k
  exact ⟨p.trans (congrArg some (frameok ht).symm),
    (frameok ht).trans (frameok hm).symm,(frameok ht).trans (frameok hn).symm⟩

theorem c_input {t : Frame} (h : cFrame = some t) : makeInput c30 15 = some t.input := by
  unfold cFrame at h
  obtain ⟨a,p,q⟩ := bindok h
  obtain ⟨_,_,u⟩ := bindok q
  exact p.trans (congrArg some (frameok u).symm)

theorem accepted {b : Bool} {x : Unit} (h : (guard b : Option Unit) = some x) : b = true := by
  cases b
  · contradiction
  · rfl

structure Count (a : Input) (d : Quad) : Prop where
  a0 : a.colors[0]!.size = d.a
  a1 : a.colors[1]!.size = d.b
  a2 : a.colors[2]!.size = d.c
  a3 : a.colors[3]!.size = d.d

theorem count {a : Input} {d : Quad} {m n p : Bits} (h : a.ok d.arr m n p = true) :
    Count a d := by
  simp only [Input.ok,Bool.and_eq_true,beq_iff_eq] at h
  have eq := h.1.1.1
  have sz := congrArg Array.size eq
  rw [Array.size_map] at sz
  change a.colors.size = 4 at sz
  have get (i : ℕ) (hi : i < 4) : a.colors[i]!.size = d.arr[i]! := by
    have lt : i < a.colors.size := by omega
    rw [← eq,getElem!_pos a.colors i lt,getElem!_pos _ _ (by simpa using lt),Array.getElem_map]
  exact ⟨get 0 (by decide),get 1 (by decide),get 2 (by decide),get 3 (by decide)⟩

theorem c_count {t : Frame} (h : cFrame = some t) : Count t.input cDims := by
  obtain ⟨s,ok,_⟩ := c30_certificate
  unfold c30FromRotation at ok
  obtain ⟨_,_,f⟩ := bindok ok
  obtain ⟨a,ea,g⟩ := bindok f
  obtain ⟨_,v,_⟩ := bindok g
  cases Option.some.inj (ea.symm.trans (c_input h))
  exact count (accepted v)

theorem w_count {r s e : Frame} (h : wFrames = some (r,s,e)) : Count r.input wDims := by
  obtain ⟨z,ok,_⟩ := w4_certificate
  unfold w4FromRotation at ok
  obtain ⟨_,_,f⟩ := bindok ok
  obtain ⟨a,ea,g⟩ := bindok f
  obtain ⟨_,v,_⟩ := bindok g
  cases Option.some.inj (ea.symm.trans (w_input h).1)
  exact count (accepted v)

structure All (t : Frame) (d : Quad) : Prop where
  x : Rows t 0 d.a
  y : Rows t 1 d.b
  z : Rows t 2 d.c
  w : Rows t 3 d.d

theorem of_test {t : Frame} {d : Quad} (h : allRows t d = true) : All t d := by
  simp only [allRows,Bool.and_eq_true] at h
  exact ⟨rows_of_test h.1.1.1,rows_of_test h.1.1.2,rows_of_test h.1.2,rows_of_test h.2⟩

theorem c_rows {t : Frame} (h : cFrame = some t) : All t cDims := by
  have p := (Bool.and_eq_true_iff.mp sampled_replay).1
  rw [h] at p
  exact of_test p

theorem w_rows {r s e : Frame} (h : wFrames = some (r,s,e)) :
    Rows r 0 180 ∧ All s wSmall ∧ All e wDims := by
  have p := (Bool.and_eq_true_iff.mp sampled_replay).2
  rw [h] at p
  change (inFrame r 0 180 && allRows s wSmall && allRows e wDims) = true at p
  simp only [Bool.and_eq_true] at p
  exact ⟨rows_of_test p.1.1,of_test p.1.2,of_test p.2⟩

end JFlat.Disk.MarkedInput
