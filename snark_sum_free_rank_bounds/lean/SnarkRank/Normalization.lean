import SnarkRank.Fibres
import SnarkRank.Domain
/-! Section 2. A coordinate-free proof of the normalized search.
The most recently considered column is the head of the list. The
labels in a quotient are the binary coefficients on the greedy pivots.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Census
open Domain
variable {m : Nat} {K : V m → Prop}
set_option maxHeartbeats 2000000

private theorem rightZero (x : V m) : x ^^^ 0 = x := by simp
private theorem leftZero (x : V m) : 0 ^^^ x = x := by simp
private theorem fourX (x y z w : V m) :
    x ^^^ y ^^^ (z ^^^ w) = x ^^^ z ^^^ (y ^^^ w) := by ac_rfl
private theorem cancelX (x y z : V m) :
    x ^^^ y ^^^ (x ^^^ z) = y ^^^ z := by
  rw [fourX,BitVec.xor_self,BitVec.zero_xor]

theorem inSpan (x v : V m) (bs : List (V m)) :
    x ∈ span (v::bs) ↔ x ∈ span bs ∨ ∃ y ∈ span bs, v ^^^ y = x := by
  simp only [span,List.mem_append,List.mem_map,BitVec.xor_comm v]

theorem zeroSpan (bs : List (V m)) : 0 ∈ span bs := by
  induction bs with
  | nil => simp [span]
  | cons v bs ih => exact (inSpan _ _ _).mpr (.inl ih)

/-- In a dependent branch the newly admitted vectors are precisely
v + t + K_old. This identity holds for every choice of representative t. -/
theorem coset (sub : Subspace K) {bs : List (V m)} {v t}
    (ht : t ∈ span bs) (dep : K (v ^^^ t)) (x) :
    (x ∈ span (v::bs) ∧ K x) ↔
      (x ∈ span bs ∧ K x) ∨ ∃ k ∈ span bs, K k ∧ (v ^^^ t) ^^^ k = x := by
  rw [inSpan]
  constructor
  · rintro ⟨hx,hk⟩
    rcases hx with hx|⟨y,hy,rfl⟩
    · exact .inl ⟨hx,hk⟩
    · refine .inr ⟨t ^^^ y,closed bs ht hy,?_,?_⟩
      · rw [← cancelX v t y]; exact sub.2 _ _ dep hk
      · rw [BitVec.xor_assoc,← BitVec.xor_assoc t,BitVec.xor_self,BitVec.zero_xor]
  · rintro (⟨hx,hk⟩|⟨k,hk,h,rfl⟩)
    · exact ⟨.inl hx,hk⟩
    · exact ⟨.inr ⟨_,closed bs ht hk,(BitVec.xor_assoc _ _ _).symm⟩,sub.2 _ _ dep h⟩

theorem independent {bs : List (V m)} {v}
    (fresh : ¬∃ t ∈ span bs, K (v ^^^ t)) (x) :
    (x ∈ span (v::bs) ∧ K x) ↔ (x ∈ span bs ∧ K x) := by
  rw [inSpan]
  constructor
  · rintro ⟨hx,hk⟩
    rcases hx with hx|⟨t,ht,rfl⟩
    · exact ⟨hx,hk⟩
    · exact (fresh ⟨t,ht,hk⟩).elim
  · exact fun h => ⟨.inl h.1,h.2⟩

open Classical in
noncomputable def pivots (K : V m → Prop) : List (V m) → List (V m)
  | [] => []
  | v::bs =>
    if ∃ t ∈ span bs, K (v ^^^ t) then pivots K bs else v :: pivots K bs

def decode : (ps : List (V m)) → BitVec ps.length → V m
  | [], _ => 0
  | v::ps, b => (if b.msb then v else 0) ^^^ decode ps (b.setWidth ps.length)

theorem decode_add (ps : List (V m)) (x y : BitVec ps.length) :
    decode ps (x ^^^ y) = decode ps x ^^^ decode ps y := by
  induction ps with
  | nil => simp [decode]
  | cons v ps ih =>
    simp only [decode,BitVec.msb_xor,BitVec.setWidth_xor,ih]
    rw [fourX (if x.msb then v else 0) _ (if y.msb then v else 0)]
    cases x.msb <;> cases y.msb <;> simp

theorem decode_zero (ps : List (V m)) : decode ps 0 = 0 := by
  have e := decode_add ps 0 0
  simpa using e

private theorem smallBit (b : BitVec (n+1)) (h : b.msb = false)
    (lo : b.setWidth n = 0) : b = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases jl : j < n
  · have t := congrArg (fun a : BitVec n => a.getLsbD j) lo
    simpa [jl] using t
  · have e : j = n := by omega
    subst j
    simpa [BitVec.msb_eq_getLsbD_last] using h

/-- The representative list is complete, lies in the span, and has
trivial intersection with the kernel on nonzero labels. -/
structure Transversal (K : V m → Prop) (bs ps : List (V m)) : Prop where
  mem : ∀ b, decode ps b ∈ span bs
  sep : ∀ b, K (decode ps b) → b = 0
  covers : ∀ x ∈ span bs, ∃ b, K (x ^^^ decode ps b)

theorem greedy (sub : Subspace K) (bs : List (V m)) :
    Transversal K bs (pivots K bs) := by
  classical
  induction bs with
  | nil =>
    simp only [pivots]
    exact ⟨fun _ => zeroSpan _,fun b _ => BitVec.eq_of_getLsbD_eq (by simp),
      by intro x hx; simp [span] at hx; subst x; exact ⟨0,by simpa [decode] using sub.1⟩⟩
  | cons v bs ih =>
    rw [pivots]
    split
    · rename_i dep
      obtain ⟨t,ht,hk⟩ := dep
      refine ⟨fun b => (inSpan _ _ _).mpr (.inl (ih.mem b)),ih.sep,?_⟩
      intro x hx
      rcases (inSpan _ _ _).mp hx with hx|⟨y,hy,rfl⟩
      · exact ih.covers _ hx
      obtain ⟨b,hb⟩ := ih.covers _ (closed bs ht hy)
      refine ⟨b,?_⟩
      have e := sub.2 _ _ hk hb
      rw [BitVec.xor_assoc t y,← BitVec.xor_assoc,BitVec.xor_assoc v t t,
        BitVec.xor_self,BitVec.xor_zero] at e
      rw [BitVec.xor_assoc]; exact e
    · rename_i fresh
      constructor
      · intro b
        rw [inSpan,decode]
        split
        · exact .inr ⟨_,ih.mem _,rfl⟩
        · rw [leftZero]; exact .inl (ih.mem _)
      · intro b hb
        rw [decode] at hb
        split at hb
        · exact (fresh ⟨_,ih.mem _,hb⟩).elim
        · rename_i h
          rw [leftZero] at hb
          exact smallBit b (by simpa using h) (ih.sep _ hb)
      · intro x hx
        rcases (inSpan _ _ _).mp hx with hx|⟨y,hy,rfl⟩
        · obtain ⟨b,hb⟩ := ih.covers x hx
          exact ⟨BitVec.cons false b,by simpa [decode] using hb⟩
        · obtain ⟨b,hb⟩ := ih.covers y hy
          exact ⟨BitVec.cons true b,by simpa [decode,cancelX] using hb⟩

theorem labelsUnique (sub : Subspace K) {bs ps : List (V m)} (t : Transversal K bs ps)
    {x a b} (ha : K (x ^^^ decode ps a)) (hb : K (x ^^^ decode ps b)) : a = b := by
  apply BitVec.xor_eq_zero_iff.mp
  apply t.sep
  rw [decode_add,← cancelX x]
  exact sub.2 _ _ ha hb

/-- The canonical quotient on the factor span. Each independent pivot
is sent to its own coordinate and all labels occur. -/
def Normalized (K : V m → Prop) (bs ps : List (V m)) (f : V m → BitVec ps.length) :=
  (∀ a b, a ∈ span bs → b ∈ span bs → f (a ^^^ b) = f a ^^^ f b) ∧
  (∀ a ∈ span bs, f a = 0 ↔ K a) ∧ (∀ b, f (decode ps b) = b)

theorem canonical (sub : Subspace K) (bs : List (V m)) :
    ∃ f, Normalized K bs (pivots K bs) f ∧
      ∀ g, Normalized K bs (pivots K bs) g → ∀ x ∈ span bs, f x = g x := by
  classical
  let ps := pivots K bs
  have t : Transversal K bs ps := greedy sub bs
  let f := fun x => if h : x ∈ span bs then Classical.choose (t.covers x h) else 0
  have spec (x) (hx : x ∈ span bs) : K (x ^^^ decode ps (f x)) := by
    unfold f
    rw [dite_eq_left hx]
    exact Classical.choose_spec (t.covers x hx)
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · intro a b ha hb
    apply labelsUnique sub t (spec _ (closed bs ha hb))
    rw [decode_add,fourX]
    exact sub.2 _ _ (spec _ ha) (spec _ hb)
  · intro x hx
    constructor
    · intro e
      have h := spec x hx
      rw [e,decode_zero,rightZero] at h
      exact h
    · intro h
      exact labelsUnique sub t (spec x hx) (by rw [decode_zero,rightZero]; exact h)
  · intro b
    exact labelsUnique sub t (spec _ (t.mem b)) (by rw [BitVec.xor_self]; exact sub.1)
  · intro g hg x hx
    have e := (hg.2.1 _ (closed bs hx (t.mem (f x)))).mpr (spec x hx)
    rw [hg.1 _ _ hx (t.mem (f x)),hg.2.2] at e
    exact (BitVec.xor_eq_zero_iff.mp e).symm
end SnarkRank.Census
