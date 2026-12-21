/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Sections
import JFlat.PathEuler

/-! The two-color sections of a square patch. If the transverse page
is removed, two disjoint strips remain. Otherwise one arm of each
fork survives, and the bridge joins them to a single strip. -/
namespace JFlat.PL.Forks
open Triod
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev Wide (K : Type) [Field K] [LinearOrder K] := {x : K // -2 ≤ x ∧ x ≤ 2} × Segment K

def page (i : Sheet) (p : Point K) : Prop := ∃ s h, unit s ∧ unit h ∧ square i s h = p

def arm (r u : Bool) : Sheet :=
  if r then if u then .rightTop else .rightBase else if u then .leftTop else .leftBase

def pair (x : Bool × Strip K) :=
  square (arm x.1 (decide (0 ≤ x.2.1.val))) |x.2.1.val| x.2.2.val

theorem pair_axes (x : Bool × Strip K) :
    (decide (0 < (pair x).1),(pair x).2) = (x.1,x.2.1.val,x.2.2.val) := by
  rcases x with ⟨r,⟨s,hs⟩,⟨t,ht⟩⟩
  cases r <;> by_cases h : 0 ≤ s <;>
    simp [pair,arm,square,h,abs_of_nonneg,abs_of_neg,lt_of_not_ge] <;> grind

theorem pair_injective : Function.Injective (pair (K:=K)) := by
  intro x y eq
  have h : (x.1,x.2.1.val,x.2.2.val) = (y.1,y.2.1.val,y.2.2.val) := by
    rw [← pair_axes x,eq,pair_axes y]
  obtain ⟨e,g⟩ := Prod.mk.inj h
  exact Prod.ext e (Prod.ext (Subtype.ext (Prod.mk.inj g).1) (Subtype.ext (Prod.mk.inj g).2))

theorem pair_image (p : Point K) :
    (∃ x, pair x = p) ↔ (page .leftTop p ∨ page .leftBase p) ∨
      (page .rightTop p ∨ page .rightBase p) := by
  constructor
  · rintro ⟨⟨r,⟨s,hs⟩,⟨t,ht⟩⟩,rfl⟩
    have u : unit |s| := ⟨abs_nonneg _,abs_le.mpr hs⟩
    have H : page (arm r (decide (0 ≤ s))) (pair (r,⟨s,hs⟩,⟨t,ht⟩)) :=
      ⟨_,_,u,ht,rfl⟩
    cases r <;> by_cases h : 0 ≤ s <;> simp [arm,h] at H <;> tauto
  · have up (r : Bool) (s t : K) (hs : unit s) (ht : unit t) :
        ∃ x, pair x = square (arm r true) s t :=
      ⟨(r,⟨s,by linarith [hs.1],hs.2⟩,⟨t,ht⟩),by simp [pair,hs.1,abs_of_nonneg hs.1]⟩
    have down (r : Bool) (s t : K) (hs : unit s) (ht : unit t) :
        ∃ x, pair x = square (arm r false) s t := by
      refine ⟨(r,⟨-s,by linarith [hs.2],by linarith [hs.1]⟩,⟨t,ht⟩),?_⟩
      rcases eq_or_lt_of_le hs.1 with h|h
      · subst s
        cases r <;> simp [pair,arm,square]
      · simp [pair,not_le.mpr (neg_neg_of_pos h),abs_of_nonneg hs.1]
    rintro ((⟨s,t,h,k,rfl⟩|⟨s,t,h,k,rfl⟩)|(⟨s,t,h,k,rfl⟩|⟨s,t,h,k,rfl⟩))
    · exact up false _ _ h k
    · exact down false _ _ h k
    · exact up true _ _ h k
    · exact down true _ _ h k

/-- Horizontal coordinate parametrization of the retained chain. -/
def chain (l r : Bool) (x : Wide K) : Point K :=
  let s := x.1.val
  let h := x.2.val
  if s < -1 then square (arm false l) (-1 - s) h
  else if 1 < s then square (arm true r) (s - 1) h
  else (s,0,h)

omit [IsStrictOrderedRing K] in
theorem chain_axes (l r : Bool) (x : Wide K) :
    ((chain l r x).1,(chain l r x).2.2) = (x.1.val,x.2.val) := by
  cases l <;> cases r <;> simp [chain,arm,square] <;> split_ifs <;> simp

omit [IsStrictOrderedRing K] in
theorem chain_injective (l r : Bool) : Function.Injective (chain (K:=K) l r) := by
  intro x y eq
  have h : (x.1.val,x.2.val) = (y.1.val,y.2.val) := by
    rw [← chain_axes l r x,eq,chain_axes l r y]
  exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)

theorem chain_image (l r : Bool) (p : Point K) :
    (∃ x, chain l r x = p) ↔
      page (arm false l) p ∨ page .bridge p ∨ page (arm true r) p := by
  constructor
  · rintro ⟨⟨⟨s,hs⟩,⟨t,ht⟩⟩,rfl⟩
    simp only [chain]
    split
    · left
      exact ⟨_,_,⟨by linarith,by linarith [hs.1]⟩,ht,rfl⟩
    · split
      · right; right
        exact ⟨_,_,⟨by linarith,by linarith [hs.2]⟩,ht,rfl⟩
      · right; left
        refine ⟨(s+1)/2,t,⟨by linarith,by linarith⟩,ht,?_⟩
        simp only [square,Prod.mk.injEq]
        exact ⟨by linarith,trivial⟩
  · rintro (⟨s,t,hs,ht,rfl⟩|⟨s,t,hs,ht,rfl⟩|⟨s,t,hs,ht,rfl⟩)
    · refine ⟨(⟨-1-s,by linarith [hs.2],by linarith [hs.1]⟩,⟨t,ht⟩),?_⟩
      rcases eq_or_lt_of_le hs.1 with h|h
      · subst s
        cases l <;> simp [chain,arm,square]
      · simp [chain,show -1-s < -1 by linarith]
    · refine ⟨(⟨s+s-1,by linarith [hs.1],by linarith [hs.2]⟩,⟨t,ht⟩),?_⟩
      simp [chain,square,show ¬s+s-1 < -1 by linarith [hs.1],show ¬1 < s+s-1 by linarith [hs.2]]
    · refine ⟨(⟨1+s,by linarith [hs.1],by linarith [hs.2]⟩,⟨t,ht⟩),?_⟩
      rcases eq_or_lt_of_le hs.1 with h|h
      · subst s
        cases r <;> simp [chain,arm,square]
      · simp [chain,show ¬1+s < -1 by linarith,show 1 < 1+s by linarith]

theorem chain_wall (l r : Bool) (x : Wide K) :
    wall 2 (chain l r x) ↔ x.1.val = -2 ∨ x.1.val = 2 ∨ endpt x.2.val := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := x
  cases l <;> cases r <;> simp [wall,chain,arm] <;> split_ifs <;>
    simp [square] <;> grind

theorem pair_wall (x : Bool × Strip K) :
    wall 2 (pair x) ↔ x.2.1.val = -1 ∨ x.2.1.val = 1 ∨ endpt x.2.2.val := by
  obtain ⟨r,⟨s,hs⟩,⟨t,ht⟩⟩ := x
  simp only [pair,(square_boundary _ ⟨abs_nonneg s,abs_le.mpr hs⟩ ht).2]
  cases r <;> by_cases h : 0 ≤ s <;>
    simp [arm,h,abs_of_nonneg,abs_of_neg,lt_of_not_ge] <;> grind

end JFlat.PL.Forks

namespace JFlat.Disk.Unbounded
open PL PL.Forks Cells Exhaust

variable {c : Paint} {k a e f g d : ℕ}

def retainedSquare {K : Type} [Field K] [LinearOrder K] (c : Paint) (k a e f g d : ℕ)
    (p : Point K) : Prop :=
  ((hue c a ≠ k ∧ page .leftTop p) ∨ (hue c e ≠ k ∧ page .leftBase p)) ∨
    (hue c f ≠ k ∧ page .bridge p) ∨
    ((hue c d ≠ k ∧ page .rightTop p) ∨ (hue c g ≠ k ∧ page .rightBase p))

/-- The split and joined cases, including the boundary of the parametrization
and the Euler count of the exact retained page list. -/
theorem square_section (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : k < 3) (t : Tait [(a,e,f),(d,g,f)] (hue c)) :
    if hue c f = k then
      (Tile.double a e f g d).chi c k = 2 ∧
      ∃ F : Bool × Triod.Strip K ↪ Point K,
        (∀ p, (∃ x, F x = p) ↔ retainedSquare c k a e f g d p) ∧
        ∀ x, wall 2 (F x) ↔ x.2.1.val = -1 ∨ x.2.1.val = 1 ∨ endpt x.2.2.val
    else
      (Tile.double a e f g d).chi c k = 1 ∧
      ∃ F : Wide K ↪ Point K,
        (∀ p, (∃ x, F x = p) ↔ retainedSquare c k a e f g d p) ∧
        ∀ x, wall 2 (F x) ↔ x.1.val = -2 ∨ x.1.val = 2 ∨ endpt x.2.val := by
  have u := two_kept h t (a:=a) (b:=e) (d:=f) (by simp)
  have v := two_kept h t (a:=d) (b:=g) (d:=f) (by simp)
  have n : (Tile.double a e f g d).chi c k = 2 - keep c k f := by
    change kept c k [a,e,f,g,d] - 2 + 0 = _
    simp only [kept_cons,kept_nil]
    omega
  split
  next eq =>
    refine ⟨by rw [n]; simp [keep,eq],⟨Forks.pair,pair_injective⟩,?_,pair_wall⟩
    intro p
    have q : hue c a ≠ k ∧ hue c e ≠ k ∧ hue c d ≠ k ∧ hue c g ≠ k := by
      simp [Tait] at t
      omega
    simpa [retainedSquare,eq,q.1,q.2.1,q.2.2.1,q.2.2.2] using pair_image p
  next ne =>
    let l := decide (hue c a ≠ k)
    let r := decide (hue c d ≠ k)
    refine ⟨by rw [n]; simp [keep,ne],⟨chain l r,chain_injective l r⟩,?_,chain_wall l r⟩
    intro p
    change (∃ x, chain l r x = p) ↔ _
    rw [chain_image]
    have left : hue c e = k ↔ hue c a ≠ k := by
      simp only [keep,ne,↓reduceIte] at u
      split_ifs at u <;> omega
    have right : hue c g = k ↔ hue c d ≠ k := by
      simp only [keep,ne,↓reduceIte] at v
      split_ifs at v <;> omega
    by_cases x : hue c a = k <;> by_cases y : hue c d = k <;>
      simp [l,r,arm,retainedSquare,ne,left,right,x,y]

end JFlat.Disk.Unbounded
