/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Placement

/-! Two-color sections of the middle patches. Each parametrization
comes with a proof of injectivity and a description of its full image.
The two charts of the rectangle meet at the seam. In the diamond the
four sectors meet at the barycenter of the tetrahedron. -/
namespace JFlat.PL
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Triod

abbrev Strip (K : Type) [Field K] [LinearOrder K] :=
  {x : K // -1 ≤ x ∧ x ≤ 1} × Segment K

def fold (i j : Arm) (x : Strip K) : Point K :=
  if 0 ≤ x.1.val then theta i x.1.val x.2.val else theta j (-x.1.val) x.2.val

theorem injective {i j : Arm} (ne : i ≠ j) : Function.Injective (fold (K:=K) i j) := by
  rintro ⟨⟨s,hs⟩,⟨u,hu⟩⟩ ⟨⟨t,ht⟩,⟨v,hv⟩⟩ e
  simp only [fold] at e
  split at e <;> split at e <;> rw [theta_contact] at e <;>
    simp only [Prod.mk.injEq,Subtype.mk.injEq] <;> grind

def page (i : Arm) (p : Point K) : Prop := ∃ s h : K, unit s ∧ unit h ∧ theta i s h = p

theorem image (i j : Arm) (p : Point K) :
    (∃ x, fold i j x = p) ↔ page i p ∨ page j p := by
  constructor
  · rintro ⟨⟨⟨s,hs⟩,⟨u,hu⟩⟩,rfl⟩
    by_cases h : 0 ≤ s
    · exact Or.inl ⟨s,u,⟨h,hs.2⟩,hu,by simp [fold,h]⟩
    · exact Or.inr ⟨-s,u,⟨by linarith,by linarith [hs.1]⟩,hu,by simp [fold,h]⟩
  · rintro (⟨s,u,hs,hu,rfl⟩ | ⟨s,u,hs,hu,rfl⟩)
    · exact ⟨(⟨s,by linarith [hs.1],hs.2⟩,⟨u,hu⟩),by simp [fold,hs.1]⟩
    · refine ⟨(⟨-s,by linarith [hs.2],by linarith [hs.1]⟩,⟨u,hu⟩),?_⟩
      simp only [fold]
      split
      · rw [theta_contact]
        exact ⟨rfl,Or.inr ⟨by linarith [hs.1],by linarith [hs.1]⟩⟩
      · rw [neg_neg]

end Triod

namespace Tetra

def mass (x : K × K) (i : Corner) :=
  if i = 0 then max x.1 0 else if i = 1 then max x.2 0
  else if i = 2 then max (-x.1) 0 else max (-x.2) 0

abbrev Diamond (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :=
  {x : K × K // |x.1| + |x.2| ≤ 1}

variable (σ : Equiv.Perm Corner)

def four (p : Coord K) : Prop :=
  (p (σ 0) = 0 ∨ p (σ 2) = 0) ∧ (p (σ 1) = 0 ∨ p (σ 3) = 0)

def weights (x : K × K) : Coord K := fun i => mass x (σ.symm i)

def planar (z : Coord K) : K × K := (z (σ 0) - z (σ 2),z (σ 1) - z (σ 3))

theorem split_abs (u : K) :
    max u 0 + max (-u) 0 = |u| ∧ max u 0 - max (-u) 0 = u ∧
    (max u 0 = 0 ∨ max (-u) 0 = 0) := by
  rcases le_total 0 u with h|h
  · simp [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · simp [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]

theorem total (x : K × K) : (∑ i, weights σ x i) = |x.1| + |x.2| := by
  rw [← Equiv.sum_comp σ (weights σ x)]
  simp [Corner,Fin.sum_univ_succ,weights,mass]
  linarith [(split_abs x.1).1,(split_abs x.2).1]

theorem cover (x : Diamond K) : valid (weights σ x.val) ∧ four σ (weights σ x.val) := by
  refine ⟨⟨?_,by rw [total]; exact x.property⟩,?_⟩
  · intro i
    unfold weights mass
    split_ifs <;> exact le_max_right _ _
  · simpa [four,weights,mass] using
      And.intro (split_abs x.val.1).2.2 (split_abs x.val.2).2.2

theorem plane_inverse (x : K × K) : planar σ (weights σ x) = x := by
  apply Prod.ext <;> simp [planar,weights,mass,(split_abs x.1).2.1,(split_abs x.2).2.1]

theorem part {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a = 0 ∨ b = 0) :
    max (a-b) 0 = a ∧ max (-(a-b)) 0 = b := by
  rcases h with rfl|rfl
  · simp [max_eq_right (neg_nonpos.mpr hb),max_eq_left hb]
  · simp [max_eq_right (neg_nonpos.mpr ha),max_eq_left ha]

theorem recover {p : Coord K} (v : valid p) (f : four σ p) :
    weights σ (planar σ p) = p := by
  obtain ⟨a,b⟩ := part (v.1 _) (v.1 _) f.1
  obtain ⟨c,d⟩ := part (v.1 _) (v.1 _) f.2
  rw [neg_sub] at b d
  funext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  have cut : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
    (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) j
  rcases cut with rfl|rfl|rfl|rfl <;> simp [weights,mass,planar,a,b,c,d]

def diamondMap (x : Diamond K) : Point K := xyz (cone (weights σ x.val))

theorem diamond_injective : Function.Injective (diamondMap (K:=K) σ) := by
  intro x y e
  have u := (cover σ x).1
  have v := (cover σ y).1
  have h := projection (in_tetrahedron u).2 (in_tetrahedron v).2 e
  have q (p : Coord K) : planar σ (cone p) = planar σ p := by
    simp [planar,cone]
  apply Subtype.ext
  simpa only [q,plane_inverse] using congrArg (planar σ) h

theorem diamond_range (z : Point K) :
    (∃ x, diamondMap σ x = z) ↔ ∃ p, valid p ∧ four σ p ∧ xyz (cone p) = z := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(cover σ x).1,(cover σ x).2,rfl⟩
  · rintro ⟨p,v,h,rfl⟩
    have t : |(planar σ p).1| + |(planar σ p).2| ≤ 1 := by
      rw [← total σ,recover σ v h]
      exact v.2
    exact ⟨⟨_,t⟩,by simp [diamondMap,recover σ v h]⟩

theorem boundary_diamond (x : Diamond K) :
    (∃ i, cone (weights σ x.val) i = 0) ↔ |x.val.1| + |x.val.2| = 1 := by
  have good := (cover σ x).1
  rw [← total σ]
  constructor
  · rintro ⟨i,hi⟩
    unfold cone depth at hi
    linarith [good.1 i,good.2]
  · intro h
    obtain ⟨i,e⟩ : ∃ i, weights σ x.val i = 0 := by
      rcases (cover σ x).2.1 with e|e
      · exact ⟨_,e⟩
      · exact ⟨_,e⟩
    exact ⟨i,by simp [cone,depth,e,h]⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem four_pages (p : Coord K) :
    four σ p ↔ supported {σ 0,σ 1} p ∨ supported {σ 1,σ 2} p ∨
      supported {σ 2,σ 3} p ∨ supported {σ 3,σ 0} p := by
  have pair (i j k l : Corner)
      (h : ∀ m, m ≠ i ∧ m ≠ j ↔ m = k ∨ m = l) :
      supported {σ i,σ j} p ↔ p (σ k) = 0 ∧ p (σ l) = 0 := by
    have mem (m : Corner) : σ m ∉ ({σ i,σ j} : Finset Corner) ↔ m = k ∨ m = l := by
      simpa [not_or] using h m
    constructor
    · intro v
      exact ⟨v _ ((mem k).mpr (Or.inl rfl)),v _ ((mem l).mpr (Or.inr rfl))⟩
    · intro q m
      obtain ⟨n,rfl⟩ := σ.surjective m
      intro e
      rcases (mem n).mp e with rfl|rfl
      · exact q.1
      · exact q.2
  rw [pair 0 1 2 3 (by decide),pair 1 2 3 0 (by decide),
    pair 2 3 0 1 (by decide),pair 3 0 1 2 (by decide)]
  unfold four
  grind

/-- Page colors in edge order 01, 02, 03, 12, 13, 23. -/
def retain (a b c d e f k : Fin 3) (p : Coord K) : Prop :=
  (a ≠ k ∧ supported {0,1} p) ∨ (b ≠ k ∧ supported {0,2} p) ∨
  (c ≠ k ∧ supported {0,3} p) ∨ (d ≠ k ∧ supported {1,2} p) ∨
  (e ≠ k ∧ supported {1,3} p) ∨ (f ≠ k ∧ supported {2,3} p)

abbrev tri (a b c : Fin 3) := a ≠ b ∧ b ≠ c ∧ c ≠ a

theorem opposite (a b c d e f : Fin 3) (_a0 : tri a b c) (a1 : tri a d e)
    (a2 : tri b d f) (a3 : tri c e f) : f = a ∧ e = b ∧ d = c := by
  unfold tri at *
  omega

/-- Removing any one color leaves exactly the four pages of a
diamond, in a cyclic order determined by the deleted matching. -/
theorem retained_pages (K : Type) [Field K]
    (a b c d e f k : Fin 3) (a0 : tri a b c) (a1 : tri a d e)
    (a2 : tri b d f) (a3 : tri c e f) :
    ∃ τ : Equiv.Perm Corner, ∀ p : Coord K, retain a b c d e f k p ↔ four τ p := by
  obtain ⟨fa,eb,dc⟩ := opposite a b c d e f a0 a1 a2 a3
  subst a
  subst b
  subst c
  obtain ⟨ab,bc,ca⟩ := a0
  have h : k = f ∨ k = e ∨ k = d := by omega
  rcases h with rfl|rfl|rfl
  · refine ⟨Equiv.swap 1 2,fun p => ?_⟩
    simp [retain,four_pages,Equiv.swap_apply_def,Ne.symm ab,ca,Finset.pair_comm]
    grind
  · refine ⟨Equiv.refl _,fun p => ?_⟩
    simp [retain,four_pages,ab,Ne.symm bc,Finset.pair_comm]
    grind
  · refine ⟨Equiv.swap 2 3,fun p => ?_⟩
    simp [retain,four_pages,Ne.symm ca,bc,Equiv.swap_apply_def,Finset.pair_comm]
    grind

theorem colored_diamond (a b c d e f k : Fin 3) (a0 : tri a b c) (a1 : tri a d e)
    (a2 : tri b d f) (a3 : tri c e f) :
    ∃ F : Diamond K ↪ Point K, ∀ z, (∃ x, F x = z) ↔
      ∃ p, valid p ∧ retain a b c d e f k p ∧ xyz (cone p) = z := by
  obtain ⟨τ,h⟩ := retained_pages K a b c d e f k a0 a1 a2 a3
  refine ⟨⟨diamondMap τ,diamond_injective τ⟩,fun z => ?_⟩
  simp only [h]
  exact diamond_range τ z

end Tetra

namespace Triod

theorem boundary_strip (i j : Arm) (x : Strip K) :
    wall 1 (fold i j x) ↔ x.1.val = -1 ∨ x.1.val = 1 ∨ endpt x.2.val := by
  unfold fold
  split
  next h =>
    rw [(theta_boundary i ⟨h,x.1.property.2⟩ x.2.property).2]
    have ne : x.1.val ≠ -1 := by linarith
    simp [ne]
  next h =>
    have s : unit (-x.1.val) := ⟨by linarith,by linarith [x.1.property.1]⟩
    rw [(theta_boundary j s x.2.property).2]
    have ne : x.1.val ≠ 1 := by intro e; rw [e] at h; exact h zero_le_one
    have neg : -x.1.val = 1 ↔ x.1.val = -1 := by constructor <;> intro t <;> linarith
    simp [ne,neg]

theorem colored_strip (a b c k : Fin 3) (h : Tetra.tri a b c) :
    ∃ F : Strip K ↪ Point K, ∀ z, (∃ x, F x = z) ↔
      (a ≠ k ∧ page .east z) ∨ (b ≠ k ∧ page .north z) ∨ (c ≠ k ∧ page .south z) := by
  obtain ⟨ab,bc,ca⟩ := h
  have q : k = a ∨ k = b ∨ k = c := by omega
  rcases q with rfl|rfl|rfl
  · refine ⟨⟨fold .north .south,injective (by decide)⟩,fun z => ?_⟩
    simpa [Ne.symm ab,ca] using image .north .south z
  · refine ⟨⟨fold .east .south,injective (by decide)⟩,fun z => ?_⟩
    simpa [ab,Ne.symm bc] using image .east .south z
  · refine ⟨⟨fold .east .north,injective (by decide)⟩,fun z => ?_⟩
    simpa [Ne.symm ca,bc] using image .east .north z

end Triod
end JFlat.PL
