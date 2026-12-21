/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Topology

namespace JFlat.PL
noncomputable section
open Topology Set

abbrev Plane := ℝ × ℝ
abbrev Space := Point ℝ
def xy (p : Space) : Plane := (p.1,p.2.1)
def up (p : Space) := p.2.2
def atLevel (u : Plane) (h : ℝ) : Space := (u.1,u.2,h)

structure Surface where
  Dom : Type
  [top : TopologicalSpace Dom]
  [compact : CompactSpace Dom]
  pt : Dom → Space
  cont : Continuous pt
  inj : Function.Injective pt

attribute [instance] Surface.top Surface.compact

namespace Surface

theorem embedded (s : Surface) : IsClosedEmbedding s.pt := s.cont.isClosedEmbedding s.inj

def slice (s : Surface) (h : ℝ) : Set Plane := {u | ∃ x, s.pt x = atLevel u h}

def touches (s t : Surface) (R : s.Dom → t.Dom → Prop) :=
  ∀ x y, s.pt x = t.pt y ↔ R x y

def pairs (s t : Surface) (R : s.Dom → t.Dom → Prop) :
    s.Dom ⊕ t.Dom → s.Dom ⊕ t.Dom → Prop
  | .inl x,.inl y => x = y
  | .inr x,.inr y => x = y
  | .inl x,.inr y => R x y
  | .inr x,.inl y => R y x

variable {s t : Surface} {R : s.Dom → t.Dom → Prop}

theorem joins (h : touches s t R) (a b : s.Dom ⊕ t.Dom) :
    Sum.elim s.pt t.pt a = Sum.elim s.pt t.pt b ↔ pairs s t R a b := by
  cases a <;> cases b
  · exact s.inj.eq_iff
  · exact h _ _
  · exact eq_comm.trans (h _ _)
  · exact t.inj.eq_iff

def join (h : touches s t R) : Surface where
  Dom := Quot (pairs s t R)
  pt := sew (Sum.elim s.pt t.pt) (joins h)
  cont := (closed_sew (f:=Sum.elim s.pt t.pt)
    (continuous_sum_dom.mpr ⟨s.cont,t.cont⟩) (joins h)).continuous
  inj := (sew _ (joins h)).injective

theorem join_point (h : touches s t R) (p : Space) :
    (∃ x, (join h).pt x = p) ↔ (∃ x, s.pt x = p) ∨ (∃ y, t.pt y = p) := by
  constructor
  · rintro ⟨x,rfl⟩
    induction x using Quot.inductionOn with
    | _ z =>
      cases z with
      | inl u => exact Or.inl ⟨u,rfl⟩
      | inr v => exact Or.inr ⟨v,rfl⟩
  · rintro (⟨x,rfl⟩|⟨y,rfl⟩)
    · exact ⟨Quot.mk _ (.inl x),rfl⟩
    · exact ⟨Quot.mk _ (.inr y),rfl⟩

theorem join_slice (h : touches s t R) (z : ℝ) :
    (join h).slice z = s.slice z ∪ t.slice z := by
  ext u
  exact join_point h _

def translate (s : Surface) (h : ℝ) : Surface where
  Dom := s.Dom
  pt x := atLevel (xy (s.pt x)) (h + up (s.pt x))
  cont := by
    have := s.cont
    unfold atLevel xy up
    fun_prop
  inj := by
    intro x y e
    apply s.inj
    simp only [atLevel,xy,up,Prod.mk.injEq,add_right_inj] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

theorem translated_slice (s : Surface) (h z : ℝ) :
    (s.translate h).slice (h + z) = s.slice z := by
  ext u
  change (∃ x : s.Dom, atLevel (xy (s.pt x)) (h+up (s.pt x)) = atLevel u (h+z)) ↔
    ∃ x, s.pt x = atLevel u z
  simp [atLevel,xy,up,Prod.ext_iff]

end Surface

structure Band (lo hi : Set Plane) (h : ℝ) extends Surface where
  positive : 0 < h
  level : ∀ x, 0 ≤ up (pt x) ∧ up (pt x) ≤ h
  bottom : toSurface.slice 0 = lo
  roof : toSurface.slice h = hi

namespace Band
variable {lo mid hi : Set Plane} {h k : ℝ} (a : Band lo mid h) (b : Band mid hi k)

def interface (x : a.Dom) (y : b.Dom) :=
  up (a.pt x) = h ∧ up (b.pt y) = 0 ∧ xy (a.pt x) = xy (b.pt y)

theorem contact : a.toSurface.touches (b.toSurface.translate h) (interface a b) := by
  intro x y
  change a.pt x = atLevel (xy (b.pt y)) (h + up (b.pt y)) ↔ _
  simp only [interface,xy,atLevel,up,Prod.ext_iff]
  have ax := (a.level x).2
  have by' := (b.level y).1
  unfold up at ax by'
  constructor
  · rintro ⟨u,v,w⟩
    exact ⟨by linarith,by linarith,u,v⟩
  · rintro ⟨u,v,x',y'⟩
    exact ⟨x',y',by linarith⟩

theorem entire_join : a.toSurface.slice h = (b.toSurface.translate h).slice h := by
  have eq := Surface.translated_slice b.toSurface h 0
  rw [add_zero,b.bottom] at eq
  exact a.roof.trans eq.symm

def stack : Band lo hi (h+k) where
  toSurface := Surface.join (contact a b)
  positive := add_pos a.positive b.positive
  level := by
    intro x
    rcases (Surface.join_point (contact a b) _).mp ⟨x,rfl⟩ with ⟨u,e⟩|⟨v,e⟩
    · rw [← e]
      exact ⟨(a.level u).1,by linarith [(a.level u).2,b.positive]⟩
    · rw [← e]
      change 0 ≤ h + up (b.pt v) ∧ h + up (b.pt v) ≤ h+k
      exact ⟨add_nonneg a.positive.le (b.level v).1,by linarith [(b.level v).2]⟩
  bottom := by
    refine (Surface.join_slice (contact a b) 0).trans ?_
    rw [a.bottom]
    apply union_eq_left.mpr
    rintro u ⟨x,e⟩
    have he : h + up (b.pt x) = 0 := congrArg up e
    exact False.elim (by linarith [a.positive,(b.level x).1])
  roof := by
    refine (Surface.join_slice (contact a b) (h+k)).trans ?_
    rw [Surface.translated_slice,b.roof]
    apply union_eq_right.mpr
    rintro u ⟨x,e⟩
    have he : up (a.pt x) = h + k := congrArg up e
    exact False.elim (by linarith [b.positive,(a.level x).2])

end Band
end
end JFlat.PL
