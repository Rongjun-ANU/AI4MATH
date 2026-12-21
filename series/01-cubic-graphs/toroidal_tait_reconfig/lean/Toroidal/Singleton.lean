import Toroidal.Lattice
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace Toroidal

private theorem span_lane {S : AddSubgroup Cell} {a b : ℤ} (cop : IsCoprime a b)
    (w : w₁ a b ∈ S) (v : w₂ a b ∈ S)
    (lane : ((1,0) : Cell) ∈ S ∨ ((0,1) : Cell) ∈ S ∨ ((1,1) : Cell) ∈ S) :
    ∀ z, z ∈ S := by
  obtain ⟨u,t,bez⟩ := cop
  have comb (p q : ℤ) : (p*a+q*b, p*(-b)+q*(a+b)) ∈ S := by
    convert S.add_mem (S.zsmul_mem w p) (S.zsmul_mem v q) using 1
    ext <;> simp [w₁,w₂]
  have basis : ((1,0) : Cell) ∈ S ∧ ((0,1) : Cell) ∈ S := by
    rcases lane with e|e|e
    · let X := (u-t)*a+u*b
      have c : (X,1) ∈ S := by
        convert comb (u-t) u using 1
        ext <;> dsimp [X] <;> linarith
      refine ⟨e, ?_⟩
      convert S.sub_mem c (S.zsmul_mem e X) using 1
      ext <;> simp
    · let Y := u*(-b)+t*(a+b)
      have c : (1,Y) ∈ S := by simpa [Y,bez] using comb u t
      refine ⟨?_,e⟩
      convert S.sub_mem c (S.zsmul_mem e Y) using 1
      ext <;> simp
    · let X := t*a+(t-u)*b
      let Y := t*(-b)+(t-u)*(a+b)
      have c : (X,Y) ∈ S := comb t (t-u)
      have diff : X-Y=1 := by dsimp [X,Y]; linarith
      have h : ((1,0) : Cell) ∈ S := by
        convert S.sub_mem c (S.zsmul_mem e Y) using 1
        ext <;> simp [diff]
      refine ⟨h, ?_⟩
      convert S.sub_mem e h using 1 <;> decide
  intro z
  convert S.add_mem (S.zsmul_mem basis.1 z.1) (S.zsmul_mem basis.2 z.2) using 1
  ext <;> simp

abbrev Vertex (X : Type*) := Bool × X
abbrev EdgeLabels (X : Type*) := X → Dir → Dir

/-- The incidence of the direction-d edge, in either orientation. False is A. -/
def Inc {a b : ℤ} (d : Dir) (v w : Vertex (TorusCell a b)) : Prop :=
  ∃ x, (v = (false,x) ∧ w = (true,x+project a b (offset d))) ∨
       (w = (false,x) ∧ v = (true,x+project a b (offset d)))

private def translationPeriods (P : Cell → Prop) : AddSubgroup Cell where
  carrier := {t | ∀ x, P (x+t) ↔ P x}
  zero_mem' := by simp
  add_mem' := by
    intro s t hs ht x
    rw [← add_assoc]; exact (ht _).trans (hs _)
  neg_mem' := by
    intro s hs x
    simpa using (hs (x + -s)).symm

/-- A predicate constant across the edges of two distinct directions is
constant everywhere. This is connectedness of each two-factor. -/
theorem bicolored_connected {a b : ℤ} (cop : IsCoprime a b) (d e : Dir) (ne : d ≠ e)
    (P : Vertex (TorusCell a b) → Prop)
    (cross : ∀ x i, i = d ∨ i = e → (P (false,x) ↔ P (true,x+project a b (offset i)))) :
    ∀ v w, P v ↔ P w := by
  let Q := fun z : Cell => P (false,project a b z)
  let S := translationPeriods Q
  have periods (t : Cell) (zero : project a b t = 0) : t ∈ S := by
    change ∀ x, P (false, project a b (x+t)) ↔ _
    intro x
    rw [map_add, zero, add_zero]
  have D : offset d - offset e ∈ S := by
    intro x
    change P (false, project a b (x+(offset d-offset e))) ↔ P (false,project a b x)
    apply (cross _ e (Or.inr rfl)).trans
    rw [map_add, map_sub, add_assoc, sub_add_cancel]
    exact (cross _ d (Or.inl rfl)).symm
  have lane : ((1,0):Cell) ∈ S ∨ ((0,1):Cell) ∈ S ∨ ((1,1):Cell) ∈ S := by
    have minus := S.neg_mem D
    cases d <;> cases e <;> simp_all [offset] <;>
      first | exact Or.inl D | exact Or.inl minus | exact Or.inr (Or.inl D) |
        exact Or.inr (Or.inl minus) | exact Or.inr (Or.inr D) | exact Or.inr (Or.inr minus)
  have all := span_lane cop (periods _ (period₁ a b)) (periods _ (period₂ a b)) lane
  have A (x : TorusCell a b) : P (false,x) ↔ P (false,0) := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (lattice a b) x
    have h := all t
    change ∀ z, Q (z+t) ↔ Q z at h
    simpa [Q] using h 0
  have AB (v : Vertex (TorusCell a b)) : P v ↔ P (false,0) := by
    obtain ⟨i,x⟩ := v
    cases i with
    | false => exact A _
    | true =>
      have hh := cross (x-project a b (offset d)) d (Or.inl rfl)
      rw [sub_add_cancel] at hh
      exact hh.symm.trans (A _)
  intro v w
  exact (AB v).trans (AB w).symm

def Component {a b : ℤ} (c : EdgeLabels (TorusCell a b)) (i j : Dir)
    (v w : Vertex (TorusCell a b)) : Prop :=
  Relation.ReflTransGen (fun s t => ∃ x d, (c x d = i ∨ c x d = j) ∧
    ((s = (false,x) ∧ t = (true,x+project a b (offset d))) ∨
     (t = (false,x) ∧ s = (true,x+project a b (offset d))))) v w

def global {X : Type*} (π : Equiv.Perm Dir) : EdgeLabels X := fun _ d => π d

theorem global_component {a b : ℤ} (cop : IsCoprime a b) (π : Equiv.Perm Dir)
    (i j : Dir) (ne : i ≠ j) (root w : Vertex (TorusCell a b)) :
    Component (global π) i j root w := by
  let P := Component (global π) i j root
  have eq := bicolored_connected cop (π.symm i) (π.symm j) (π.symm.injective.ne ne) P
  apply (eq ?_ root w).mp Relation.ReflTransGen.refl
  intro x d hd
  have col : global π x d = i ∨ global π x d = j := by rcases hd with rfl|rfl <;> simp [global]
  constructor <;> intro h <;> apply Relation.ReflTransGen.tail h
  · exact ⟨x,d,col,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨x,d,col,Or.inr ⟨rfl,rfl⟩⟩

noncomputable def switch {a b : ℤ} (c : EdgeLabels (TorusCell a b)) (i j : Dir)
    (root : Vertex (TorusCell a b)) : EdgeLabels (TorusCell a b) := by
  classical
  exact fun x d => if Component c i j root (false,x) then Equiv.swap i j (c x d) else c x d

def Kempe {a b : ℤ} (c c' : EdgeLabels (TorusCell a b)) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ root, c' = switch c i j root

theorem global_switch {a b : ℤ} (cop : IsCoprime a b) (π : Equiv.Perm Dir)
    (i j : Dir) (h : i ≠ j) (root : Vertex (TorusCell a b)) :
    switch (global π) i j root = global (Equiv.swap i j * π) := by
  funext x d
  simp [switch, global_component cop π i j h, global, Equiv.Perm.mul_apply]

theorem singleton_class {a b : ℤ} (cop : IsCoprime a b) (c : EdgeLabels (TorusCell a b)) :
    Relation.ReflTransGen Kempe (global 1) c ↔ ∃ π, c = global π := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨1,rfl⟩
    | tail _ step ih =>
      obtain ⟨π,rfl⟩ := ih
      obtain ⟨i,j,ne,root,rfl⟩ := step
      exact ⟨_,global_switch cop π i j ne root⟩
  · rintro ⟨π,rfl⟩
    induction π using Equiv.Perm.swap_induction_on with
    | one => exact .refl
    | swap_mul π i j ne ih =>
      exact ih.tail ⟨i,j,ne,(false,0),(global_switch cop π i j ne _).symm⟩

theorem class_has_six {a b : ℤ} (cop : IsCoprime a b) :
    Nat.card {c : EdgeLabels (TorusCell a b) // Relation.ReflTransGen Kempe (global 1) c} = 6 := by
  classical
  let f : Equiv.Perm Dir → {c : EdgeLabels (TorusCell a b) // Relation.ReflTransGen Kempe (global 1) c} :=
    fun π => ⟨global π,(singleton_class cop _).2 ⟨π,rfl⟩⟩
  have inj : Function.Injective f := by
    intro π σ eq; ext d; exact congrFun (congrFun (congrArg Subtype.val eq) 0) d
  have sur : Function.Surjective f := by
    intro c; obtain ⟨π,h⟩ := (singleton_class cop _).1 c.property
    exact ⟨π,Subtype.ext h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩), Nat.card_eq_fintype_card,
    Fintype.card_perm]
  decide

/-- Translations and the sublattice-swapping inversion preserve each edge direction. -/
theorem vertex_transitive (a b : ℤ) (u v : Vertex (TorusCell a b)) :
    ∃ F : Vertex (TorusCell a b) → Vertex (TorusCell a b), Function.Bijective F ∧ F u = v ∧
      ∀ d s t, Inc d s t ↔ Inc d (F s) (F t) := by
  obtain ⟨i,x⟩ := u; obtain ⟨j,y⟩ := v
  by_cases eq : i=j
  · subst j
    let F := fun p : Vertex (TorusCell a b) => (p.1,p.2+(y-x))
    refine ⟨F, ⟨?_,?_⟩, ?_, ?_⟩
    · rintro ⟨s,t⟩ ⟨s',t'⟩ h; simpa [F] using h
    · rintro ⟨s,t⟩; exact ⟨(s,t-(y-x)),by simp [F]⟩
    · simp [F]
    · intro d s t
      obtain ⟨i,s⟩ := s; obtain ⟨j,t⟩ := t
      cases i <;> cases j <;> simp [Inc,F] <;>
        rw [add_right_comm _ (y-x), add_left_inj]
  · let F := fun p : Vertex (TorusCell a b) => (!p.1,(x+y)-p.2)
    have inv : Function.Involutive F := by rintro ⟨s,t⟩; simp [F]
    refine ⟨F,inv.bijective,?_,?_⟩
    · cases i <;> cases j <;> simp_all [F]
    · intro d s t
      obtain ⟨i,s⟩ := s; obtain ⟨j,t⟩ := t
      cases i <;> cases j <;> simp [Inc,F] <;> constructor <;> intro h <;> abel_nf at * <;> grind

end Toroidal
