-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Symmetry

namespace FiveCDC.P
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def contains (i : Col) (v : V) := i = (pair v).1 ∨ i = (pair v).2
instance (i : Col) (v : V) : Decidable (contains i v) := by unfold contains; infer_instance

def meet (u v : V) := contains (pair u).1 v ∨ contains (pair u).2 v
instance (u v : V) : Decidable (meet u v) := by unfold meet; infer_instance

def IsAuto (f : Equiv.Perm V) := ∀ u v, meet u v ↔ meet (f u) (f v)
def Induces (σ : Equiv.Perm Col) (f : Equiv.Perm V) :=
  ∀ i v, contains i v ↔ contains (σ i) (f v)

theorem meet_iff (u v : V) : meet u v ↔ ∃ i : Col, contains i u ∧ contains i v := by
  unfold meet
  constructor
  · rintro (h|h)
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,h⟩
  · rintro ⟨i,(rfl|rfl),h⟩
    · exact .inl h
    · exact .inr h

theorem is_auto {σ : Equiv.Perm Col} {f : Equiv.Perm V} (h : Induces σ f) : IsAuto f := by
  intro u v
  rw [meet_iff,meet_iff]
  constructor
  · rintro ⟨i,a,b⟩; exact ⟨_,(h _ _).mp a,(h _ _).mp b⟩
  · rintro ⟨j,a,b⟩
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact ⟨i,(h _ _).mpr a,(h _ _).mpr b⟩

def fan (i : Col) (a b c d : V) :=
  ∀ v, contains i v ↔ v = a ∨ v = b ∨ v = c ∨ v = d
def clique (a b c d : V) :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    meet a b ∧ meet a c ∧ meet a d ∧ meet b c ∧ meet b d ∧ meet c d
instance (i : Col) (a b c d : V) : Decidable (fan i a b c d) := by unfold fan; infer_instance
instance (a b c d : V) : Decidable (clique a b c d) := by unfold clique; infer_instance

theorem max_stars : ∀ a b c d : V, clique a b c d → ∃ i, fan i a b c d := by decide +kernel
theorem fans : ∀ i : Col, ∃ a b c d, clique a b c d ∧ fan i a b c d := by decide +kernel

theorem all_aut {f : Equiv.Perm V} (h : IsAuto f) : ∃ σ, Induces σ f := by
  have step (i : Col) : ∃ j, ∀ v, contains i v ↔ contains j (f v) := by
    obtain ⟨a,b,c,d,q,ha⟩ := fans i
    have r : clique (f a) (f b) (f c) (f d) := by
      unfold clique
      simp only [f.injective.ne_iff,← h _ _]
      exact q
    obtain ⟨j,hj⟩ := max_stars _ _ _ _ r
    exact ⟨j,fun v => by rw [ha,hj]; simp⟩
  choose g hg using step
  have inj : Function.Injective g := by
    intro i j eq
    apply (show ∀ i j, (∀ v, contains i v ↔ contains j v) → i = j by decide +kernel) i j
    intro v; rw [hg i v,hg j v,eq]
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,rfl⟩),hg⟩

def ground : List V → Equiv.Perm Col
  | [] => Equiv.refl _
  | t::w => (ground w).trans (Equiv.swap (pair t).1 (pair t).2)

def vertex : List V → Equiv.Perm V
  | [] => Equiv.refl _
  | t::w => (vertex w).trans (⟨tv t,tv t,fun i => ((automorphisms t).1 i).1,
      fun i => ((automorphisms t).1 i).1⟩ : Equiv.Perm V)

theorem induced (w : List V) : Induces (ground w) (vertex w) := by
  induction w with
  | nil => exact fun _ _ => Iff.rfl
  | cons t w ih =>
    exact fun i u => (ih i u).trans (((automorphisms t).1 (vertex w u)).2 (ground w i))

theorem generate (σ : Equiv.Perm Col) : ∃ w, ground w = σ := by
  have extend (n : ℕ) (h : n ≤ 5) : ∃ w, ∀ i : Col, i.val < n → ground w i = σ i := by
    induction n with
    | zero => exact ⟨[],by intro i hi; omega⟩
    | succ n ih =>
      obtain ⟨w,H⟩ := ih (by omega)
      let x : Col := ⟨n,by omega⟩
      by_cases q : ground w x = σ x
      · refine ⟨w,fun i hi => ?_⟩
        by_cases b : i = x
        · exact b.symm ▸ q
        exact H i (by have ne : i.val ≠ n := fun q => b (Fin.ext q); omega)
      obtain ⟨t,m⟩ := (show ∀ a b : Col, a ≠ b → ∃ t, ∀ i, perm t i = Equiv.swap a b i
        by decide +kernel) _ _ q
      refine ⟨t::w,fun i hi => ?_⟩
      change perm t (ground w i) = σ i
      rw [m]
      by_cases b : i = x
      · rw [b,Equiv.swap_apply_left]
      have r := H i (by have ne : i.val ≠ n := fun q => b (Fin.ext q); omega)
      rw [Equiv.swap_apply_of_ne_of_ne ((ground w).injective.ne b)
        (show ground w i ≠ σ x by rw [r]; exact σ.injective.ne b)]
      exact r
  obtain ⟨w,h⟩ := extend 5 le_rfl
  exact ⟨w,Equiv.ext fun i => h i i.isLt⟩

theorem same_vertex {σ : Equiv.Perm Col} {f g : Equiv.Perm V}
    (a : Induces σ f) (b : Induces σ g) : f = g := by
  apply Equiv.ext
  intro u
  apply (show ∀ v w, (∀ i, contains i v ↔ contains i w) → v = w by decide +kernel)
  intro i
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact (a j u).symm.trans (b j u)

theorem all_words {f : Equiv.Perm V} (h : IsAuto f) :
    ∃ w, vertex w = f ∧ ∀ x, Same (word w (rep x))
      (rep (if w.length % 2 = 0 then x.1 else !x.1,node w x.2)) := by
  obtain ⟨σ,q⟩ := all_aut h
  obtain ⟨w,rfl⟩ := generate σ
  exact ⟨w,same_vertex (induced w) q,component_parity w⟩

noncomputable def autEquiv : Equiv.Perm Col ≃ {f : Equiv.Perm V // IsAuto f} := by
  classical
  let f (σ : Equiv.Perm Col) := vertex (generate σ).choose
  have hf (σ) : Induces σ (f σ) := by
    have h := induced (generate σ).choose
    rw [(generate σ).choose_spec] at h; exact h
  let F (σ) : {g : Equiv.Perm V // IsAuto g} := ⟨f σ,is_auto (hf σ)⟩
  apply Equiv.ofBijective F
  constructor
  · intro σ τ e
    have q : f σ = f τ := congrArg Subtype.val e
    apply Equiv.ext
    intro i
    apply (show ∀ i j, (∀ v, contains i v ↔ contains j v) → i = j by decide +kernel)
    intro v
    obtain ⟨u,rfl⟩ := (f τ).surjective v
    rw [← hf τ i u,← q,← hf σ i u]
  · intro g
    obtain ⟨σ,k⟩ := all_aut g.property
    exact ⟨σ,Subtype.ext (same_vertex (hf σ) k)⟩

open scoped Classical in
theorem automorphism_count : Fintype.card {f : Equiv.Perm V // IsAuto f} = 120 := by
  rw [← Fintype.card_congr autEquiv,Fintype.card_perm,Fintype.card_fin]
  rfl

end FiveCDC.P
