-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Keys
namespace FiveCDC.Parallel
variable {n m w : Nat} {L : Graph.Stars (Fin n) (Fin m)} {C : Matrix (Fin m)}
def word (x : Bits (Fin m)) := serial (List.finRange m) x
theorem word_inj : Function.Injective (word (m := m)) :=
  fun _ _ e => funext fun i => serial_inj e i (List.mem_finRange _)
def Sorted (A : Lab (Fin m)) := Monotone (fun i => word (A i))
theorem Checked.sorted (a : Checked L C w) (r : Fin w) : Sorted (read C r.val) := by
  intro i j p
  have q := (a.2.2.1 i j p).bit r.isLt
  have d := (compare_spec r.isLt _ _ (by simp [slot]) _).mp q
  rw [slot,slot,serial_map,serial_map] at d
  exact d.elim (·.le) (fun t => t.1.le)

def Increasing {E : Type} (T : Port → Bits E) (f : Bits E → Nat) :=
  f (T 0) ≤ f (T 1) ∧ f (T 1) ≤ f (T 2)
theorem Sorted.inc {A : Lab (Fin m)} (q : Sorted A) (j : Ten) :
    Increasing (tri A j) word :=
  ⟨q (ordered_three _ _ _ (show (0 : Port) < 1 by decide)).le,
   q (ordered_three _ _ _ (show (1 : Port) < 2 by decide)).le⟩
theorem find_three : ∀ x y z : Col, x < y → y < z →
    ∃ j, firstThree j 0 = x ∧ firstThree j 1 = y ∧ firstThree j 2 = z := by decide +kernel

theorem extract_three {A : Lab (Fin m)} (q : Sorted A) {T : Port → Bits (Fin m)}
    (p : Increasing T word) (g : Port → Col) (h : Function.Injective g)
    (u : ∀ b, A (g b) = T b) : ∃ j, tri A j = T := by
  have a : g 0 ≠ g 1 := h.ne (by decide)
  have b : g 0 ≠ g 2 := h.ne (by decide)
  have c : g 1 ≠ g 2 := h.ne (by decide)
  have swap (x y : Port) (t : x.val < y.val) (r : g y < g x) : T x = T y := by
    apply word_inj
    have d : word (T x) ≤ word (T y) := by
      obtain ⟨l,m⟩ := p
      fin_cases x <;> fin_cases y <;> first | exact l | exact m | exact l.trans m | contradiction
    have e : word (A (g y)) ≤ word (A (g x)) := q r.le
    rw [u,u] at e
    exact le_antisymm d e
  have go (x y z : Port) (i : g x < g y) (j : g y < g z)
      (a : T x = T 0) (b : T y = T 1) (c : T z = T 2) : ∃ t, tri A t = T := by
    obtain ⟨t,l,v,w⟩ := find_three _ _ _ i j
    refine ⟨t,funext fun i => ?_⟩
    fin_cases i
    · exact (congrArg A l).trans ((u x).trans a)
    · exact (congrArg A v).trans ((u y).trans b)
    · exact (congrArg A w).trans ((u z).trans c)
  rcases lt_or_gt_of_ne a with a|a <;> rcases lt_or_gt_of_ne b with b|b <;>
    rcases lt_or_gt_of_ne c with c|c
  · exact go 0 1 2 a c rfl rfl rfl
  · have e := swap 1 2 (by decide) c
    exact go 0 2 1 b c rfl e.symm e
  · exact False.elim (b.not_ge (a.trans c).le)
  · have e := swap 0 2 (by decide) b
    have f := swap 1 2 (by decide) c
    exact go 2 0 1 b a e.symm (e.trans f.symm) f
  · have e := swap 0 1 (by decide) a
    exact go 1 0 2 a b e.symm e rfl
  · exact False.elim (c.not_ge (a.trans b).le)
  · have e := swap 0 1 (by decide) a
    have f := swap 0 2 (by decide) b
    exact go 1 2 0 c b e.symm (f.symm.trans e) f
  · have e := swap 0 2 (by decide) b
    exact go 2 1 0 c a e.symm rfl e

variable {G : Code (Fin m)}
def Under (s : State G) (T : Port → Bits (Fin m)) :=
  ∃ A : Cover G, state A = s ∧ ∀ b, A.val (front b) = T b
theorem under_tri (A : Cover G) (j : Ten) : Under (state A) (tri A.val j) := by
  have e : Same A.val (A.val ∘ shuffle j) := ⟨shuffle j,fun _ => rfl⟩
  exact ⟨⟨_,e.valid A.property⟩,state_eq.mpr e.symm,fun _ => rfl⟩
theorem under_extract (A : Cover G) (q : Sorted A.val) {T : Port → Bits (Fin m)}
    (p : Increasing T word) (h : Under (state A) T) : ∃ j, tri A.val j = T := by
  obtain ⟨B,v,u⟩ := h
  obtain ⟨σ,z⟩ := state_eq.mp v.symm
  refine extract_three q p (σ ∘ front) (σ.injective.comp ?_) (fun b => (z _).symm.trans (u b))
  exact fun _ _ e => by have v := congrArg Fin.val e; exact Fin.ext v

theorem adj_key (A B : Cover G) (s : Sorted A.val) (t : Sorted B.val)
    (h : Adj (state A) (state B)) : ∃ i j, tri A.val i = tri B.val j := by
  obtain ⟨ne,step⟩ := (adj_state _ _).mp h
  obtain ⟨a,b,x,m,σ,p⟩ := step.resolve_left ne
  obtain ⟨i,d⟩ := (show ∀ a b : Col, a ≠ b → ∃ i, ∀ k,
    firstThree i k ≠ a ∧ firstThree i k ≠ b by decide +kernel) a b m.ne
  have u (k) : B.val (σ.symm (firstThree i k)) = tri A.val i k := by
    rw [p,σ.apply_symm_apply,flip_other (d k).1 (d k).2]; rfl
  obtain ⟨j,q⟩ := extract_three t (s.inc i) (σ.symm ∘ firstThree i)
    (σ.symm.injective.comp (fun _ _ e => by
      have h := distinct_perm i _ _ e
      have v := congrArg Fin.val h
      exact Fin.ext v)) u
  exact ⟨i,j,q.symm⟩
end FiveCDC.Parallel
