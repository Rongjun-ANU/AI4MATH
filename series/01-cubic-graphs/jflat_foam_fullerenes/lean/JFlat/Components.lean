/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Walls

/-! Certify a connected-component labelling of polygon sheets. The
forest algorithm supplies paths in the actual gluing graph. Checking
the labels on all graph edges rules out a missed identification. -/
namespace JFlat.Disk.Spherical

abbrev Forest := Array Nat

def follow (a : Forest) : Nat → Nat → Nat
  | 0,i => i
  | n+1,i =>
    let j := a.getD i i
    if i == j then i else follow a n j

def root (a : Forest) (i : Nat) := follow a a.size i

def unite (a : Forest) (e : Pair) : Forest :=
  let i := root a e.1
  let j := root a e.2
  if h : max i j < a.size then a.set (max i j) (min i j) h else a

def forest (n : Nat) (es : List Pair) : Forest := es.foldl unite (Array.range n)

variable {X : Type} (f : Nat → X)

def Sound (a : Forest) := ∀ i, f (a.getD i i) = f i

theorem initial (n : Nat) : Sound f (Array.range n) := by
  intro i
  by_cases h : i < n
  · simp [Array.getD,h]
  · simp [Array.getD,h]

theorem follow_eq {a : Forest} (ha : Sound f a) (n i : Nat) : f (follow a n i) = f i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [follow]
    split
    · rfl
    · exact (ih _).trans (ha i)

theorem set_eq {a : Forest} (ha : Sound f a) {x y : Nat} (hx : x < a.size)
    (e : f y = f x) : Sound f (a.set x y hx) := by
  intro i
  by_cases hi : i < a.size
  · have k := ha i
    by_cases eq : x = i
    · subst i
      simp [Array.getD,hx,e]
    · simpa [Array.getD,hi,Array.getElem_set,eq,Ne.symm eq] using k
  · simp [Array.getD,hi]

theorem merge_eq {a : Forest} (ha : Sound f a) {e : Pair} (he : f e.1 = f e.2) :
    Sound f (unite a e) := by
  have h : f (root a e.1) = f (root a e.2) :=
    (follow_eq f ha _ _).trans (he.trans (follow_eq f ha _ _).symm)
  simp only [unite]
  split
  · apply set_eq f ha
    rcases Nat.le_total (root a e.1) (root a e.2) with l|l
    · rw [Nat.min_eq_left l,Nat.max_eq_right l,h]
    · rw [Nat.min_eq_right l,Nat.max_eq_left l,h]
  · exact ha

theorem forest_eq {es : List Pair} (hf : ∀ e ∈ es, f e.1 = f e.2) (n i : Nat) :
    f (root (forest n es) i) = f i := by
  suffices h : ∀ a, Sound f a → Sound f (es.foldl unite a) from
    follow_eq f (h _ (initial f n)) _ _
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih =>
    intro a ha
    exact ih (fun p hp => hf p (List.mem_cons_of_mem _ hp)) _ (merge_eq f ha (hf e (by simp)))

structure Graph where
  nodes : List Nat
  bonds : List Pair
  bound : Nat

namespace Graph
def Site (g : Graph) := {i // i ∈ g.nodes}
def related (g : Graph) (x y : g.Site) := (x.val,y.val) ∈ g.bonds
abbrev Component (g : Graph) := Quot g.related
def name (g : Graph) : Nat → Nat := root (forest g.bound g.bonds)

def valid (g : Graph) : Bool :=
  let a := forest g.bound g.bonds
  let inside := g.nodes.foldl (fun t i => t.setIfInBounds i true) (Array.replicate g.bound false)
  g.nodes.all (· < g.bound) && g.bonds.all fun e =>
    inside.getD e.1 false && inside.getD e.2 false && root a e.1 == root a e.2

def certified (g : Graph) : Prop :=
  ∀ e ∈ g.bonds, e.1 ∈ g.nodes ∧ e.2 ∈ g.nodes ∧ g.name e.1 = g.name e.2

theorem flag (ns : List Nat) (a : Array Bool) (i : Nat)
    (h : (ns.foldl (fun t j => t.setIfInBounds j true) a).getD i false = true) :
    i ∈ ns ∨ a.getD i false = true := by
  induction ns generalizing a with
  | nil => exact Or.inr h
  | cons j ns ih =>
    rcases ih (a.setIfInBounds j true) h with u|u
    · exact Or.inl (List.mem_cons_of_mem j u)
    by_cases eq : i = j
    · simp [eq]
    · right
      by_cases c : j < a.size <;> by_cases b : i < a.size <;>
        simp [Array.getD,Array.setIfInBounds,b,c,Ne.symm eq] at u ⊢ <;> exact u

theorem sound {g : Graph} (h : g.valid = true) : g.certified := by
  intro e he
  have t := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e he
  simp only [Bool.and_eq_true,beq_iff_eq] at t
  refine ⟨(flag g.nodes _ _ t.1.1).resolve_right ?_,(flag g.nodes _ _ t.1.2).resolve_right ?_,t.2⟩
  all_goals simp [Array.getD]

theorem connected {g : Graph} (h : g.certified) {x y : g.Site}
    (eq : g.name x.val = g.name y.val) : Quot.mk g.related x = Quot.mk g.related y := by
  let f : Nat → g.Component := fun i => if a : i ∈ g.nodes then Quot.mk _ ⟨i,a⟩ else Quot.mk _ x
  have get (z : g.Site) : f z.val = Quot.mk _ z := by unfold f; rw [dite_eq_left z.property]; rfl
  have keep (e : Pair) (he : e ∈ g.bonds) : f e.1 = f e.2 := by
    obtain ⟨a,b,_⟩ := h e he
    unfold f
    rw [dite_eq_left a,dite_eq_left b]
    exact Quot.sound he
  have k (i : Nat) : f (g.name i) = f i := forest_eq f keep _ _
  rw [← get,← get,← k x.val,eq,k]

theorem constant {g : Graph} (h : g.certified) (x y : g.Site) (e : g.related x y) :
    g.name x.val = g.name y.val := (h _ e).2.2

end Graph
end JFlat.Disk.Spherical
