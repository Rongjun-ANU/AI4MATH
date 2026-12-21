/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Supports
import JFlat.FaceDegree
import JFlat.Stack

/-! Arbitrary finite reduction paths. The checked enumerator uses a fixed
array of labels. Here the labels are natural numbers, with no array bound
and no fuel. Pairs identify stubs even when two occurrences have the same
label. A terminal splice can have any permitted shape. -/
namespace JFlat.Disk.Unbounded
open Exhaust Cells

abbrev Pairs := List (ℕ × ℕ)
def EqualOn (f : ℕ → ℕ) (l : Pairs) : Prop := ∀ e ∈ l, f e.1 = f e.2

/-- A representative for each strand after splicing. Coalescing a pair
acts on whole classes of the earlier pairs. -/
def rep : Pairs → ℕ → ℕ
  | [], x => x
  | (a,b)::l, x => if rep l x = rep l b then rep l a else rep l x

variable {f : ℕ → ℕ} {l : Pairs} {e : ℕ}

theorem rep_equal (l : Pairs) : EqualOn (rep l) l := by
  induction l with
  | nil => simp [EqualOn]
  | cons a l ih =>
    obtain ⟨i,j⟩ := a
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · simp [rep]
    · simp only [rep,ih p h]

theorem rep_color (h : EqualOn f l) (x : ℕ) : f (rep l x) = f x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,j⟩ := a
    have ij : f i = f j := h (i,j) (by simp)
    have k := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    rw [rep]
    split
    next he => exact (k i).trans (ij.trans ((k j).symm.trans ((congrArg f he.symm).trans (k x))))
    next => exact k _

/-- Two labels coalesce precisely when no consistent labelling can
distinguish them. In particular fresh labels are never invented. -/
theorem rep_iff (l : Pairs) (x y : ℕ) :
    rep l x = rep l y ↔ ∀ f, EqualOn f l → f x = f y := by
  exact ⟨fun h _ k => (rep_color k x).symm.trans ((congrArg _ h).trans (rep_color k y)),
    fun h => h _ (rep_equal l)⟩

theorem rep_mem {s : List ℕ} (h : ∀ p ∈ l, p.1 ∈ s) (hx : e ∈ s) :
    rep l e ∈ s := by
  induction l generalizing e with
  | nil => exact hx
  | cons a l ih =>
    obtain ⟨i,j⟩ := a
    have k {x : ℕ} := @ih x (fun p hp => h p (List.mem_cons_of_mem _ hp))
    rw [rep]
    split
    · exact k (h (i,j) (by simp))
    · exact k hx

/-- Only exterior strands survive in the lower web. The transverse
square join belongs to the foam, never to this list. -/
def strands (z : Patch) : Pairs :=
  match z.r, z.x with
  | [_], [a,b,c,d] | [_,_,_,_], [a,b,c,d] => [(a,b),(c,d)]
  | [_,_], [a,b] => [(a,b)]
  | _, _ => []

def hub (z : Patch) : Web :=
  match z.r, z.x with
  | [_,_,_], [a,b,c] => [(a,b,c)]
  | _,_ => []

def spliceAll (z : Patch) (rest : Web) : Web × List ℕ :=
  let m := rep (strands z)
  let lower := (rest ++ hub z).map (fun v => (m v.1,m v.2.1,m v.2.2))
  let circles := ((strands z).map fun p => m p.1).eraseDups.filter fun x =>
    !(edges lower).contains x
  (lower,circles)

/-- Split off the actual cyclic sectors. The exterior may be empty.
Connectedness and sphericity are unnecessary for the local algebra. -/
structure Step (w : Web) (z : Patch) (v : Web) (loose : List ℕ) : Prop where
  rim : z.r.Nodup
  apart : ∀ x ∈ z.x, x ∉ z.r
  cut : ∃ vs used rest, sectors z = some vs ∧ w.Perm (used ++ rest) ∧
    Occurrences vs used ∧ (∀ u ∈ rest, ∀ e ∈ labels u, e ∉ z.r) ∧
    spliceAll z rest = (v,loose)

/-- Exactly one last circle. A zip occurs just at the first step
when the outer index is true. Zero is reserved for no terminal cap. -/
inductive Complete : Web → Bool → Path → Prop
  | fill {w z b} (zip : (z.r.length == 1) = b) (nz : z.cap ≠ 0)
      (last : Step w z [] [z.cap]) : Complete w b [z]
  | add {w v z b p} (zip : (z.r.length == 1) = b) (nc : z.cap = 0)
      (step : Step w z v []) (tail : Complete v false p) : Complete w b (z::p)

variable {w v vs used : Web} {z : Patch} {loose : List ℕ} {b : Bool} {p : Path}

theorem edge_iff : e ∈ edges w ↔ ∃ u ∈ w, e ∈ labels u := by
  simp only [edges,List.mem_mergeSort,List.mem_eraseDups,List.mem_flatMap]

theorem occ_edges (o : Occurrences vs used) : edges vs ⊆ edges used := by
  induction o with
  | empty => exact fun _ h => h
  | @next x y xs ys order _ ih =>
    intro e he
    obtain ⟨u,hu,hi⟩ := edge_iff.mp he
    rcases List.mem_cons.mp hu with rfl|h
    · refine edge_iff.mpr ⟨y,List.mem_cons_self ..,?_⟩
      rcases order with rfl|rfl|rfl <;> simp [turn,labels] at hi ⊢ <;> grind
    · obtain ⟨t,ht,k⟩ := edge_iff.mp (ih (edge_iff.mpr ⟨u,h,hi⟩))
      exact edge_iff.mpr ⟨t,List.mem_cons_of_mem _ ht,k⟩

theorem occ_tait (o : Occurrences vs used) (t : Tait used f) : Tait vs f := by
  induction o with
  | empty => simp [Tait]
  | @next x y xs ys order _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl|h
    · have k := t y (List.mem_cons_self ..)
      rcases order with rfl|rfl|rfl <;> simp only [turn] at * <;> grind
    · exact ih (fun a ha => t a (List.mem_cons_of_mem _ ha)) u h

theorem sector_edges (s : sectors z = some vs) : z.r ++ z.x ⊆ edges vs := by
  intro e he
  unfold sectors at s
  split at s <;> simp_all [edge_iff,labels] <;> grind

theorem shape (s : sectors z = some vs) :
    (∃ q, model z = some q) ∧
    (∀ d ∈ joins z, d.1 ∈ z.r ++ z.x ∧ d.2 ∈ z.r ++ z.x) ∧
    (∀ d ∈ strands z, d ∈ joins z) ∧ edges (hub z) ⊆ z.x := by
  unfold sectors at s
  split at s <;> simp_all [model,joins,strands,hub,List.subset_def,edge_iff,labels]

theorem lower_mem {rest : Web} (s : sectors z = some vs)
    (r : edges rest ⊆ edges w) (u : z.r ++ z.x ⊆ edges w)
    (eq : spliceAll z rest = (v,loose)) : edges v ++ loose ⊆ edges w := by
  obtain ⟨_,j,d,a⟩ := shape s
  have k (p) (hp : p ∈ strands z) := u (j p (d p hp)).1
  cases eq.symm
  intro e he
  rcases List.mem_append.mp he with h|h
  · obtain ⟨x,hx,m⟩ := edge_iff.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have included : ∀ i ∈ labels y, i ∈ edges w := by
      intro i hi
      rcases List.mem_append.mp hy with t|t
      · exact r (edge_iff.mpr ⟨y,t,hi⟩)
      · exact u (List.mem_append_right _ (a (edge_iff.mpr ⟨y,t,hi⟩)))
    simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> exact rep_mem k (included _ (by simp [labels]))
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp (List.mem_filter.mp h).1)
    exact rep_mem k (k x hx)

theorem Step.labels (a : Step w z v loose) :
    (z.r ++ z.x) ⊆ edges w ∧ edges v ++ loose ⊆ edges w ∧
    (∃ q, model z = some q) ∧ (∀ d ∈ joins z, d.1 ∈ edges w ∧ d.2 ∈ edges w) := by
  obtain ⟨vs,used,r,s,perm,o,_,eq⟩ := a.cut
  have u : z.r ++ z.x ⊆ edges w := by
    intro e he
    obtain ⟨x,hx,k⟩ := edge_iff.mp (occ_edges o (sector_edges s he))
    exact edge_iff.mpr ⟨x,perm.mem_iff.mpr (List.mem_append_left _ hx),k⟩
  have k : edges r ⊆ edges w := by
    intro e he
    obtain ⟨x,hx,hi⟩ := edge_iff.mp he
    exact edge_iff.mpr ⟨x,perm.mem_iff.mpr (List.mem_append_right _ hx),hi⟩
  obtain ⟨m,j,_⟩ := shape s
  exact ⟨u,lower_mem s k u eq,m,fun d h => ⟨u (j d h).1,u (j d h).2⟩⟩

theorem Complete.labels (a : Complete w b p) :
    Active w p ∧ (∀ z ∈ p, z.r ++ z.x ++ capLabels z ⊆ edges w) ∧
      p.countP (fun z => z.cap != 0) = 1 := by
  induction a with
  | @fill w z b _ nz last =>
    obtain ⟨u,d,_,j⟩ := last.labels
    refine ⟨by simpa [Active] using j,?_,by simp [nz]⟩
    intro y hy i hi
    cases List.mem_singleton.mp hy
    rcases List.mem_append.mp hi with h|h
    · exact u h
    · exact d (List.mem_append_right _ (by simpa [capLabels,nz] using h))
  | @add w v z b p _ nc st _ ih =>
    obtain ⟨u,d,_,j⟩ := st.labels
    have down : edges v ⊆ edges w := fun _ h => d (List.mem_append_left _ h)
    refine ⟨?_,?_,by simp [nc,ih.2.2]⟩
    · intro y hy
      rcases List.mem_append.mp (List.flatMap_cons ▸ hy : y ∈ joins z ++ p.flatMap joins) with h|h
      · exact j y h
      · exact ⟨down (ih.1 y h).1,down (ih.1 y h).2⟩
    · intro y hy i hi
      rcases List.mem_cons.mp hy with rfl|h
      · exact u (by simpa [capLabels,nc] using hi)
      · exact down (ih.2.1 y h hi)

end JFlat.Disk.Unbounded
