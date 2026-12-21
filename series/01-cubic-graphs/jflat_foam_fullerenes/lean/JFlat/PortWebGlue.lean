/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortWebColor

/-! Gluing two trivalent vertices adds one uniquely determined color.
Smoothing instead identifies two pairs of labels. Sequential relabeling
also covers pairs which meet. -/
namespace JFlat.Disk.Transfer
noncomputable section

def joinPair (w : Web) (m a b c d : ℕ) : Web := w ++ [(m,a,b),(m,c,d)]

def fuse (a b e : ℕ) := if e = a ∨ e = b then min a b else e

def weld (a b c d : ℕ) : ℕ → ℕ :=
  fuse (fuse a b c) (fuse a b d) ∘ fuse a b

def relabel (w : Web) (r : ℕ → ℕ) : Web :=
  w.map fun v => (r v.1,r v.2.1,r v.2.2)

variable {w : Web} {m a b c d : ℕ} {r : ℕ → ℕ} {f g : ℕ → Fin 3}

theorem join_iff : Colored (joinPair w m a b c d) f ↔
    Colored w f ∧ triple (f m) (f a) (f b) ∧ triple (f m) (f c) (f d) := by
  simp only [joinPair,Colored,List.forall_mem_append,List.forall_mem_cons]
  simp

theorem in_join (e : ℕ) (h : e ∈ edges w) : e ∈ edges (joinPair w m a b c d) := by
  obtain ⟨v,k,l⟩ := active_iff.mp h
  exact active_iff.mpr ⟨v,List.mem_append_left _ k,l⟩

theorem join_ext (ha : a ∈ edges w) (hb : b ∈ edges w)
    (hc : c ∈ edges w) (hd : d ∈ edges w)
    (u : Colored (joinPair w m a b c d) f) (v : Colored (joinPair w m a b c d) g)
    (h : ∀ e ∈ edges w, f e = g e) : ∀ e ∈ edges (joinPair w m a b c d), f e = g e := by
  have t := (join_iff.mp u).2.1
  have s := (join_iff.mp v).2.1
  rw [h _ ha,h _ hb] at t
  have q : f m = g m := by
    unfold triple at t s
    omega
  intro e k
  obtain ⟨z,i,j⟩ := active_iff.mp k
  rcases List.mem_append.mp i with p|p
  · exact h _ (active_iff.mpr ⟨z,p,j⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl <;> simp [labels] at j
  · rcases j with rfl|rfl|rfl
    · exact q
    · exact h _ ha
    · exact h _ hb
  · rcases j with rfl|rfl|rfl
    · exact q
    · exact h _ hc
    · exact h _ hd

theorem join_lift (fresh : m ∉ edges w)
    (ha : a ∈ edges w) (hb : b ∈ edges w) (hc : c ∈ edges w) (hd : d ∈ edges w)
    (u : Colored w f) (h : ∃ k, triple k (f a) (f b) ∧ triple k (f c) (f d)) :
    ∃ g, Colored (joinPair w m a b c d) g ∧ ∀ e ∈ edges w, g e = f e := by
  obtain ⟨k,t⟩ := h
  let g := Function.update f m k
  have p (e : ℕ) (a : e ∈ edges w) : g e = f e :=
    Function.update_of_ne (show e ≠ m from fun i => fresh (i ▸ a)) _ _
  refine ⟨g,join_iff.mpr ⟨(colored_congr p).mpr u,?_⟩,p⟩
  rw [p _ ha,p _ hb,p _ hc,p _ hd,show g m = k from Function.update_self ..]
  exact t

theorem fuse_pair (a b : ℕ) : fuse a b a = fuse a b b := by simp [fuse]

theorem fuse_const (h : f a = f b) (e : ℕ) : f (fuse a b e) = f e := by
  rw [fuse]
  split
  · rename_i i
    rcases i with rfl|rfl <;> rw [min_def] <;> split <;> first | rfl | exact h | exact h.symm
  rfl

theorem weld_const (h : f a = f b) (k : f c = f d) : f ∘ weld a b c d = f := by
  funext e
  have t : f (fuse a b c) = f (fuse a b d) := by rw [fuse_const h,fuse_const h,k]
  simp only [weld,Function.comp_apply,fuse_const t,fuse_const h]

theorem weld_pair (a b c d : ℕ) (f : ℕ → Fin 3) :
    f (weld a b c d a) = f (weld a b c d b) ∧
      f (weld a b c d c) = f (weld a b c d d) :=
  ⟨congrArg (f ∘ fuse (fuse a b c) (fuse a b d)) (fuse_pair a b),
    congrArg f (fuse_pair (fuse a b c) (fuse a b d))⟩

theorem relabel_iff : Colored (relabel w r) f ↔ Colored w (f ∘ r) := by
  simp only [relabel,Colored,List.forall_mem_map,Function.comp_apply]

theorem in_relabel (r : ℕ → ℕ) (e : ℕ) (h : e ∈ edges w) :
    r e ∈ edges (relabel w r) := by
  obtain ⟨v,k,l⟩ := active_iff.mp h
  refine active_iff.mpr ⟨_,List.mem_map.mpr ⟨v,k,rfl⟩,?_⟩
  simp [labels] at l ⊢
  rcases l with rfl|rfl|rfl <;> simp

theorem relabel_ext (h : ∀ e ∈ edges w, f (r e) = g (r e)) :
    ∀ e ∈ edges (relabel w r), f e = g e := by
  intro e m
  obtain ⟨v,k,l⟩ := active_iff.mp m
  obtain ⟨v,p,rfl⟩ := List.mem_map.mp k
  obtain ⟨a,b,c⟩ := active p
  simp [labels] at l
  rcases l with rfl|rfl|rfl
  · exact h _ a
  · exact h _ b
  · exact h _ c

theorem weld_lift (u : Colored w f) (h : f a = f b ∧ f c = f d) :
    ∃ g, Colored (relabel w (weld a b c d)) g ∧
      ∀ e ∈ edges w, g (weld a b c d e) = f e := by
  have k := weld_const h.1 h.2
  exact ⟨f,relabel_iff.mpr (k.symm ▸ u),fun e _ => congrFun k e⟩

end
end JFlat.Disk.Transfer
