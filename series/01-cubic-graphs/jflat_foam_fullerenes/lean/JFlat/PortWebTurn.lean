/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortWeb

/-! Cutting records the two original vertex triples after cyclic
rotation. The active edges and the Tait conditions are unchanged. -/
namespace JFlat.Disk.Transfer
noncomputable section

structure SameKeys (w z : Web) : Prop where
  edge : ∀ e, e ∈ edges w ↔ e ∈ edges z
  color : ∀ f, Colored w f ↔ Colored z f

namespace SameKeys

variable {w z : Web}

theorem refl (w : Web) : SameKeys w w := ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theorem symm (s : SameKeys w z) : SameKeys z w :=
  ⟨fun e => (s.edge e).symm,fun f => (s.color f).symm⟩

def move (s : SameKeys w z) (C : Exhaust.Coloring w) : Exhaust.Coloring z :=
  pack (ink C) ((s.color _).mp (ink_colored C))

theorem move_ink (s : SameKeys w z) (C : Exhaust.Coloring w) (e : ℕ) (h : e ∈ edges z) :
    ink (s.move C) e = ink C e := ink_pack _ _ _ h

theorem cancel (s : SameKeys w z) (C : Exhaust.Coloring w) : s.symm.move (s.move C) = C := by
  apply ink_ext
  intro e h
  rw [s.symm.move_ink _ _ h,s.move_ink _ _ ((s.edge e).mp h)]

def equiv (s : SameKeys w z) : Exhaust.Coloring w ≃ Exhaust.Coloring z :=
  ⟨s.move,s.symm.move,s.cancel,s.symm.cancel⟩

theorem equiv_ink (s : SameKeys w z) (C : Exhaust.Coloring w) (e : ℕ) (h : e ∈ edges z) :
    ink (s.equiv C) e = ink C e := s.move_ink C e h

end SameKeys

namespace CutPair

variable {w r : Web} {m a b c d : ℕ} {x y : Vertex}

def rotate (m : ℕ) (v : Vertex) :=
  if v.1 == m then v else if v.2.1 == m then turn v else turn (turn v)

theorem rotate_first (h : m ∈ labels x) : (rotate m x).1 = m := by
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at h
  simp only [rotate,beq_iff_eq,turn]
  split_ifs <;> grind

theorem rotate_labels (e m : ℕ) (x : Vertex) : e ∈ labels (rotate m x) ↔ e ∈ labels x := by
  unfold rotate
  split_ifs <;> simp [turn,labels] <;> tauto

def atTriple (f : ℕ → Fin 3) (v : Vertex) := triple (f v.1) (f v.2.1) (f v.2.2)

theorem rotate_colors (f : ℕ → Fin 3) (m : ℕ) (x : Vertex) :
    atTriple f (rotate m x) ↔ atTriple f x := by
  unfold rotate
  split_ifs <;> simp [atTriple,triple,turn] <;> grind

theorem cut_form (w : Web) (m : ℕ) :
    cut w m = match w.partition (fun v => (labels v).contains m) with
    | ([x,y],r) => some (r,(rotate m x).2.1,(rotate m x).2.2,(rotate m y).2)
    | _ => none := by
  unfold cut
  generalize w.partition _ = s
  cases s with
  | mk l r =>
    match l with
    | [] => rfl
    | [_] => rfl
    | [x,y] => rfl
    | _::_::_::_ => rfl

def Split (w r : Web) (x y : Vertex) :=
  ∀ v, v ∈ w ↔ v ∈ r ∨ v = x ∨ v = y

theorem split_of_cut (h : cut w m = some (r,a,b,c,d)) :
    ∃ x y, Split w r x y ∧ rotate m x = (m,a,b) ∧ rotate m y = (m,c,d) := by
  rw [cut_form] at h
  split at h
  · rename_i x y l k
    obtain ⟨rfl,rfl,rfl,t⟩ := (show l = r ∧ (rotate m x).2.1 = a ∧
        (rotate m x).2.2 = b ∧ (rotate m y).2 = (c,d) by
      exact ⟨congrArg Prod.fst (Option.some.inj h),
        congrArg (fun p => p.2.1) (Option.some.inj h),
        congrArg (fun p => p.2.2.1) (Option.some.inj h),
        congrArg (fun p => p.2.2.2) (Option.some.inj h)⟩)
    have mem (v : Vertex) (p : v ∈ [x,y]) : m ∈ labels v := by
      rw [List.partition_eq_filter_filter] at k
      have q : v ∈ w.filter (fun z => (labels z).contains m) := by
        rw [(Prod.mk.inj k).1]
        exact p
      exact List.contains_iff_mem.mp (List.mem_filter.mp q).2
    refine ⟨x,y,?_,Prod.ext (rotate_first (mem x (by simp))) rfl,
      Prod.ext (rotate_first (mem y (by simp))) t⟩
    intro v
    rw [List.mem_partition (p:=fun v => (labels v).contains m),k]
    simp [or_comm]
  contradiction

theorem Split.edges_iff (s : Split w r x y) (e : ℕ) :
    e ∈ edges w ↔ e ∈ edges r ∨ e ∈ labels x ∨ e ∈ labels y := by
  rw [active_iff,active_iff]
  simp only [s _,or_and_right,exists_or,exists_eq_left]

theorem Split.colored_iff (s : Split w r x y) (f : ℕ → Fin 3) :
    Colored w f ↔ Colored r f ∧ atTriple f x ∧ atTriple f y := by
  change (∀ v ∈ w, atTriple f v) ↔ (∀ v ∈ r, atTriple f v) ∧ _
  simp only [s _,or_imp,forall_and,forall_eq]

theorem same_keys (h : cut w m = some (r,a,b,c,d)) :
    SameKeys w (joinPair r m a b c d) := by
  obtain ⟨x,y,s,p,q⟩ := split_of_cut h
  have t : Split (joinPair r m a b c d) r (m,a,b) (m,c,d) := by
    intro v
    simp [joinPair]
  constructor
  · intro e
    rw [s.edges_iff,t.edges_iff,← rotate_labels e m x,← rotate_labels e m y,p,q]
  · intro f
    rw [s.colored_iff,t.colored_iff,← rotate_colors f m x,← rotate_colors f m y,p,q]

end CutPair

end
end JFlat.Disk.Transfer
