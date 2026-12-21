/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.GridSound

namespace JFlat.Disk.Spherical.Radial
deriving instance ReflBEq, LawfulBEq for Block
variable {b e : Block} {ts : Web} {d : Grid} {s : Soup}

theorem sublist_sorted {a c : List Nat} (ha : a.Pairwise (· < ·)) (hc : c.Pairwise (· < ·))
    (h : ∀ i ∈ a, i ∈ c) : a.Sublist c := by
  induction c generalizing a with
  | nil =>
    cases a with
    | nil => exact .slnil
    | cons x xs => exact absurd (h x (by simp)) (by simp)
  | cons x xs ih =>
    cases a with
    | nil => exact List.nil_sublist _
    | cons y ys =>
      have l := List.pairwise_cons.mp ha
      have r := List.pairwise_cons.mp hc
      by_cases eq : x = y
      · subst y
        refine .cons_cons _ (ih l.2 r.2 ?_)
        intro i hi
        exact (List.mem_cons.mp (h i (List.mem_cons_of_mem _ hi))).resolve_left
          (Nat.ne_of_gt (l.1 i hi))
      · have le := r.1 y ((List.mem_cons.mp (h y (by simp))).resolve_left (Ne.symm eq))
        refine .cons _ (ih ha r.2 ?_)
        intro i hi
        refine (List.mem_cons.mp (h i hi)).resolve_left ?_
        rintro rfl
        exact (List.mem_cons.mp hi).elim eq (fun u => Nat.lt_asymm le (l.1 i u))

theorem subfaces {a c : List Nat} (h : a.Sublist c) : a ∈ subs c := by
  induction h with
  | slnil => simp [subs]
  | cons i _ ih => exact List.mem_append_left _ ih
  | cons_cons i _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem sizes (h : b.sane ts = true) :
    b.keys.Pairwise (· < ·) ∧ 0 < b.lo ∧
    ((b.keys.length = 3 ∧ b.lo = b.hi) ∨ (b.keys.length = 2 ∧ b.hi = b.lo+1)) ∧
    ∃ t ∈ ts, ∀ i ∈ b.keys, i ∈ labels t := by
  simp only [Block.sane,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.any_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem included : e.incl b = true ↔ b.lo ≤ e.lo ∧ e.hi ≤ b.hi ∧ ∀ i ∈ e.keys, i ∈ b.keys := by
  simp only [Block.incl,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.contains_iff_mem,and_assoc]

theorem face_eq (h : b.sane ts = true) (k : e.sane ts = true) (r : e.incl b = true) :
    e = b := by
  obtain ⟨a,_,c,_⟩ := sizes h
  obtain ⟨f,_,g,_⟩ := sizes k
  obtain ⟨l,u,w⟩ := included.mp r
  have t := sublist_sorted f a w
  have n := t.length_le
  have eq := t.eq_of_length (by omega)
  have el : e.lo = b.lo := by omega
  have eu : e.hi = b.hi := by omega
  cases e; cases b; simp_all

theorem side_sorted (a : b.keys.Pairwise (· < ·))
    (m : e ∈ b.sides) : e.keys.Pairwise (· < ·) := by
  have x := (List.mem_filter.mp (List.mem_eraseDups.mp m)).1
  obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp x
  have sub : l.Sublist b.keys := by
    clear h
    suffices ∀ u v, u ∈ subs v → u.Sublist v from this _ _ hl
    intro u v
    induction v generalizing u with
    | nil => simp [subs]
    | cons i v ih =>
      intro h
      rcases List.mem_append.mp h with p|p
      · exact .cons _ (ih _ p)
      · obtain ⟨w,q,rfl⟩ := List.mem_map.mp p
        exact .cons_cons _ (ih _ q)
  have eq : e.keys = l := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> rfl
  rw [eq]
  exact a.sublist sub

theorem side_of_incl (k : e.side = true) (a : e.keys.Pairwise (· < ·))
    (hb : b.sane ts = true) (r : e.incl b = true) : e ∈ b.sides := by
  obtain ⟨f,_,g,_⟩ := sizes hb
  obtain ⟨l,u,w⟩ := included.mp r
  refine List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨?_,k⟩)
  refine List.mem_flatMap.mpr ⟨e.keys,subfaces (sublist_sorted a f w),?_⟩
  simp only [Block.side,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at k
  have v : (e.lo = b.lo ∧ e.hi = b.hi) ∨ (e.lo = b.lo ∧ e.hi = b.lo) ∨
      (e.lo = b.hi ∧ e.hi = b.hi) := by omega
  cases e
  simp only [List.mem_cons,List.not_mem_nil,or_false,Block.mk.injEq,true_and]
  exact v

end JFlat.Disk.Spherical.Radial
