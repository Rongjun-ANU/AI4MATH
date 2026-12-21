import SnarkRank.Exhaustion
/-! Soundness and minimality for checked lists of quotient representatives.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search
variable {d r : Nat} {xs : List Nat} {a : Entry} {es : List Entry}

theorem memImages {y : Nat} {g : Nat → Nat} : y ∈ images xs g ↔ ∃ x ∈ xs, g x = y := by
  simp only [images,unique,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,
    List.contains_iff_mem,List.mem_map]

theorem uniqueND (xs : List Nat) : (unique xs).Nodup :=
  List.Pairwise.imp (fun h => beq_eq_false_iff_ne.mp h) Std.HashSet.distinct_toList

structure Valid (xs : List Nat) (d r : Nat) (a : Entry) : Prop where
  bounded : Bounded (label a) r
  small : ∀ x ∈ a.reps, x < 2^d
  full : (images a.reps (label a)).length = 2^r
  free : Free xs (label a)

theorem valid (h : sound xs d r a) : Valid xs d r a := by
  simp only [sound,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨b,small⟩,full⟩,free⟩ := h
  refine ⟨boundedAct b,small,full,?_⟩
  intro x hx y hy z hz eq
  apply Bool.eq_false_iff.mp (free _ (memImages.mpr ⟨x,hx,rfl⟩) _ (memImages.mpr ⟨y,hy,rfl⟩))
  exact List.contains_iff_mem.mpr (memImages.mpr ⟨z,hz,(xorZero.mp eq).symm⟩)

theorem pairwise (h : separate d es) : es.Pairwise (fun a b => ¬Same d (label a) (label b)) := by
  induction es with
  | nil => exact .nil
  | cons a es ih =>
    rw [separate,Bool.and_eq_true,List.all_eq_true] at h
    refine .cons ?_ (ih h.2)
    intro b hb eq
    have w := h.1 _ hb
    simp only [different,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      beq_iff_eq,bne_iff_ne] at w
    obtain ⟨x,_,⟨hx,ha⟩,ne⟩ := w
    exact ne ((eq x hx).mp ha)

structure Accepted (xs : List Nat) (d r : Nat) (es : List Entry) : Prop where
  someEntry : ∃ a, a ∈ es
  all : ∀ a ∈ es, Valid xs d r a
  distinct : es.Pairwise (fun a b => ¬Same d (label a) (label b))

theorem accepted (h : test d r xs es) : Accepted xs d r es := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at h
  refine ⟨?_,fun a ha => valid (h.1.2 a ha),pairwise h.2⟩
  cases es with
  | nil => simp at h
  | cons a es => exact ⟨_,List.mem_cons_self⟩

theorem minimum {g : Nat → Nat} {q : Nat} (small : ∀ x ∈ xs, x < 2^d)
    (ok : Accepted xs d r (run d r (Dense.marks d xs)))
    (lg : Linear g) (b : Bounded g q) (free : Free xs g) : r ≤ q := by
  apply Nat.le_of_not_gt
  intro lt
  have wider : Bounded g r := fun x => Nat.lt_of_lt_of_le (b x)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt lt))
  obtain ⟨a,ha,eq⟩ := exhaustive small lg wider free
  have cert := ok.all _ ha
  have le := sizeBound lg (linearAct _) eq a.reps cert.small (fun x _ => b x)
  change (images a.reps (label a)).length ≤ 2^q at le
  rw [cert.full] at le
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) lt) le

theorem histCounts {ns : List Nat} {n c : Nat} :
    (n,c) ∈ hist ns ↔ n ∈ ns ∧ ns.count n = c := by
  simp [hist]
  constructor
  · rintro ⟨_,h,rfl,e⟩; exact ⟨h,e⟩
  · rintro ⟨h,e⟩; exact ⟨_,h,rfl,e⟩

theorem eraseND {α} [BEq α] [LawfulBEq α] (ns : List α) : ns.eraseDups.Nodup := by
  suffices ∀ acc : List α, acc.Nodup → (List.eraseDupsBy.loop (· == ·) ns acc).Nodup from
    this [] .nil
  induction ns with
  | nil => intro acc h; exact (List.reverse_perm acc).nodup_iff.mpr h
  | cons n ns ih =>
    intro acc h
    rw [List.eraseDupsBy.loop]
    split
    · exact ih _ h
    · next no =>
      apply ih
      simp at no
      exact List.nodup_cons.mpr ⟨fun m => no n m rfl,h⟩

theorem histDistinct (ns : List Nat) : ((hist ns).map Prod.fst).Nodup := by
  simp only [hist,List.map_map,Function.comp_def]
  apply List.pairwise_map.mpr
  exact (List.mergeSort_perm ns.eraseDups _).nodup_iff.mpr (eraseND ns)

end SnarkRank.Search
