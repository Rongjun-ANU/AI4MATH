import SnarkRank.State
/-! Agreement with the original enumeration on lists and dense arrays.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search.Legacy
open HomologicalSnark Presentation Census
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {i n d m r s t v : Nat} {ker rp w xs : List Nat} {cs : Code}
  {b : Array Bool} {a : Entry} {f : Frame m} {fs : List (BitVec m)} {G : Presentation m}

structure Final (b : Array Bool) (d r : Nat) (a : Entry) : Prop where
  reached : ∃ s ≤ r, ∃ k, State b d s k a.reps a.code a.kills

theorem visitState (h : State b i s ker rp cs w) (le : s ≤ r)
    (m : a ∈ visit b r n i s ker rp cs w) :
    Final b (i+n) r a ∧ (∀ x, x < 2^i → label a x = act cs x) := by
  induction n generalizing i s ker rp cs w with
  | zero =>
    rw [visit,List.mem_singleton] at m
    subst a
    exact ⟨⟨s,le,ker,h⟩,fun _ _ => rfl⟩
  | succ n ih =>
    rw [visit,List.mem_append] at m
    rw [show i+(n+1)=i+1+n by omega]
    rcases m with m|m
    · split at m
      · rename_i lt
        have e := ih h.extendFree lt m
        exact ⟨e.1,fun _ hx => (e.2 _ (low_succ hx)).trans (low hx _ _)⟩
      · contradiction
    · obtain ⟨t,ht,m⟩ := List.mem_flatMap.mp m
      dsimp only at m
      split at m
      · contradiction
      · rename_i ok
        have e := ih (h.extendDep ht (Bool.eq_false_iff.mpr ok)) le m
        exact ⟨e.1,fun _ hx => (e.2 _ (low_succ hx)).trans (low hx _ _)⟩

theorem visitSep (h : State b i s ker rp cs w) (le : s ≤ r) (n : Nat) :
    (visit b r n i s ker rp cs w).Pairwise (fun a c => ¬Same (i+n) (label a) (label c)) := by
  induction n generalizing i s ker rp cs w with
  | zero => simp [visit]
  | succ n ih =>
    rw [visit,show i+(n+1)=i+1+n by omega]
    let branch := fun t => if ker.any (fun k => b[2^i ^^^ t ^^^ k]!) then [] else
      visit b r n (i+1) s (extend ker (2^i ^^^ t)) rp ((i,act cs t)::cs) ((2^i ^^^ t)::w)
    have kill (t) (ht : t ∈ rp) (a) (ha : a ∈ branch t) (v) (hv : v ∈ rp) :
        label a (2^i ^^^ v) = 0 ↔ t = v := by
      unfold branch at ha
      split at ha
      · contradiction
      rename_i ok
      have st := h.extendDep ht (Bool.eq_false_iff.mpr ok)
      rw [(visitState st le ha).2 _ (Nat.xor_lt_two_pow (nextPower i) (low_succ (h.small _ hv))),
        h.high (h.small _ hv),xorZero]
      exact ⟨h.inj ht hv,fun e => congrArg _ e⟩
    have bound (v) (hv : v ∈ rp) : 2^i ^^^ v < 2^(i+1+n) :=
      Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow (nextPower i) (low_succ (h.small _ hv)))
        (Nat.pow_le_pow_right (by decide) (by omega))
    refine List.pairwise_append.mpr ⟨?_,List.pairwise_flatMap.mpr ⟨?_,?_⟩,?_⟩
    · split
      · rename_i lt; exact ih h.extendFree lt
      · simp
    · intro t ht
      dsimp only
      split
      · simp
      · rename_i ok; exact ih (h.extendDep ht (Bool.eq_false_iff.mpr ok)) le
    · have nd : rp.Nodup := by
        have hh : (rp.map (act cs)).Nodup := by rw [h.order]; exact List.nodup_range
        exact (List.pairwise_map.mp hh).imp (fun x => fun eq => x (congrArg _ eq))
      apply nd.imp_of_mem
      intro t u ht hu ne a ha c hc eq
      exact ne ((kill u hu c hc t ht).mp ((eq _ (bound _ ht)).mp ((kill t ht a ha t ht).mpr rfl))).symm
    · intro a ha c hc eq
      obtain ⟨t,ht,hc⟩ := List.mem_flatMap.mp hc
      have e := (eq _ (bound _ ht)).mpr ((kill t ht c hc t ht).mpr rfl)
      split at ha
      · rename_i lt
        rw [(visitState h.extendFree lt ha).2 _
          (Nat.xor_lt_two_pow (nextPower i) (low_succ (h.small _ ht))),h.high (h.small _ ht),xorZero] at e
        exact (Nat.ne_of_gt (h.bnd t)) e
      contradiction

theorem State.free (h : State (Dense.marks d xs) d s ker rp cs w)
    (sm : ∀ x ∈ xs, x < 2^d) : Free xs (act cs) := by
  intro u hu v hv y hy eq
  have lt := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (sm u hu) (sm v hv)) (sm y hy)
  have hit := (Dense.mark_iff d _ sm _ lt).mpr ⟨_,hu,_,hv,_,hy,rfl⟩
  have safe := (h.clear _ lt (by rw [linearAct,linearAct]; exact eq)).2
  exact Bool.noConfusion (hit.symm.trans safe)

def Minimum (xs : List Nat) (r : Nat) := ∀ q, ∀ g : Nat → Nat,
  Linear g → Bounded g q → Free xs g → r ≤ q

theorem State.rank (h : State (Dense.marks d xs) d s ker rp cs w)
    (sm : ∀ x ∈ xs, x < 2^d) (least : Minimum xs r) : r ≤ s :=
  least _ _ (linearAct _) h.bnd (h.free sm)

theorem State.sound (h : State (Dense.marks d xs) d r ker a.reps a.code a.kills)
    (sm : ∀ x ∈ xs, x < 2^d) : Search.sound xs d r a := by
  have im : (images a.reps (label a)).length = 2^r := by
    unfold images label
    rw [h.order]
    have perm : (unique (List.range (2^r))).Perm (List.range (2^r)) := by
      apply (List.perm_ext_iff_of_nodup (uniqueND _) List.nodup_range).mpr
      simp [unique,Std.HashSet.mem_toList,Std.HashSet.mem_ofList]
    simpa using perm.length_eq
  simp only [Search.sound,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq,
    Bool.not_eq_true',im,memImages]
  refine ⟨⟨⟨fun _ hp => (h.cols _ hp).2,h.small⟩,True.intro⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨z,hz,eq⟩ := memImages.mp (List.contains_iff_mem.mp hit)
  exact h.free sm _ hx _ hy _ hz (xorZero.mpr eq.symm)

theorem shorter {α : Type} (l : List α) (h : ¬l.Nodup) :
    ∃ k, l ⊆ k ∧ k.length < l.length := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases m : a ∈ l
    · exact ⟨l,List.cons_subset.mpr ⟨m,fun _ p => p⟩,by simp⟩
    obtain ⟨k,u,v⟩ := ih (fun e => h (List.nodup_cons.mpr ⟨m,e⟩))
    exact ⟨a::k,List.cons_subset_cons _ u,by simpa using v⟩

theorem State.represent (h : State b d r ker rp cs w) {z} (_l : z < 2^d) :
    ∃ y ∈ rp, act cs y = act cs z :=
  List.mem_map.mp (by rw [h.order]; exact List.mem_range.mpr (h.bnd z))

theorem witness {a c : Entry} {ka kc}
    (u : State b d r ka a.reps a.code a.kills) (v : State b d r kc c.reps c.code c.kills)
    (ne : ¬Same d (label a) (label c)) : different d a c := by
  apply Classical.byContradiction
  intro no
  have killed (x) (hx : x ∈ a.kills) : label c x = 0 := by
    obtain ⟨l,z⟩ := u.inside x hx
    apply Classical.byContradiction
    intro nz
    apply no
    simp only [different,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq]
    exact ⟨x,hx,⟨l,z⟩,nz⟩
  have inc := u.generate _ (linearAct c.code) killed
  have eq (x y) (lx : x < 2^d) (ly : y < 2^d) (e : label a x = label a y) :
      label c x = label c y := xorZero.mp ((linearAct c.code x y).symm ▸
    inc _ (Nat.xor_lt_two_pow lx ly) (by rw [linearAct]; exact xorZero.mpr e))
  have nd : (a.reps.map (label c)).Nodup := by
    apply Classical.byContradiction
    intro not
    obtain ⟨l,s,m⟩ := shorter _ not
    have sub : List.range (2^r) ⊆ l := by
      rw [← v.order]
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      obtain ⟨x,hx,e⟩ := u.represent (v.small _ hz)
      exact s (List.mem_map.mpr ⟨x,hx,eq x z (u.small _ hx) (v.small _ hz) e⟩)
    have p := List.nodup_range.length_le_of_subset sub
    rw [List.length_map,u.len] at m
    rw [List.length_range] at p
    omega
  apply ne
  intro x lx
  refine ⟨inc x lx,?_⟩
  intro z
  obtain ⟨y,hy,e⟩ := u.represent lx
  obtain ⟨k,hk,f⟩ := u.represent (Nat.two_pow_pos d)
  have yz := eq y x (u.small _ hy) lx e
  have kz := eq k 0 (u.small _ hk) (Nat.two_pow_pos d) f
  have same := injective nd hy hk (yz.trans (z.trans (((linearAct c.code).zero).symm.trans kz.symm)))
  subst k
  exact e.symm.trans (f.trans (linearAct _).zero)
end SnarkRank.Search.Legacy
