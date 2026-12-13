import SnarkRank.Binary
/-! Completeness of the executable recursion for arbitrary binary linear
maps. A path always survives for the kernel being tracked.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search
set_option maxHeartbeats 3000000
variable {g : Nat → Nat} {i s r : Nat} {ker rp : List Nat} {cs : Code}

structure Tracks (g : Nat → Nat) (i s : Nat) (ker rp : List Nat) (cs : Code) : Prop where
  small : ∀ a ∈ rp, a < 2^i
  distinct : (rp.map g).Nodup
  length : rp.length = 2^s
  cover : ∀ x, x < 2^i → ∃ a ∈ rp, g x = g a
  safe : ∀ k ∈ ker, k < 2^i ∧ g k = 0
  limited : Bounded (act cs) s
  tail : ∀ j, i ≤ j → act cs (2^j) = 0
  matchK : Same i g (act cs)

theorem start (lg : Linear g) : Tracks g 0 0 [0] [0] [] := by
  refine ⟨by simp,by simp,rfl,?_,by simp [lg.zero],by intro x; simp [act],
    by simp [act],?_⟩
  · intro x hx
    have e : x = 0 := by simp at hx; omega
    exact ⟨0,by simp,by rw [e]⟩
  · intro x hx
    simp at hx
    simp [show x = 0 by omega,lg.zero,act]

private theorem atLow (i v x : Nat) (hx : x < 2^i) :
    act ((i,v)::cs) x = act cs x := by
  simp [act,Nat.testBit_lt_two_pow hx]

private theorem atHigh (h : Tracks g i s ker rp cs) (v x : Nat) (hx : x < 2^i) :
    act ((i,v)::cs) (2^i ^^^ x) = v ^^^ act cs x := by
  rw [linearAct,atLow i v x hx]
  simp [act,Nat.testBit_two_pow_self,h.tail i (Nat.le_refl _)]

private theorem tailNew (h : Tracks g i s ker rp cs) (v j : Nat) (hj : i+1 ≤ j) :
    act ((i,v)::cs) (2^j) = 0 := by
  simp [act,show j ≠ i by omega,h.tail j (by omega)]

theorem availableBit (h : Tracks g i s ker rp cs) (bound : Bounded g r)
    (fresh : ¬∃ t ∈ rp, g (2^i) = g t) : s < r := by
  have nd : ((2^i :: rp).map g).Nodup := by
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,h.distinct⟩
    intro m
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp m
    exact fresh ⟨t,ht,eq.symm⟩
  have sub : (2^i :: rp).map g ⊆ List.range (2^r) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (bound _)
  have size := nd.length_le_of_subset sub
  simp only [List.length_map,List.length_cons,List.length_range,h.length] at size
  apply Nat.lt_of_not_ge
  intro hnot
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hnot
  omega

theorem independentStep (lg : Linear g) (h : Tracks g i s ker rp cs)
    (fresh : ¬∃ t ∈ rp, g (2^i) = g t) :
    Tracks g (i+1) (s+1) ker (extend rp (2^i)) ((i,2^s)::cs) := by
  have outside (x : Nat) (hx : x < 2^i) : g (2^i) ≠ g x := by
    obtain ⟨t,ht,e⟩ := h.cover _ hx
    exact fun eq => fresh ⟨t,ht,eq.trans e⟩
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with m|m
    · exact low_succ (h.small a m)
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
      exact Nat.xor_lt_two_pow (nextPower _) (low_succ (h.small _ ht))
  · rw [extend,List.map_append,List.nodup_append]
    refine ⟨h.distinct,?_,?_⟩
    · rw [List.map_map]
      apply List.pairwise_map.mpr
      apply (List.pairwise_map.mp h.distinct).imp
      intro x y hn he
      simp only [Function.comp_apply,lg (2^i)] at he
      exact hn (xorZero.mp (by rw [← cancel (g (2^i)),he,Nat.xor_self]))
    · intro u hu v hv eq
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      apply outside _ (Nat.xor_lt_two_pow (h.small _ hx) (h.small _ hy))
      rw [lg x y,eq,lg,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  · simp [extend,h.length,Nat.pow_succ,Nat.mul_two]
  · intro x hx
    rcases splitBit hx with lt|⟨y,hy,rfl⟩
    · obtain ⟨t,ht,e⟩ := h.cover x lt
      exact ⟨t,List.mem_append_left _ ht,e⟩
    · obtain ⟨t,ht,e⟩ := h.cover y hy
      exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem (f:=(2^i ^^^ ·)) ht),
        by rw [lg,lg,e]⟩
  · intro k hk
    exact ⟨low_succ (h.safe _ hk).1,(h.safe _ hk).2⟩
  · intro x
    rw [act]
    exact Nat.xor_lt_two_pow (by split; exact nextPower _; exact Nat.two_pow_pos _)
      (low_succ (h.limited _))
  · exact tailNew h _
  · intro x hx
    rcases splitBit hx with lt|⟨y,hy,rfl⟩
    · rw [atLow _ _ _ lt]; exact h.matchK _ lt
    · rw [lg,atHigh h _ _ hy,xorZero,xorZero]
      exact iff_of_false (outside y hy) (Nat.ne_of_gt (h.limited y))

theorem dependentStep (lg : Linear g) (h : Tracks g i s ker rp cs)
    {t} (ht : t ∈ rp) (eq : g (2^i) = g t) :
    Tracks g (i+1) s (extend ker (2^i ^^^ t)) rp ((i,act cs t)::cs) := by
  refine ⟨fun a ha => low_succ (h.small a ha),h.distinct,h.length,?_,?_,?_,tailNew h _,?_⟩
  · intro x hx
    rcases splitBit hx with lt|⟨y,hy,rfl⟩
    · exact h.cover _ lt
    · obtain ⟨a,ha,e⟩ := h.cover _ (Nat.xor_lt_two_pow (h.small t ht) hy)
      exact ⟨a,ha,by rw [lg,eq,← lg,e]⟩
  · intro k hk
    rcases List.mem_append.mp hk with m|m
    · exact ⟨low_succ (h.safe _ m).1,(h.safe _ m).2⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    exact ⟨Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (nextPower _) (low_succ (h.small _ ht)))
      (low_succ (h.safe _ hz).1),by rw [lg,lg,eq,(h.safe _ hz).2]; simp⟩
  · intro x
    rw [act]
    exact Nat.xor_lt_two_pow (by split; exact h.limited _; exact Nat.two_pow_pos _) (h.limited _)
  · intro x hx
    rcases splitBit hx with lt|⟨y,hy,rfl⟩
    · rw [atLow _ _ _ lt]; exact h.matchK _ lt
    · rw [lg,atHigh h _ _ hy,eq,xorZero,xorZero]
      exact comparison lg (linearAct _) h.matchK (h.small _ ht) hy

/-- Follow an arbitrary map through the actual recursion. Only a zero
of that map can enter its kernel list, so a forbidden coset never prunes
its path. No assumption about the optimum rank is used. -/
theorem follow (lg : Linear g) (bound : Bounded g r) (bad : Array Bool) (d : Nat)
    (avoid : ∀ z, z < 2^d → bad[z]! = true → g z ≠ 0)
    (fuel : Nat) (finish : i+fuel = d) (h : Tracks g i s ker rp cs) (w : List Nat) :
    ∃ a ∈ visit bad r fuel i s ker rp cs w, Same d g (label a) := by
  induction fuel generalizing i s ker rp cs w with
  | zero =>
    simp at finish
    subst d
    exact ⟨⟨cs,rp,w⟩,List.mem_cons_self,h.matchK⟩
  | succ fuel ih =>
    rw [visit]
    by_cases dep : ∃ t ∈ rp, g (2^i) = g t
    · obtain ⟨t,ht,eq⟩ := dep
      have nh := dependentStep lg h ht eq
      have clear : (ker.any fun k => bad[2^i ^^^ t ^^^ k]!) = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        obtain ⟨k,hk,hit⟩ := List.any_eq_true.mp yes
        have z := nh.safe _ (List.mem_append_right _ (List.mem_map_of_mem
          (f:=(2^i ^^^ t ^^^ ·)) hk))
        exact avoid _ (Nat.lt_of_lt_of_le z.1 (Nat.pow_le_pow_right (by decide) (by omega))) hit z.2
      obtain ⟨a,ha,matchK⟩ := ih (by omega) nh ((2^i ^^^ t)::w)
      refine ⟨a,List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,?_⟩),matchK⟩
      simp only [clear,Bool.false_eq_true,ite_false]
      exact ha
    · obtain ⟨a,ha,matchK⟩ := ih (by omega) (independentStep lg h dep) w
      refine ⟨a,List.mem_append_left _ ?_,matchK⟩
      rw [ite_eq_left (availableBit h bound dep)]
      exact ha

theorem exhaustive {xs : List Nat} {d : Nat} (small : ∀ x ∈ xs, x < 2^d)
    (lg : Linear g) (bound : Bounded g r) (free : Free xs g) :
    ∃ a ∈ run d r (Dense.marks d xs), Same d g (label a) := by
  apply follow lg bound _ d _ d (by omega) (start lg) []
  intro z hz hit
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := (Dense.mark_iff d xs small _ hz).mp hit
  rw [lg,lg]
  exact free _ ha _ hb _ hc

end SnarkRank.Search
