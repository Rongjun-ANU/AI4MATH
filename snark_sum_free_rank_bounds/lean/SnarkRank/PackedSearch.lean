import SnarkRank.Fold
/-! Kernel evaluation of the binary census.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search.Packed
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {i j d s n x y z b t r : Nat}


structure Leaf where
  rank : Nat
  word : Nat
  f : Nat → Nat

def Leaf.read (a : Leaf) := (a.rank,weight a.rank a.word)
def Leaf.lift (p : Nat → Nat) (a : Leaf) : Leaf := {a with f := a.f ∘ p}

def choices (i s b : Nat) := ones s (full s ^^^ ((b >>> (2^i)) &&& full s))
theorem choice (hs : s ≤ i) : t ∈ choices i s b ↔
    t < 2^s ∧ b.testBit (2^i ^^^ t) = false := by
  rw [choices,memOnes]
  by_cases h : t < 2^s
  · have hi := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hs)
    simp [high hi,h]
  simp [h]

def solve (r : Nat) : Nat → Nat → Nat → Nat → List Leaf
  | 0,s,_,x => [⟨s,x,id⟩]
  | n+1,s,b,x =>
    let i := s+n
    let v := pivot i s
    let early := if s < r then
      (solve r n (s+1) (v.push b) (v.push x)).map (Leaf.lift v.p) else []
    early ++ (choices i s b).flatMap fun t =>
      let w := dep i s t
      (solve r n s (w.push b) (w.push x)).map (Leaf.lift w.p)

def Safe (d b : Nat) (g : Nat → Nat) :=
  ∀ y, y < 2^d → b.testBit y = true → g y ≠ 0

def Indep (s : Nat) (g : Nat → Nat) :=
  ∀ y, y < 2^s → g y = 0 → y = 0

structure Sound (r d s b x : Nat) (a : Leaf) : Prop where
  lin : Linear a.f
  bound : ∀ y, y < 2^d → a.f y < 2^r
  fix : ∀ y, y < 2^s → a.f y = y
  onto : ∀ u, u < 2^a.rank → ∃ y < 2^d, a.f y = u
  safe : Safe d b a.f
  image : ∀ u, u < 2^a.rank → (a.word.testBit u = true ↔
    ∃ y < 2^d, x.testBit y = true ∧ a.f y = u)

def Apart (d : Nat) (a c : Leaf) := ¬Same d a.f c.f

structure Listed (r d s b x : Nat) (as : List Leaf) : Prop where
  sound : ∀ a ∈ as, Sound r d s b x a
  apart : as.Pairwise (Apart d)

variable {e u : Nat} {v : Step} {as : List Leaf} {g : Nat → Nat}

theorem liftList (su : s ≤ u) (p : Covers v d e s)
    (k : Listed r e u (v.push b) (v.push x) as) :
    Listed r d s b x (as.map (Leaf.lift v.p)) := by
  constructor
  · intro a ha
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ha
    have h := k.sound a ma
    refine ⟨fun y z => by simp only [Leaf.lift,Function.comp_apply,p.lin y z,h.lin (v.p y) (v.p z)],
      fun y hy => h.bound _ (p.small y hy),?_,?_,?_,?_⟩
    · intro y hy
      simp only [Leaf.lift,Function.comp_apply,p.fixes _ hy]
      exact h.fix y (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) su))
    · intro y hy
      obtain ⟨z,hz,eq⟩ := h.onto y hy
      exact ⟨_,p.back z hz,by simpa only [Leaf.lift,Function.comp_apply,p.right z hz] using eq⟩
    · intro y hy hit
      exact h.safe _ (p.small _ hy) ((p.bits b _ (p.small _ hy)).mpr ⟨_,hy,hit,rfl⟩)
    · intro y hy
      rw [show (Leaf.lift v.p a).word = a.word from rfl,h.image _ hy]
      constructor
      · rintro ⟨z,hz,bz,q⟩
        obtain ⟨w,hw,pw,rfl⟩ := (p.bits _ _ hz).mp bz
        exact ⟨_,hw,pw,q⟩
      · rintro ⟨z,hz,bz,q⟩
        exact ⟨_,p.small _ hz,(p.bits x _ (p.small _ hz)).mpr ⟨_,hz,bz,rfl⟩,q⟩
  · apply List.pairwise_map.mpr
    apply k.apart.imp
    intro a c ne eq
    apply ne
    intro y hy
    simpa only [Leaf.lift,Function.comp_apply,p.right y hy] using eq _ (p.back y hy)

theorem avoidsZero (p : Covers v d e s)
    (h : ∀ y, y < 2^d → v.p y = 0 → b.testBit y = false) :
    (v.push b).testBit 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro t
  obtain ⟨y,hy,hit,eq⟩ := (p.bits b 0 (Nat.two_pow_pos _)).mp t
  rw [h y hy eq] at hit
  contradiction

theorem pivotZero (hs : s ≤ i) (z : b.testBit 0 = false) :
    ((pivot i s).push b).testBit 0 = false := by
  apply avoidsZero (pivotOK hs)
  intro y _ e
  change exchange i s y = 0 at e
  rwa [← exTwice i s y,e,(exLin i s).zero]

theorem depZero (hs : s ≤ i) (z : b.testBit 0 = false)
    (m : t ∈ choices i s b) : ((dep i s t).push b).testBit 0 = false := by
  obtain ⟨ht,eq⟩ := (choice hs).mp m
  apply avoidsZero (depOK hs ht)
  intro y hy e
  change projectDown i t y = 0 at e
  rcases splitBit hy with l | ⟨w,hw,rfl⟩
  · rw [pdLow l] at e; rwa [e]
  · rw [pdHigh hw,xorZero] at e; rwa [← e]

theorem listed (r n s b x : Nat) (sr : s ≤ r) (zero : b.testBit 0 = false) :
    Listed r (s+n) s b x (solve r n s b x) := by
  induction n generalizing s b x with
  | zero =>
    rw [solve]
    refine ⟨?_,by simp⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    refine ⟨fun _ _ => rfl,fun _ h => Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right
      (by decide) sr),fun _ _ => rfl,fun y h => ⟨y,h,rfl⟩,?_,?_⟩
    · rintro y _ p (eq : y = 0)
      rw [eq,zero] at p; contradiction
    · intro y hy; simp [hy]
  | succ n ih =>
    let i := s+n
    have hs : s ≤ i := Nat.le_add_right .. 
    let v := pivot i s
    let early := if s < r then
      (solve r n (s+1) (v.push b) (v.push x)).map (Leaf.lift v.p) else []
    let tail (t : Nat) := (solve r n s ((dep i s t).push b) ((dep i s t).push x)).map
      (Leaf.lift (dep i s t).p)
    have pe (lt : s < r) : Listed r (i+1) (s+1) (v.push b) (v.push x)
        (solve r n (s+1) (v.push b) (v.push x)) := by
      have h : s+1+n = i+1 := by unfold i; omega
      rw [← h]
      exact ih _ _ _ (by omega) (pivotZero hs zero)
    have front : Listed r (i+1) s b x early := by
      unfold early
      split
      · rename_i lt
        exact liftList (Nat.le_succ _) (pivotOK hs) (pe lt)
      · exact ⟨by simp,by simp⟩
    have rest (t) (ht : t ∈ choices i s b) : Listed r (i+1) s b x (tail t) :=
      liftList (Nat.le_refl _) (depOK hs ((choice hs).mp ht).1) (ih _ _ _ sr (depZero hs zero ht))
    have kill (t) (ht : t ∈ choices i s b) (a) (ha : a ∈ tail t) (y) (hy : y < 2^s) :
        a.f (2^i ^^^ y) = 0 ↔ t = y := by
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ha
      have h := (ih _ _ ((dep i s t).push x) sr (depZero hs zero ht)).sound a ma
      have yl := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hs)
      change a.f (projectDown i t _) = 0 ↔ _
      rw [pdHigh yl,h.fix _ (Nat.xor_lt_two_pow ((choice hs).mp ht).1 hy),xorZero]
    rw [solve]
    change Listed r (i+1) s b x (early ++ (choices i s b).flatMap tail)
    constructor
    · intro a ha
      rcases List.mem_append.mp ha with m|m
      · exact front.sound a m
      obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp m
      exact (rest t ht).sound a h
    · refine List.pairwise_append.mpr ⟨front.apart,List.pairwise_flatMap.mpr
        ⟨fun t ht => (rest t ht).apart,?_⟩,?_⟩
      · apply (uniqueOnes s _).imp_of_mem
        intro t u ht hu ne a ha c hc eq
        have l := ((choice hs).mp ht).1
        have lt := Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) hs)
        have h := eq _ (Nat.xor_lt_two_pow (nextPower i) (low_succ lt))
        exact ne ((kill u hu c hc t l).mp (h.mp ((kill t ht a ha t l).mpr rfl))).symm
      · intro a ha c hc eq
        obtain ⟨t,ht,hc⟩ := List.mem_flatMap.mp hc
        have l := ((choice hs).mp ht).1
        have lt := Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) hs)
        have h := eq _ (Nat.xor_lt_two_pow (nextPower i) (low_succ lt))
        have bad := h.mpr ((kill t ht c hc t l).mpr rfl)
        unfold early at ha
        split at ha
        · rename_i hr
          obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ha
          change a.f (exchange i s (2^i ^^^ t)) = 0 at bad
          rw [exLin,exPower,exFix hs l,((pe hr).sound a ma).fix _
            (Nat.xor_lt_two_pow (nextPower s) (low_succ l)),xorZero] at bad
          omega
        · contradiction

theorem indBound (l : Linear g) (h : Bounded g r) (e : Indep s g) : s ≤ r := by
  apply Classical.byContradiction
  intro he
  have nd : ((List.range (2^s)).map g).Nodup := by
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp_of_mem
    intro a b ha hb ne eq
    apply ne
    exact xorZero.mp (e _ (Nat.xor_lt_two_pow (List.mem_range.mp ha) (List.mem_range.mp hb))
      (by rw [l,eq,Nat.xor_self]))
  have sub : (List.range (2^s)).map g ⊆ List.range (2^r) := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (h _)
  have bound := nd.length_le_of_subset sub
  simp only [List.length_map,List.length_range] at bound
  exact Nat.not_lt_of_le bound (Nat.pow_lt_pow_right (by decide) (by omega))

theorem pullSafe (c : Covers v d e s) (sg : Safe d b g)
    (eq : ∀ y, y < 2^d → g (v.q (v.p y)) = g y) :
    Safe e (v.push b) (g ∘ v.q) := by
  intro y hy hit
  obtain ⟨w,hw,h,rfl⟩ := (c.bits _ y hy).mp hit
  simpa only [Function.comp_apply,eq _ hw] using sg _ hw h

theorem liftSame (c : Covers v d e s) {a : Leaf}
    (eq : ∀ y, y < 2^d → g (v.q (v.p y)) = g y)
    (same : Same e (g ∘ v.q) a.f) : Same d g (a.lift v.p).f := by
  intro y hy
  simpa only [Leaf.lift,Function.comp_apply,eq _ hy] using same _ (c.small y hy)

theorem complete (r n s b x : Nat) (lg : Linear g) (bg : Bounded g r)
    (free : Safe (s+n) b g) (ind : Indep s g) :
    ∃ a ∈ solve r n s b x, Same (s+n) g a.f := by
  induction n generalizing g s b x with
  | zero =>
    rw [solve]
    refine ⟨_,List.mem_singleton_self _,fun y hy => ⟨ind y hy,?_⟩⟩
    rintro (h : y = 0)
    rw [h,lg.zero]
  | succ n ih =>
    let i := s+n
    have hs : s ≤ i := Nat.le_add_right ..
    have st := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    rw [solve]
    by_cases k : ∃ t < 2^s, g (2^i) = g t
    · obtain ⟨t,ht,eq⟩ := k
      have hit : t ∈ choices i s b := by
        apply (choice hs).mpr
        refine ⟨ht,Bool.eq_false_iff.mpr (fun p => free _
          (Nat.xor_lt_two_pow (nextPower i) (low_succ (Nat.lt_of_lt_of_le ht st))) p ?_)⟩
        rw [lg,eq,Nat.xor_self]
      let v := dep i s t
      have c := depOK hs ht
      have e : ∀ y, y < 2^(i+1) → g (v.q (v.p y)) = g y := by
        intro y hy
        change g (projectDown i t y) = _
        unfold projectDown
        split
        · rw [lg,lg,eq,Nat.xor_self,Nat.zero_xor]
        · rfl
      obtain ⟨a,ha,eq⟩ := ih s (v.push b) (v.push x) lg bg (pullSafe c free e) ind
      exact ⟨_,List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨t,hit,List.mem_map_of_mem ha⟩)),liftSame c e eq⟩
    · let v := pivot i s
      have c := pivotOK hs
      have e : ∀ y, y < 2^(i+1) → g (v.q (v.p y)) = g y := fun y _ =>
        congrArg g (exTwice i s y)
      have l : Linear (g ∘ v.q) := fun y z => by
        exact (congrArg g (c.lin' y z)).trans (lg _ _)
      have h : Bounded (g ∘ v.q) r := fun _ => bg _
      have t : Indep (s+1) (g ∘ v.q) := by
        intro y hy zero
        change g (exchange i s y) = 0 at zero
        rcases splitBit hy with hy|⟨z,hz,rfl⟩
        · rw [exFix hs hy] at zero
          exact ind _ hy zero
        · rw [exLin,show exchange i s (2^s) = 2^i by
            simpa only [exPower] using exTwice i s (2^i),exFix hs hz,lg,xorZero] at zero
          exact (k ⟨z,hz,zero⟩).elim
      have lt : s < r := indBound l h t
      have f : Safe (s+1+n) (v.push b) (g ∘ v.q) := by
        rw [show s+1+n = i+1 by unfold i; omega]
        exact pullSafe c free e
      obtain ⟨a,ha,eq⟩ := ih (s+1) (v.push b) (v.push x) l h f t
      rw [show s+1+n = i+1 by unfold i; omega] at eq
      simp only [lt,ite_true]
      exact ⟨_,List.mem_append.mpr (.inl (List.mem_map_of_mem ha)),liftSame c e eq⟩

theorem rankBound {a : Leaf} (p : Sound r d s b x a)
    (l : Linear g) (bg : Bounded g n) (eq : Same d g a.f) : a.rank ≤ n := by
  classical
  let q := fun y => if h : y < 2^a.rank then (p.onto y h).choose else 0
  have e (y) (hy : y ∈ List.range (2^a.rank)) : q y < 2^d ∧ a.f (q y) = y := by
    have h := List.mem_range.mp hy
    simpa only [q,dite_eq_left h] using (p.onto y h).choose_spec
  have bd : ∀ y ∈ (List.range (2^a.rank)).map q, y < 2^d := by
    intro y hy
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp hy
    exact (e _ h).1
  have nd : (((List.range (2^a.rank)).map q).map a.f).Nodup := by
    rw [List.map_map,show (List.range (2^a.rank)).map (a.f ∘ q) = List.range (2^a.rank) from
      (List.map_congr_left (g:=id) (fun y hy => (e y hy).2)).trans (List.map_id _)]
    exact List.nodup_range
  have h := transferBound (n:=2^n) l p.lin eq _ bd nd (fun y _ => bg y)
  simp only [List.length_map,List.length_range] at h
  apply Classical.byContradiction
  intro he
  exact Nat.not_lt_of_le h (Nat.pow_lt_pow_right (by decide) (by omega))

end SnarkRank.Search.Packed
