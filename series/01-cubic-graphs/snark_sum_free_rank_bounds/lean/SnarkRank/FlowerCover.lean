import SnarkRank.Families

/-! A two-factor with two odd circuits in every odd Flower ring.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Families.FlowerCover
open Bl Colour Ring
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
variable {k : Nat}

/-! Alternate the c and d labels on successive petals. The distinguished
b circuit has length k. The other circuit takes both remaining spokes
and one rim edge per petal. Odd k makes it close at the twisted seam. -/
def stride (c : Fin 2) : Nat := if c = 0 then 1 else 3
def block (sw : Bool) : List (Star 9) := cell false sw
def phase (i : Nat) := i % 2 == 1
def previous (alt sw : Bool) := if sw then alt else !alt

def localEdge (alt : Bool) (c : Fin 2) (j : Nat) : Fin 9 :=
  (if c = 0 then [3] else if alt then [2,1,4] else [1,2,5]).getD j 0

def prior (alt sw : Bool) (c : Fin 2) (j : Nat) : Fin 9 :=
  if j = 0 then (if c = 0 then 6 else if previous alt sw then 7 else 8)
  else localEdge alt c (j-1)

def pos (alt : Bool) (e : Fin 9) : Option (Fin 2 × Nat) :=
  (if alt then [none,some (1,1),some (1,0),some (0,0),some (1,2),none]
  else [none,some (1,0),some (1,1),some (0,0),none,some (1,2)]).getD e.val none

private theorem strides (c : Fin 2) : stride c = 3 ∨ stride c = 1 := by
  decide +revert

private theorem point (alt sw : Bool) (c : Fin 2) (j : Nat) (h : j < stride c) :
    (localEdge alt c j).val < 6 ∧ pos alt (localEdge alt c j) = some (c,j) ∧
    ∃ s ∈ block sw, prior alt sw c j ∈ Cover.edges s ∧ localEdge alt c j ∈ Cover.edges s := by
  have test : ∀ alt sw : Bool, ∀ c : Fin 2, ∀ j : Fin 3, j.val < stride c →
      (localEdge alt c j.val).val < 6 ∧ pos alt (localEdge alt c j.val) = some (c,j.val) ∧
      ∃ s ∈ block sw, prior alt sw c j.val ∈ Cover.edges s ∧ localEdge alt c j.val ∈ Cover.edges s := by
    decide +kernel
  exact test alt sw c ⟨j,by have := strides c; omega⟩ h

private theorem recover (alt : Bool) (e : Fin 9) {c j} (h : pos alt e = some (c,j)) :
    j < stride c ∧ localEdge alt c j = e := by
  have test : ∀ alt : Bool, ∀ e : Fin 9, (match pos alt e with
    | none => true
    | some (c,j) => decide (j < stride c ∧ localEdge alt c j = e)) = true := by decide
  simpa [h] using test alt e

def slot (i : Fin k) (j : Fin 9) : Fin (6*k) := loc false i j
def offset (i : Fin k) (c : Fin 2) (j : Nat) := stride c * i.val + j
def location (e : Fin (6*k)) : Option (Fin 2 × Nat) :=
  (pos (phase (e.val/6)) ⟨e.val%6,by omega⟩).map fun p => (p.1, stride p.1 * (e.val/6) + p.2)

theorem located (i : Fin k) (j : Fin 9) (h : j.val < 6) :
    location (slot i j) = (pos (phase i.val) j).map (fun p => (p.1, offset i p.1 p.2)) := by
  have v : (slot i j).val = 6 * i.val + j.val := by
    simp only [slot,loc,dite_eq_left (show j.val < width false from h)]
    rfl
  have rem : (⟨(slot i j).val%6,by omega⟩ : Fin 9) = j := by apply Fin.ext; simp; omega
  have div : (slot i j).val / 6 = i.val := by omega
  unfold location
  rw [rem,div]
  rfl

private theorem found (i : Fin k) (c : Fin 2) (j : Nat) (h : j < stride c) :
    location (slot i (localEdge (phase i.val) c j)) = some (c,offset i c j) := by
  rw [located i _ (point (phase i.val) (i.val == 0) c j h).1,(point (phase i.val) (i.val == 0) c j h).2.1]
  rfl

private theorem decompose (c : Fin 2) (n : Nat) (h : n < stride c * k) :
    n / stride c < k ∧ n % stride c < stride c := by
  rcases strides c with e|e <;> rw [e] at h ⊢ <;> omega

private theorem parts (i : Fin k) (c : Fin 2) (j : Nat) (h : j < stride c) :
    offset i c j < stride c * k ∧ offset i c j / stride c = i.val ∧
      offset i c j % stride c = j := by
  unfold offset
  rcases strides c with e|e <;> rw [e] at h ⊢ <;> omega

def edge (hk : 5 ≤ k) (c : Fin 2) (n : Nat) : Fin (6*k) :=
  if h : n < stride c * k then
    slot ⟨n/stride c,(decompose c n h).1⟩ (localEdge (phase (n/stride c)) c (n%stride c))
  else ⟨0,by omega⟩

private theorem atOffset (hk : 5 ≤ k) (i : Fin k) (c : Fin 2) (j : Nat) (h : j < stride c) :
    edge hk c (offset i c j) = slot i (localEdge (phase i.val) c j) := by
  obtain ⟨lt,div,mod⟩ := parts i c j h
  rw [edge,dite_eq_left lt,mod]
  exact congrArg (fun b => slot b (localEdge (phase b.val) c j)) (Fin.ext div)

def cover (hk : 5 ≤ k) : Cover (6*k) where
  count := 2
  len c := stride c * k
  size c := by rcases strides c with h|h <;> rw [h] <;> omega
  edge := edge hk
  loc := location
  index c n h := by
    rw [edge,dite_eq_left h,found _ _ _ (decompose c n h).2]
    simp only [offset,Nat.div_add_mod]
  inverse e c n h := by
    obtain ⟨⟨d,j⟩,hp,eq⟩ := Option.map_eq_some_iff.mp h
    change (d,stride d * (e.val/6) + j) = (c,n) at eq
    cases eq
    let i : Fin k := ⟨e.val/6,by omega⟩
    obtain ⟨lt,he⟩ := recover _ _ hp
    refine ⟨(parts i c j lt).1, (atOffset hk i c j lt).trans ?_⟩
    rw [he]
    apply Fin.ext
    simp [slot,loc,width,i,Nat.mod_lt e.val (by decide : 0 < 6)]
    omega

private theorem phasePrev (odd : k%2 = 1) (i : Fin k) :
    phase (prev i).val = previous (phase i.val) (i.val == 0) := by
  unfold prev
  split <;> rename_i h <;> apply Bool.eq_iff_iff.mpr <;> simp [phase,previous,h] <;> omega

private theorem across (odd : k%2 = 1) (i : Fin k) (c : Fin 2) :
    slot i (prior (phase i.val) (i.val == 0) c 0) =
      slot (prev i) (localEdge (phase (prev i).val) c (stride c - 1)) := by
  rw [phasePrev odd]
  have t : ∀ a s : Bool, ∀ c : Fin 2, 6 ≤ (prior a s c 0).val ∧
      (prior a s c 0).val - 3 = (localEdge (previous a s) c (stride c - 1)).val ∧
      (localEdge (previous a s) c (stride c - 1)).val < 6 := by decide
  obtain ⟨a,b,d⟩ := t (phase i.val) (i.val == 0) c
  apply Fin.ext
  simp only [slot,loc,dite_eq_right (show ¬(prior (phase i.val) (i.val == 0) c 0).val <
    width false from Nat.not_lt.mpr a),dite_eq_left (show (localEdge
    (previous (phase i.val) (i.val == 0)) c (stride c - 1)).val < width false from d), b]

private def succPos (k : Nat) (c : Fin 2) (n : Nat) :=
  if n+1 = stride c * k then 0 else n+1

private theorem joint (odd : k%2 = 1) (i : Fin k) (c : Fin 2) (j : Nat) (h : j < stride c) :
    ∃ n, n < stride c * k ∧ location (slot i (prior (phase i.val) (i.val == 0) c j)) = some (c,n) ∧
      succPos k c n = offset i c j := by
  cases j with
  | zero =>
    rw [across odd]
    have hj : stride c - 1 < stride c := by omega
    refine ⟨_, (parts (prev i) c _ hj).1, found _ _ _ hj, ?_⟩
    unfold succPos offset prev
    split <;> simp only <;> rcases strides c with e|e <;> rw [e] <;> split <;> omega
  | succ j =>
    have hj : j < stride c := by omega
    have hi := (parts i c (j+1) h).1
    refine ⟨offset i c j, (parts i c _ hj).1, ?_, ?_⟩
    · simpa [prior] using found i c j hj
    · unfold offset at hi
      unfold succPos offset
      split <;> omega

private def unused (alt sw : Bool) (d : Fin 9) :=
  if d.val < 6 then pos alt d = none else
    pos (previous alt sw) ⟨d.val-3,by omega⟩ = none

private def turn (alt sw : Bool) (a b d : Fin 9) : Prop :=
  unused alt sw d ∧ ∃ c : Fin 2, ∃ j : Fin 3,
    j.val < stride c ∧ a = prior alt sw c j.val ∧ b = localEdge alt c j.val

private theorem turns : ∀ alt sw : Bool, ∀ s ∈ block sw,
    let a := s.1; let b := s.2.1; let d := s.2.2
    turn alt sw a b d ∨ turn alt sw a d b ∨ turn alt sw b a d ∨
    turn alt sw b d a ∨ turn alt sw d a b ∨ turn alt sw d b a := by
  unfold turn unused
  decide +kernel

private theorem corner (hk : 5 ≤ k) (odd : k%2 = 1) (i : Fin k) (a b d : Fin 9)
    (h : turn (phase i.val) (i.val == 0) a b d) :
    (cover hk).corner (slot i a) (slot i b) (slot i d) := by
  obtain ⟨hd,c,j,hj,rfl,rfl⟩ := h
  obtain ⟨n,hn,hp,eq⟩ := joint odd i c _ hj
  refine ⟨?_,c,n,hn,hp,?_⟩
  · change location (slot i d) = none
    unfold unused at hd
    split at hd
    · next lt => rw [located _ _ lt,hd]; rfl
    · next hi =>
      let e : Fin 9 := ⟨d.val-3,by omega⟩
      have lt : e.val < 6 := by simp [e]; omega
      have he : slot i d = slot (prev i) e := by
        apply Fin.ext
        simp only [slot,loc,dite_eq_right (show ¬d.val < width false from hi),
          dite_eq_left (show e.val < width false from lt)]
        rfl
      rw [he,located _ _ lt,phasePrev odd]
      change pos _ _ = none at hd
      rw [show pos (previous (phase i.val) (i.val == 0)) e = none from hd]
      rfl
  · change location (slot i (localEdge (phase i.val) c j.val)) = some (c,succPos k c n)
    rw [eq,found _ _ _ hj]

private theorem included (i : Fin k) (s : Star 9) (hs : s ∈ block (i.val == 0)) :
    renameStar (slot i) s ∈ flower k := by
  refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨s,?_,rfl⟩⟩
  rw [Bool.true_and]
  exact hs

theorem compatible (hk : 5 ≤ k) (odd : k%2 = 1) : (cover hk).compatible (flower k) := by
  intro s hs
  obtain ⟨i,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  rw [Bool.true_and] at ha
  rcases turns (phase i.val) _ a ha with t|t|t|t|t|t
  · left; exact corner hk odd i _ _ _ t
  · right; left; exact corner hk odd i _ _ _ t
  · right; right; left; exact corner hk odd i _ _ _ t
  · right; right; right; left; exact corner hk odd i _ _ _ t
  · right; right; right; right; left; exact corner hk odd i _ _ _ t
  · right; right; right; right; right; exact corner hk odd i _ _ _ t

theorem follows (hk : 5 ≤ k) (odd : k%2 = 1) : (cover hk).follows (flower k) := by
  intro c n hn
  change Fin 2 at c
  change n < stride c * k at hn
  let q := succPos k c n
  have hq : q < stride c * k := by unfold q succPos; split <;> omega
  obtain ⟨hi,hj⟩ := decompose c q hq
  let i : Fin k := ⟨q/stride c,hi⟩
  let j := q%stride c
  have eq : offset i c j = q := Nat.div_add_mod _ _
  obtain ⟨z,hz,hp,he⟩ := joint odd i c j hj
  have z_eq : z = n := by
    rw [eq] at he
    unfold q succPos at he
    split at he <;> split at he <;> omega
  subst z
  obtain ⟨s,hs,ha,hb⟩ := (point (phase i.val) (i.val == 0) c j hj).2.2
  have prior_eq : edge hk c n = slot i (prior (phase i.val) (i.val == 0) c j) := ((cover hk).inverse _ c n hp).2
  have now_eq : edge hk c q = slot i (localEdge (phase i.val) c j) := by rw [←eq,atOffset _ _ _ _ hj]
  refine ⟨_,included i s hs,?_,?_⟩
  · change edge hk c n ∈ (Cover.edges s).map (slot i)
    rw [prior_eq]
    exact List.mem_map_of_mem ha
  · change edge hk c q ∈ (Cover.edges s).map (slot i)
    rw [now_eq]
    exact List.mem_map_of_mem hb

theorem valid (hk : 5 ≤ k) (odd : k%2 = 1) : (cover hk).valid (flower k) :=
  ⟨compatible hk odd, follows hk odd⟩

theorem oddCount (hk : 5 ≤ k) (odd : k%2 = 1) : (cover hk).oddCount = 2 := by
  change (([0,1] : List (Fin 2)).filter (fun c => stride c * k % 2 == 1)).length = 2
  have a : stride 0 = 1 := rfl
  have b : stride 1 = 3 := rfl
  simp [a,b,show 3*k%2 = 1 by omega, odd]

theorem existsCover (hk : 5 ≤ k) (odd : k%2 = 1) :
    ∃ C : Cover (6*k), C.valid (flower k) ∧ C.oddCount = 2 :=
  ⟨cover hk,valid hk odd,oddCount hk odd⟩

end SnarkRank.Families.FlowerCover
