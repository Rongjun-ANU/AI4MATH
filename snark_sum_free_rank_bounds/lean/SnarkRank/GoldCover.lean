import SnarkRank.Families

/-! A two-factor with two odd circuits in every odd Goldberg ring.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Families.GoldCover
open Bl Colour Ring
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
variable {k : Nat}

/-! Use all three links. The local edge mask is 3826. The three paths
go from s to t via w,v,z, from x to y, and through u. Their final
edges are the links into the next copy. -/

def stride (c : Fin 3) : Nat := if c = 0 then 5 else if c = 1 then 2 else 1
def block : List (Star 15) := cell true false

def localEdge (c : Fin 3) (j : Nat) : Fin 15 :=
  (if c = 0 then [7,6,4,5,9] else if c = 1 then [1,10] else [11]).getD j 0

def prior (c : Fin 3) (j : Nat) : Fin 15 :=
  if j = 0 then ⟨12 + c.val,by omega⟩ else localEdge c (j-1)

def pos (e : Fin 15) : Option (Fin 3 × Nat) :=
  [none,some (1,0),none,none,some (0,2),some (0,3),some (0,1),some (0,0),
   none,some (0,4),some (1,1),some (2,0)].getD e.val none

private theorem strides (c : Fin 3) : stride c = 5 ∨ stride c = 2 ∨ stride c = 1 := by
  decide +revert

private theorem point (c : Fin 3) (j : Nat) (h : j < stride c) :
    (localEdge c j).val < 12 ∧ pos (localEdge c j) = some (c,j) ∧
    ∃ s ∈ block, prior c j ∈ Cover.edges s ∧ localEdge c j ∈ Cover.edges s := by
  have test : ∀ c : Fin 3, ∀ j : Fin 5, j.val < stride c →
      (localEdge c j.val).val < 12 ∧ pos (localEdge c j.val) = some (c,j.val) ∧
      ∃ s ∈ block, prior c j.val ∈ Cover.edges s ∧ localEdge c j.val ∈ Cover.edges s := by
    decide +kernel
  exact test c ⟨j,by have := strides c; omega⟩ h

private theorem recover (e : Fin 15) {c j} (h : pos e = some (c,j)) :
    j < stride c ∧ localEdge c j = e := by
  have test : ∀ e : Fin 15, (match pos e with
    | none => true
    | some (c,j) => decide (j < stride c ∧ localEdge c j = e)) = true := by decide
  simpa [h] using test e

def slot (i : Fin k) (j : Fin 15) : Fin (12*k) := loc true i j
def offset (i : Fin k) (c : Fin 3) (j : Nat) := stride c * i.val + j
def location (e : Fin (12*k)) : Option (Fin 3 × Nat) :=
  (pos ⟨e.val%12,by omega⟩).map fun p => (p.1, stride p.1 * (e.val/12) + p.2)

theorem located (i : Fin k) (j : Fin 15) (h : j.val < 12) :
    location (slot i j) = (pos j).map (fun p => (p.1, offset i p.1 p.2)) := by
  have v : (slot i j).val = 12 * i.val + j.val := by
    simp only [slot,loc,dite_eq_left (show j.val < width true from h)]
    rfl
  have rem : (⟨(slot i j).val%12,by omega⟩ : Fin 15) = j := by apply Fin.ext; simp; omega
  have div : (slot i j).val / 12 = i.val := by omega
  unfold location
  rw [rem,div]
  rfl

private theorem found (i : Fin k) (c : Fin 3) (j : Nat) (h : j < stride c) :
    location (slot i (localEdge c j)) = some (c,offset i c j) := by
  rw [located i _ (point c j h).1,(point c j h).2.1]
  rfl

private theorem decompose (c : Fin 3) (n : Nat) (h : n < stride c * k) :
    n / stride c < k ∧ n % stride c < stride c := by
  rcases strides c with e|e|e <;> rw [e] at h ⊢ <;> omega

private theorem parts (i : Fin k) (c : Fin 3) (j : Nat) (h : j < stride c) :
    offset i c j < stride c * k ∧ offset i c j / stride c = i.val ∧
      offset i c j % stride c = j := by
  unfold offset
  rcases strides c with e|e|e <;> rw [e] at h ⊢ <;> omega

def edge (hk : 5 ≤ k) (c : Fin 3) (n : Nat) : Fin (12*k) :=
  if h : n < stride c * k then
    slot ⟨n/stride c,(decompose c n h).1⟩ (localEdge c (n%stride c))
  else ⟨0,by omega⟩

private theorem atOffset (hk : 5 ≤ k) (i : Fin k) (c : Fin 3) (j : Nat) (h : j < stride c) :
    edge hk c (offset i c j) = slot i (localEdge c j) := by
  obtain ⟨lt,div,mod⟩ := parts i c j h
  rw [edge,dite_eq_left lt,mod]
  exact congrArg (fun b => slot b (localEdge c j)) (Fin.ext div)

def cover (hk : 5 ≤ k) : Cover (12*k) where
  count := 3
  len c := stride c * k
  size c := by rcases strides c with h|h|h <;> rw [h] <;> omega
  edge := edge hk
  loc := location
  index c n h := by
    rw [edge,dite_eq_left h,found _ _ _ (decompose c n h).2]
    simp only [offset,Nat.div_add_mod]
  inverse e c n h := by
    obtain ⟨⟨d,j⟩,hp,eq⟩ := Option.map_eq_some_iff.mp h
    change (d,stride d * (e.val/12) + j) = (c,n) at eq
    cases eq
    let i : Fin k := ⟨e.val/12,by omega⟩
    obtain ⟨lt,he⟩ := recover _ hp
    refine ⟨(parts i c j lt).1, (atOffset hk i c j lt).trans ?_⟩
    rw [he]
    apply Fin.ext
    simp [slot,loc,width,i,Nat.mod_lt e.val (by decide : 0 < 12)]
    omega

private theorem across (i : Fin k) (c : Fin 3) :
    slot i (prior c 0) = slot (prev i) (localEdge c (stride c - 1)) := by
  have t : ∀ c : Fin 3, 12 ≤ (prior c 0).val ∧
      (prior c 0).val - 3 = (localEdge c (stride c - 1)).val ∧
      (localEdge c (stride c - 1)).val < 12 := by decide
  obtain ⟨a,b,d⟩ := t c
  apply Fin.ext
  simp only [slot,loc,dite_eq_right (show ¬(prior c 0).val < width true from Nat.not_lt.mpr a),
    dite_eq_left (show (localEdge c (stride c - 1)).val < width true from d), b]

private def succPos (k : Nat) (c : Fin 3) (n : Nat) :=
  if n+1 = stride c * k then 0 else n+1

private theorem joint (i : Fin k) (c : Fin 3) (j : Nat) (h : j < stride c) :
    ∃ n, n < stride c * k ∧ location (slot i (prior c j)) = some (c,n) ∧
      succPos k c n = offset i c j := by
  cases j with
  | zero =>
    rw [across]
    have hj : stride c - 1 < stride c := by omega
    refine ⟨_, (parts (prev i) c _ hj).1, found _ _ _ hj, ?_⟩
    unfold succPos offset prev
    split <;> simp only <;> rcases strides c with e|e|e <;> rw [e] <;> split <;> omega
  | succ j =>
    have hj : j < stride c := by omega
    have hi := (parts i c (j+1) h).1
    refine ⟨offset i c j, (parts i c _ hj).1, ?_, ?_⟩
    · simpa [prior] using found i c j hj
    · unfold offset at hi
      unfold succPos offset
      split <;> omega

private def turn (a b d : Fin 15) : Prop :=
  d.val < 12 ∧ pos d = none ∧ ∃ c : Fin 3, ∃ j : Fin 5,
    j.val < stride c ∧ a = prior c j.val ∧ b = localEdge c j.val

private theorem turns : ∀ s ∈ block, let a := s.1; let b := s.2.1; let d := s.2.2
    turn a b d ∨ turn a d b ∨ turn b a d ∨ turn b d a ∨ turn d a b ∨ turn d b a := by
  unfold turn
  decide +kernel

private theorem corner (hk : 5 ≤ k) (i : Fin k) (a b d : Fin 15) (h : turn a b d) :
    (cover hk).corner (slot i a) (slot i b) (slot i d) := by
  obtain ⟨hd,hpd,c,j,hj,rfl,rfl⟩ := h
  obtain ⟨n,hn,hp,eq⟩ := joint i c _ hj
  refine ⟨?_,c,n,hn,hp,?_⟩
  · change location (slot i d) = none
    rw [located _ _ hd,hpd]
    rfl
  · change location (slot i (localEdge c j.val)) = some (c,succPos k c n)
    rw [eq,found _ _ _ hj]

private theorem included (i : Fin k) (s : Star 15) (hs : s ∈ block) :
    renameStar (slot i) s ∈ gold k := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨s,hs,rfl⟩⟩

theorem compatible (hk : 5 ≤ k) : (cover hk).compatible (gold k) := by
  intro s hs
  obtain ⟨i,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  rcases turns a ha with t|t|t|t|t|t
  · left; exact corner hk i _ _ _ t
  · right; left; exact corner hk i _ _ _ t
  · right; right; left; exact corner hk i _ _ _ t
  · right; right; right; left; exact corner hk i _ _ _ t
  · right; right; right; right; left; exact corner hk i _ _ _ t
  · right; right; right; right; right; exact corner hk i _ _ _ t

theorem follows (hk : 5 ≤ k) : (cover hk).follows (gold k) := by
  intro c n hn
  change Fin 3 at c
  change n < stride c * k at hn
  let q := succPos k c n
  have hq : q < stride c * k := by unfold q succPos; split <;> omega
  obtain ⟨hi,hj⟩ := decompose c q hq
  let i : Fin k := ⟨q/stride c,hi⟩
  let j := q%stride c
  have eq : offset i c j = q := Nat.div_add_mod _ _
  obtain ⟨z,hz,hp,he⟩ := joint i c j hj
  have z_eq : z = n := by
    rw [eq] at he
    unfold q succPos at he
    split at he <;> split at he <;> omega
  subst z
  obtain ⟨s,hs,ha,hb⟩ := (point c j hj).2.2
  have prior_eq : edge hk c n = slot i (prior c j) := ((cover hk).inverse _ c n hp).2
  have now_eq : edge hk c q = slot i (localEdge c j) := by rw [←eq,atOffset _ _ _ _ hj]
  refine ⟨_,included i s hs,?_,?_⟩
  · change edge hk c n ∈ (Cover.edges s).map (slot i)
    rw [prior_eq]
    exact List.mem_map_of_mem ha
  · change edge hk c q ∈ (Cover.edges s).map (slot i)
    rw [now_eq]
    exact List.mem_map_of_mem hb

theorem valid (hk : 5 ≤ k) : (cover hk).valid (gold k) :=
  ⟨compatible hk, follows hk⟩

theorem oddCount (hk : 5 ≤ k) (odd : k%2 = 1) : (cover hk).oddCount = 2 := by
  change (([0,1,2] : List (Fin 3)).filter (fun c => stride c * k % 2 == 1)).length = 2
  have a : stride 0 = 5 := rfl
  have b : stride 1 = 2 := rfl
  have d : stride 2 = 1 := rfl
  simp [a,b,d,show 5*k%2 = 1 by omega, show 2*k%2 = 0 by omega, odd]

theorem existsCover (hk : 5 ≤ k) (odd : k%2 = 1) :
    ∃ C : Cover (12*k), C.valid (gold k) ∧ C.oddCount = 2 :=
  ⟨cover hk,valid hk,oddCount hk odd⟩

end SnarkRank.Families.GoldCover
