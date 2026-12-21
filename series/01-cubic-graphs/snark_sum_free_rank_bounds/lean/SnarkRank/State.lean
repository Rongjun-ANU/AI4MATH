import SnarkRank.PackedRows
/-! Agreement with the original enumeration on lists and dense arrays.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search.Legacy
open HomologicalSnark Presentation Census
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {i n d m r s t v : Nat} {ker rp w xs : List Nat} {cs : Code}
  {b : Array Bool} {a : Entry} {f : Frame m} {fs : List (BitVec m)} {G : Presentation m}

/-- Invariant of Engine.visit. The representatives are in numerical
image order and the explicit kill list spans the entire current kernel. -/
structure State (b : Array Bool) (i s : Nat) (ker rp : List Nat) (cs : Code) (w : List Nat) : Prop where
  cols : ∀ p ∈ cs, p.1 < i ∧ p.2 < 2^s
  small : ∀ z ∈ rp, z < 2^i
  order : rp.map (act cs) = List.range (2^s)
  clear : ∀ z, z < 2^i → act cs z = 0 → z ∈ ker ∧ b[z]! = false
  inside : ∀ z ∈ w, z < 2^i ∧ act cs z = 0
  generate : ∀ g : Nat → Nat, Linear g → (∀ z ∈ w, g z = 0) →
    ∀ z, z < 2^i → act cs z = 0 → g z = 0

theorem initial (zero : b[0]! = false) : State b 0 0 [0] [0] [] [] := by
  refine ⟨by simp,by simp,by decide,?_,by simp,?_⟩
  · intro z h _
    have : z = 0 := by simp at h; omega
    simp [this,zero]
  · intro g l _ z h _
    rw [show z = 0 by simp at h; omega,l.zero]

theorem low (hx : t < 2^i) (cs : Code) (v : Nat) :
    act ((i,v)::cs) t = act cs t := by simp [act,Nat.testBit_lt_two_pow hx]

theorem tailZero (h : ∀ p ∈ cs, p.1 < i) : act cs (2^i) = 0 := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    obtain ⟨k,u⟩ := p
    have a : k < i := h _ List.mem_cons_self
    simp [act,Nat.testBit_two_pow_of_ne (Ne.symm (Nat.ne_of_lt a)),
      ih (fun _ he => h _ (List.mem_cons_of_mem _ he))]

theorem State.high (h : State b i s ker rp cs w) (hx : t < 2^i) (v : Nat) :
    act ((i,v)::cs) (2^i ^^^ t) = v ^^^ act cs t := by
  rw [linearAct,low hx]
  simp [act,Nat.testBit_two_pow_self,tailZero (cs:=cs) (i:=i) (fun _ m => (h.cols _ m).1)]

theorem State.bnd (h : State b i s ker rp cs w) : Bounded (act cs) s :=
  boundedAct fun _ he => (h.cols _ he).2

theorem State.len (h : State b i s ker rp cs w) : rp.length = 2^s := by
  simpa using congrArg List.length h.order

theorem injective {α β : Type} {l : List α} {f : α → β} (n : (l.map f).Nodup)
    {x y} (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,k,rfl⟩ := List.mem_iff_getElem.mp hy
  have eq : i = j := n.getElem_inj (hi:=by simpa using h) (hj:=by simpa using k) |>.mp
    (by simpa using e)
  subst j
  rfl

theorem State.inj (h : State b i s ker rp cs w) (ht : t ∈ rp) (hv : v ∈ rp)
    (eq : act cs t = act cs v) : t = v := by
  have nd : (rp.map (act cs)).Nodup := h.order.symm ▸ List.nodup_range
  exact injective nd ht hv eq

theorem State.extendFree (h : State b i s ker rp cs w) :
    State b (i+1) (s+1) ker (extend rp (2^i)) ((i,2^s)::cs) w := by
  have no (y) (hy : y < 2^i) : act ((i,2^s)::cs) (2^i ^^^ y) ≠ 0 := by
    rw [h.high hy]
    exact fun e => Nat.ne_of_gt (h.bnd _) (xorZero.mp e)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨Nat.lt_succ_self _,nextPower _⟩
    exact ⟨Nat.lt_succ_of_lt (h.cols _ hp).1,low_succ (h.cols _ hp).2⟩
  · intro x hx
    rcases List.mem_append.mp hx with m|m
    · exact low_succ (h.small _ m)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    exact Nat.xor_lt_two_pow (nextPower _) (low_succ (h.small _ hz))
  · rw [extend,List.map_append,List.map_map]
    have left : rp.map (act ((i,2^s)::cs)) = rp.map (act cs) :=
      List.map_congr_left fun _ hx => low (h.small _ hx) _ _
    have right : rp.map (act ((i,2^s)::cs) ∘ (2^i ^^^ ·)) =
        (rp.map (act cs)).map (2^s + ·) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x hx
      exact (h.high (h.small _ hx) _).trans (Packed.high (h.bnd _))
    rw [left,right,h.order,Nat.pow_succ,Nat.mul_two,List.range_add]
  · intro z hz eq
    rcases splitBit hz with l|⟨y,hy,rfl⟩
    · rw [low l] at eq; exact h.clear _ l eq
    exact (no _ hy eq).elim
  · intro z hz
    obtain ⟨l,e⟩ := h.inside _ hz
    exact ⟨low_succ l,(low l _ _).trans e⟩
  · intro g lg k z hz eq
    rcases splitBit hz with l|⟨y,hy,rfl⟩
    · rw [low l] at eq; exact h.generate g lg k _ l eq
    exact (no _ hy eq).elim

theorem State.extendDep (h : State b i s ker rp cs w) (ht : t ∈ rp)
    (ok : (ker.any (fun k => b[2^i ^^^ t ^^^ k]!)) = false) :
    State b (i+1) s (extend ker (2^i ^^^ t)) rp ((i,act cs t)::cs) ((2^i ^^^ t)::w) := by
  have l := h.small t ht
  have de (y) (hy : y < 2^i) (eq : act ((i,act cs t)::cs) (2^i ^^^ y) = 0) :
      act cs (t ^^^ y) = 0 := by rw [linearAct,← h.high hy]; exact eq
  refine ⟨?_,fun _ hz => low_succ (h.small _ hz),?_,?_,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨Nat.lt_succ_self _,h.bnd _⟩
    exact ⟨Nat.lt_succ_of_lt (h.cols _ hp).1,(h.cols _ hp).2⟩
  · exact Eq.trans (List.map_congr_left (g:=act cs) fun _ hx => low (h.small _ hx) _ _) h.order
  · intro z hz eq
    rcases splitBit hz with lt|⟨y,hy,rfl⟩
    · rw [low lt] at eq
      exact ⟨List.mem_append_left _ (h.clear _ lt eq).1,(h.clear _ lt eq).2⟩
    have mem := (h.clear _ (Nat.xor_lt_two_pow l hy) (de _ hy eq)).1
    have e : 2^i ^^^ t ^^^ (t ^^^ y) = 2^i ^^^ y := by rw [Nat.xor_assoc,← Nat.xor_assoc t]; simp
    refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,e⟩),?_⟩
    apply Bool.eq_false_iff.mpr
    intro p
    exact Bool.eq_false_iff.mp ok (List.any_eq_true.mpr ⟨_,mem,by rwa [e]⟩)
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨Nat.xor_lt_two_pow (nextPower _) (low_succ l),by rw [h.high l,Nat.xor_self]⟩
    obtain ⟨lt,e⟩ := h.inside _ hz
    exact ⟨low_succ lt,(low lt _ _).trans e⟩
  · intro g lg k z hz eq
    have u := h.generate g lg (fun _ hz => k _ (List.mem_cons_of_mem _ hz))
    rcases splitBit hz with lt|⟨y,hy,rfl⟩
    · rw [low lt] at eq; exact u _ lt eq
    have e := k _ List.mem_cons_self
    rw [lg,xorZero] at e
    rw [lg,e,← lg]
    exact u _ (Nat.xor_lt_two_pow l hy) (de _ hy eq)
