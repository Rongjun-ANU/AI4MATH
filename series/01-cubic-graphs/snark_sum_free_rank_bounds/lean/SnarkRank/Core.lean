import Std

/-!
Binary edge-vector spaces, sum-free quotients, and finite lower bounds.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026.
-/
namespace SnarkRank

structure Model (α : Type) where
  plus : α → α → α
  cycle : α → Prop
  factor : α → Prop

namespace Model
variable {α β : Type} {r d : Nat} (G : Model α)

/-- Evaluation outside the cycle space is irrelevant. On the cycle space
additivity is precisely linearity over F2. -/
def Linear (f : α → BitVec r) : Prop :=
  ∀ x y, G.cycle x → G.cycle y → f (G.plus x y) = f x ^^^ f y

def Free (f : α → BitVec r) : Prop :=
  ∀ a b c, G.factor a → G.factor b → G.factor c → f a ^^^ f b ^^^ f c ≠ 0

def Admits (r : Nat) : Prop := ∃ f : α → BitVec r, G.Linear f ∧ G.Free f
def HasRank (r : Nat) : Prop := 0 < r ∧ G.Admits r ∧ ∀ d, G.Admits d → r ≤ d
def Forbidden (v : α) : Prop := ∃ a b c, G.factor a ∧ G.factor b ∧ G.factor c ∧
  G.plus (G.plus a b) c = v
def Regular : Prop := (∀ x, G.factor x → G.cycle x) ∧
  (∀ x y, G.cycle x → G.cycle y → G.cycle (G.plus x y))

theorem free_iff (f : α → BitVec r) :
    G.Free f ↔ (∀ a, G.factor a → f a ≠ 0) ∧
    (∀ a b c, G.factor a → G.factor b → G.factor c → f a ^^^ f b ≠ f c) := by
  constructor
  · intro h
    exact ⟨fun a ha hz => h a a a ha ha ha (by simp [hz]),
      fun a b c ha hb hc he => h a b c ha hb hc (by rw [he,BitVec.xor_self]; rfl)⟩
  · exact fun h a b c ha hb hc he => h.2 a b c ha hb hc (BitVec.xor_eq_zero_iff.mp he)

theorem kernel_criterion (reg : G.Regular) {f : α → BitVec r} (lin : G.Linear f) :
    G.Free f ↔ ∀ v, G.Forbidden v → f v ≠ 0 := by
  have three (a b c : α) (ha : G.factor a) (hb : G.factor b) (hc : G.factor c) :
      f (G.plus (G.plus a b) c) = f a ^^^ f b ^^^ f c := by
    rw [lin _ _ (reg.2 _ _ (reg.1 _ ha) (reg.1 _ hb)) (reg.1 _ hc),
        lin _ _ (reg.1 _ ha) (reg.1 _ hb)]
  constructor
  · rintro h _ ⟨a,b,c,ha,hb,hc,rfl⟩
    rw [three a b c ha hb hc]
    exact h a b c ha hb hc
  · intro h a b c ha hb hc
    rw [← three a b c ha hb hc]
    exact h _ ⟨a,b,c,ha,hb,hc,rfl⟩

theorem no_quotient (reg : G.Regular) (z : α) (hz : G.cycle z) (zz : G.plus z z = z)
    (h : G.Forbidden z) : ¬G.Admits r := by
  rintro ⟨f,lin,free⟩
  have eq := lin z z hz hz
  rw [zz, BitVec.xor_self] at eq
  exact (G.kernel_criterion reg lin).mp free z h eq

theorem pull (H : Model β) (T : α → β)
    (cy : ∀ x, G.cycle x → H.cycle (T x))
    (fac : ∀ x, G.factor x → H.factor (T x))
    (lin : ∀ x y, G.cycle x → G.cycle y → T (G.plus x y) = H.plus (T x) (T y)) :
    H.Admits r → G.Admits r := by
  rintro ⟨f,fl,fs⟩
  refine ⟨f ∘ T, ?_, fun a b c ha hb hc => fs _ _ _ (fac _ ha) (fac _ hb) (fac _ hc)⟩
  intro x y hx hy
  simp only [Function.comp_apply, lin x y hx hy, fl _ _ (cy _ hx) (cy _ hy)]

theorem bits_le (f : BitVec d → BitVec r) (inj : ∀ a b, f a = f b → a = b) :
    d ≤ r := by
  let vs := (List.range (2^d)).map fun i => f (BitVec.ofNat d i)
  have nd : vs.Nodup := by
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp_of_mem
    intro i j hi hj ne eq
    apply ne
    have same := congrArg BitVec.toNat (inj _ _ eq)
    simpa [Nat.mod_eq_of_lt (List.mem_range.mp hi),Nat.mod_eq_of_lt (List.mem_range.mp hj)] using same
  let targets := List.ofFn fun i : Fin (2^r) => BitVec.ofFin i
  have inc : vs ⊆ targets := fun v _ => List.mem_ofFn.mpr ⟨v.toFin,rfl⟩
  have bound : 2^d ≤ 2^r := by simpa [vs,targets] using nd.length_le_of_subset inc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

/-- On a saturated subspace every admissible quotient is injective. -/
theorem saturated (reg : G.Regular) (w : BitVec d → α)
    (cy : ∀ i, G.cycle (w i)) (add : ∀ i j, w (i ^^^ j) = G.plus (w i) (w j))
    (sat : ∀ i, i ≠ 0 → G.Forbidden (w i)) (ok : G.Admits r) : d ≤ r := by
  obtain ⟨f,lin,free⟩ := ok
  apply bits_le (fun i => f (w i))
  intro a b eq
  apply BitVec.xor_eq_zero_iff.mp
  apply Classical.byContradiction
  intro hn
  apply (G.kernel_criterion reg lin).mp free _ (sat (a ^^^ b) hn)
  rw [add,lin _ _ (cy a) (cy b), eq,BitVec.xor_self]
  rfl

/-- In the exceptional base graph, the allowed nonzero differences in
the six-dimensional test space form a sum-free set. A fibre has size at most
two. Encoding its member by one extra bit gives the sharp bound. -/
theorem nearSaturated (reg : G.Regular) (w : BitVec d → α)
    (cy : ∀ i, G.cycle (w i)) (add : ∀ i j, w (i ^^^ j) = G.plus (w i) (w j))
    (hole : BitVec d → Prop)
    (sat : ∀ i, i ≠ 0 → ¬hole i → G.Forbidden (w i))
    (sf : ∀ a b, hole a → hole b → ¬hole (a ^^^ b)) (ok : G.Admits r) : d ≤ r + 1 := by
  classical
  obtain ⟨f,lin,free⟩ := ok
  let g := fun i => f (w i)
  have diff (a b) (ne : a ≠ b) (he : g a = g b) : hole (a ^^^ b) := by
    apply Classical.byContradiction
    intro hn
    apply (G.kernel_criterion reg lin).mp free _ (sat _ (fun e => ne (BitVec.xor_eq_zero_iff.mp e)) hn)
    rw [add,lin _ _ (cy a) (cy b), show f (w a) = f (w b) from he,BitVec.xor_self]
    rfl
  let vs := (List.range (2^d)).map fun i =>
    let a := BitVec.ofNat d i
    (g a,decide (∃ b, b.toNat < a.toNat ∧ g b = g a))
  have noThree (a b c : BitVec d) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
      (e : g a = g b) (e' : g b = g c) : False := by
    apply sf _ _ (diff _ _ ab e) (diff _ _ bc e')
    rw [BitVec.xor_assoc,← BitVec.xor_assoc b,BitVec.xor_self,BitVec.zero_xor]
    exact diff _ _ ac (e.trans e')
  have nd : vs.Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j hi hj lt he
    let a := BitVec.ofNat d i
    let b := BitVec.ofNat d j
    have ab : a.toNat < b.toNat := by
      simpa [a,b,Nat.mod_eq_of_lt (List.mem_range.mp hi),Nat.mod_eq_of_lt (List.mem_range.mp hj)] using lt
    have ge : g a = g b := congrArg Prod.fst he
    have same : decide (∃ c : BitVec d, c.toNat < a.toNat ∧ g c = g a) =
        decide (∃ c : BitVec d, c.toNat < b.toNat ∧ g c = g b) := congrArg Prod.snd he
    have hc := of_decide_eq_true (same.trans (decide_eq_true (show ∃ c : BitVec d,
        c.toNat < b.toNat ∧ g c = g b from ⟨a,ab,ge⟩)))
    obtain ⟨c,ca,eq⟩ := hc
    exact noThree c a b (by intro h; have := congrArg BitVec.toNat h; omega) (by intro h; have := congrArg BitVec.toNat h; omega) (by intro h; have := congrArg BitVec.toNat h; omega) eq ge
  let targets := (List.ofFn fun i : Fin (2^r) => (BitVec.ofFin i,false)) ++
    (List.ofFn fun i : Fin (2^r) => (BitVec.ofFin i,true))
  have inc : vs ⊆ targets := by
    rintro ⟨x,b⟩ _
    cases b
    · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨x.toFin,rfl⟩)
    · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨x.toFin,rfl⟩)
  have bound : 2^d ≤ 2^(r+1) := by simpa [vs,targets,Nat.pow_succ,Nat.mul_two] using nd.length_le_of_subset inc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

end Model
end SnarkRank
