import HomologicalSnark.TaitColouring

/-! A direct check of the absence of a Tait colouring in the dot products.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Dots

variable {m : Nat}

private def bit (i : Nat) : Nat := 1 <<< i

private def mask (s : Star m) := bit s.1.val ||| bit s.2.1.val ||| bit s.2.2.val

private def pairs (s : Star m) : List (Nat × Nat) :=
  let a := bit s.1.val
  let b := bit s.2.1.val
  let c := bit s.2.2.val
  [(a,b),(a,c),(b,a),(b,c),(c,a),(c,b)]

/-- The two masks record the first two colours on the edges visited so far.
The third colour is implicit. -/
private def extend : List (Star m) → Nat → Nat → Nat → Bool
  | [],_,_,_ => true
  | s::ss,seen,x,y =>
    let d := mask s
    let a := x &&& d
    let b := y &&& d
    (pairs s).any fun t =>
      a == t.1 &&& seen && b == t.2 &&& seen &&
        extend ss (seen ||| d) (x ||| t.1) (y ||| t.2)

def blocked : List (Star m) → Bool
  | [] => false
  | s::ss => !(extend ss (mask s) (bit s.1.val) (bit s.2.1.val))

private def Fit (c : Nat → Fin 3) (r : Fin 3) (known x : Nat) :=
  ∀ i : Nat, x.testBit i = (known.testBit i && decide (c i = r))

private def ProperAt (c : Nat → Fin 3) (s : Star m) :=
  c s.1.val ≠ c s.2.1.val ∧ c s.1.val ≠ c s.2.2.val ∧ c s.2.1.val ≠ c s.2.2.val

variable {c : Nat → Fin 3} {r g : Fin 3} {u v x y : Nat}

private theorem agrees (a : Fit c r u x) (b : Fit c r v y) : x &&& v = y &&& u := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and,a i,b i]
  ac_rfl

private theorem combine (a : Fit c r u x) (b : Fit c r v y) :
    Fit c r (u ||| v) (x ||| y) := by
  intro i
  rw [Nat.testBit_or,Nat.testBit_or,a i,b i]
  cases decide (c i = r) <;> simp

private theorem fit_bit (s : Star m) (ok : ProperAt c s) (j : Nat)
    (mem : j = s.1.val ∨ j = s.2.1.val ∨ j = s.2.2.val)
    (val : c j = r) : Fit c r (mask s) (bit j) := by
  intro i
  simp only [mask,bit,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_or,
    Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro e
    subst i
    exact ⟨by grind,val⟩
  unfold ProperAt at ok
  grind

private def reorder (a b d r g : Fin 3) := decide
  (a ≠ b → a ≠ d → b ≠ d → r ≠ g →
    (a = r ∧ b = g) ∨ (a = r ∧ d = g) ∨ (b = r ∧ a = g) ∨
    (b = r ∧ d = g) ∨ (d = r ∧ a = g) ∨ (d = r ∧ b = g))

private theorem reorder_ok : ∀ a b d r g, reorder a b d r g = true := by decide +kernel

private theorem prescribed (s : Star m) (ok : ProperAt c s) (ne : r ≠ g) :
    ∃ e ∈ pairs s, Fit c r (mask s) e.1 ∧ Fit c g (mask s) e.2 := by
  have perm : ∀ a b d r g : Fin 3, a ≠ b → a ≠ d → b ≠ d → r ≠ g →
      (a = r ∧ b = g) ∨ (a = r ∧ d = g) ∨ (b = r ∧ a = g) ∨
      (b = r ∧ d = g) ∨ (d = r ∧ a = g) ∨ (d = r ∧ b = g) := by
    intro a b d u v
    exact of_decide_eq_true (reorder_ok a b d u v)
  have a {j : Fin 3} := fit_bit (r := j) s ok s.1.val (.inl rfl)
  have b {j : Fin 3} := fit_bit (r := j) s ok s.2.1.val (.inr (.inl rfl))
  have d {j : Fin 3} := fit_bit (r := j) s ok s.2.2.val (.inr (.inr rfl))
  rcases perm _ _ _ _ _ ok.1 ok.2.1 ok.2.2 ne with
    ⟨ar,bg⟩|⟨ar,dg⟩|⟨br,ag⟩|⟨br,dg⟩|⟨dr,ag⟩|⟨dr,bg⟩
  · exact ⟨(bit s.1.val,bit s.2.1.val),by simp [pairs],a ar,b bg⟩
  · exact ⟨(bit s.1.val,bit s.2.2.val),by simp [pairs],a ar,d dg⟩
  · exact ⟨(bit s.2.1.val,bit s.1.val),by simp [pairs],b br,a ag⟩
  · exact ⟨(bit s.2.1.val,bit s.2.2.val),by simp [pairs],b br,d dg⟩
  · exact ⟨(bit s.2.2.val,bit s.1.val),by simp [pairs],d dr,a ag⟩
  exact ⟨(bit s.2.2.val,bit s.2.1.val),by simp [pairs],d dr,b bg⟩

private theorem complete (ss : List (Star m)) (proper : ∀ s ∈ ss, ProperAt c s)
    (ne : r ≠ g) (a : Fit c r u x) (b : Fit c g u y) : extend ss u x y = true := by
  induction ss generalizing u x y with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨t,ht,p,q⟩ := prescribed s (proper s List.mem_cons_self) ne
    simp only [extend,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
    exact ⟨t,ht,⟨agrees a p,agrees b q⟩,ih (fun d hd => proper d (List.mem_cons_of_mem _ hd))
      (combine a p) (combine b q)⟩

/-- A single ordering of some stars is enough for a negative certificate.
The three colours are normalized on the first visited star. -/
theorem blocked_sound {P : Presentation m} {ss : List (Star m)}
    (sub : ss ⊆ P.stars) (no : blocked ss = true) : ¬ TaitColorable P := by
  rintro ⟨paint,proper⟩
  let c := fun i => if hi : i < m then paint ⟨i,hi⟩ else 0
  have h (s) (hs : s ∈ ss) : ProperAt c s := by
    simpa [ProperAt,c] using proper s (sub hs)
  cases ss with
  | nil => contradiction
  | cons s ss =>
    have ok := h s List.mem_cons_self
    have yes := complete ss (fun d hd => h d (List.mem_cons_of_mem _ hd)) ok.1
      (fit_bit s ok _ (.inl rfl) rfl) (fit_bit s ok _ (.inr (.inl rfl)) rfl)
    simp [blocked,yes] at no

end HomologicalSnark.Dots
