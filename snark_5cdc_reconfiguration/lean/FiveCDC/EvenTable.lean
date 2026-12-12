-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.CutBounds
import FiveCDC.Cubic
namespace FiveCDC.Graph
open Parallel
variable {n m k : Nat} {L : Stars (Fin n) (Fin m)}

-- A non-tree edge is free. Each remaining bit is forced by lower-ranked bits.
structure Basis (n m k : Nat) where
  free : Fin k → Fin m
  rank : Fin m → Nat
  pivot : Fin m → Fin n
  row : Fin m → Nat

def Basis.ok (B : Basis n m k) (L : Stars (Fin n) (Fin m)) :=
  (∀ i, B.row (B.free i) = col k i) ∧
  (∀ v, B.row (L v 0) ^^^ B.row (L v 1) ^^^ B.row (L v 2) = 0) ∧
  ∀ e, (∃ i, B.free i = e) ∨
    ∃ i : Port, L (B.pivot e) i = e ∧
      ∀ j, j ≠ i → B.rank (L (B.pivot e) j) < B.rank e
instance (B : Basis n m k) (L : Stars (Fin n) (Fin m)) : Decidable (B.ok L) :=
  by unfold Basis.ok; infer_instance
def Basis.word (B : Basis n m k) (r : Nat) : Bits (Fin m) := fun e => (B.row e).testBit r

variable {B : Basis n m k}
theorem Basis.ok.even (h : B.ok L) (r : Nat) : (code L).even (B.word r) := by
  intro v
  have a := congrArg (fun z : Nat => z.testBit r) (h.2.1 v)
  simp only [Nat.testBit_xor,Nat.zero_testBit] at a
  exact a

theorem Basis.ok.unique (h : B.ok L) {x : Bits (Fin m)} (ev : (code L).even x)
    (q : ∀ i, x (B.free i) = false) : x = zeroB := by
  have a (d : Nat) (e : Fin m) (t : B.rank e < d) : x e = false := by
    induction d generalizing e with
    | zero => omega
    | succ d ih =>
      rcases h.2.2 e with ⟨i,rfl⟩|⟨i,g,w⟩
      · exact q i
      have z (j) (l : j ≠ i) : x (L (B.pivot e) j) = false := ih _ (by have := w j l; omega)
      have b := ev (B.pivot e)
      fin_cases i
      · change L (B.pivot e) 0 = e at g; rw [g,z 1 (by decide),z 2 (by decide)] at b; simpa using b
      · change L (B.pivot e) 1 = e at g; rw [g,z 0 (by decide),z 2 (by decide)] at b; simpa using b
      · change L (B.pivot e) 2 = e at g; rw [g,z 0 (by decide),z 1 (by decide)] at b; simpa using b
  exact funext fun e => a _ e (Nat.lt_succ_self _)

theorem Basis.ok.exhaust (h : B.ok L) {x : Bits (Fin m)} (ev : (code L).even x) :
    ∃ r < 2^k, B.word r = x := by
  obtain ⟨r,w,s⟩ := all_rows k (fun i => x (B.free i))
  have z := h.unique ((code L).plus (h.even r) ev)
    (fun i => by simp only [addB,Basis.word,h.1,s,Bool.xor_self])
  refine ⟨r,w,funext fun i => ?_⟩
  exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ (congrFun z i)

def girthTest (B : Basis n m k) (g : Nat) : Bool :=
  let a := atleast (2^k) 1 B.row
  (a &&& atleast (2^k) g B.row) == a
theorem girth_lower {g : Nat} (d : B.ok L) (t : girthTest B g = true) (x : Bits (Fin m))
    (h : Circuit (code L) x) : g ≤ number x := by
  obtain ⟨r,w,rfl⟩ := d.exhaust h.1
  have z : 1 ≤ number (B.word r) := by
    obtain ⟨e,q⟩ := witness h.2.1
    rw [number_card,Finset.one_le_card]; exact ⟨e,by simp [q]⟩
  have a := (atleast_spec w 1 B.row).mpr z
  have e : atleast (2^k) 1 B.row &&& atleast (2^k) g B.row = atleast (2^k) 1 B.row := eq_of_beq t
  have f := congrArg (fun j : Nat => j.testBit r) e
  simp only [Nat.testBit_and,a,Bool.true_and] at f
  exact (atleast_spec w g B.row).mp f

-- One matching is the complement of a spanning even support.
def Spanning (L : Stars (Fin n) (Fin m)) (x : Bits (Fin m)) :=
  (code L).even x ∧ ∀ v, (x (L v 0) || x (L v 1) || x (L v 2)) = true

def pmMask (L : Stars (Fin n) (Fin m)) (B : Basis n m k) :=
  List.foldr (fun v a => (B.row (L v 0) ||| B.row (L v 1) ||| B.row (L v 2)) &&& a)
    (ones (2^k)) (List.finRange n)
theorem pm_iff (B : Basis n m k) (L : Stars (Fin n) (Fin m)) (r : Nat) :
    (pmMask L B).testBit r = true ↔ r < 2^k ∧
    ∀ v, (B.word r (L v 0) || B.word r (L v 1) || B.word r (L v 2)) = true := by
  have e (l : List (Fin n)) :
      (List.foldr (fun v a => (B.row (L v 0) ||| B.row (L v 1) ||| B.row (L v 2)) &&& a)
        (ones (2^k)) l).testBit r = true ↔ r < 2^k ∧
      ∀ v ∈ l, (B.word r (L v 0) || B.word r (L v 1) || B.word r (L v 2)) = true := by
    induction l with
    | nil => simp [bit_ones]
    | cons a l ih =>
      rw [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true,ih]
      simp only [Nat.testBit_or,Basis.word,List.forall_mem_cons]
      tauto
  simpa [pmMask] using e (List.finRange n)

def flags (l : List Nat) := List.foldr (fun j a => ((1:Nat) <<< j) ||| a) 0 l
theorem flags_iff (l : List Nat) (r : Nat) : (flags l).testBit r = true ↔ r ∈ l := by
  induction l with
  | nil => simp [flags]
  | cons a l ih =>
    rw [show flags (a::l) = ((1:Nat) <<< a) ||| flags l from rfl,Nat.testBit_or,Bool.or_eq_true,ih]
    simp [Nat.one_shiftLeft,Nat.testBit_two_pow,eq_comm]

variable {s : Nat} {p : Fin s → Nat}
def PMTest (L : Stars (Fin n) (Fin m)) (B : Basis n m k) (p : Fin s → Nat) :=
  pmMask L B = flags ((List.finRange s).map p) ∧
  (∀ i j, i ≠ j → ∃ e, B.word (p i) e ≠ B.word (p j) e) ∧
  ∀ i j, ∃ e, B.word (p i) e = false ∧ B.word (p j) e = false
instance (L : Stars (Fin n) (Fin m)) (B : Basis n m k) (p : Fin s → Nat) :
    Decidable (PMTest L B p) := by unfold PMTest; infer_instance

theorem enumerate_pm (d : B.ok L) (h : PMTest L B p) (x : Bits (Fin m)) :
    Spanning L x ↔ ∃ i, B.word (p i) = x := by
  constructor
  · rintro ⟨e,a⟩
    obtain ⟨r,w,rfl⟩ := d.exhaust e
    have g := (pm_iff B L r).mpr ⟨w,a⟩
    rw [h.1,flags_iff] at g
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp g
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨d.even _,((pm_iff B L (p i)).mp ?_).2⟩
    rw [h.1,flags_iff]; exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

noncomputable def pmEquiv (d : B.ok L) (h : PMTest L B p) : Fin s ≃ {x // Spanning L x} := by
  apply Equiv.ofBijective (fun i => ⟨_,(enumerate_pm d h _).mpr ⟨i,rfl⟩⟩)
  constructor
  · intro i j e
    have a : B.word (p i) = B.word (p j) := congrArg Subtype.val e
    by_contra u
    obtain ⟨t,b⟩ := h.2.1 i j u
    exact b (congrFun a t)
  · rintro ⟨x,g⟩
    obtain ⟨i,rfl⟩ := (enumerate_pm d h x).mp g
    exact ⟨i,rfl⟩

theorem no_tait (d : B.ok L) (h : PMTest L B p) : ¬ Colorable L 3 := by
  rintro ⟨f,a⟩
  let x (i : Port) (e : Fin m) := decide (f e ≠ i)
  have q (i : Port) : Spanning L (x i) := by
    have r (v : Fin n) := (show ∀ a b c i : Port, a ≠ b → a ≠ c → b ≠ c →
        (decide (a ≠ i) ^^ decide (b ≠ i) ^^ decide (c ≠ i)) = false ∧
        (decide (a ≠ i) || decide (b ≠ i) || decide (c ≠ i)) = true by decide)
      (f (L v 0)) (f (L v 1)) (f (L v 2)) i ((a v).ne (by decide)) ((a v).ne (by decide))
        ((a v).ne (by decide))
    exact ⟨fun v => (r v).1,fun v => (r v).2⟩
  obtain ⟨i,hi⟩ := (enumerate_pm d h _).mp (q 0)
  obtain ⟨j,hj⟩ := (enumerate_pm d h _).mp (q 1)
  obtain ⟨e,w,z⟩ := h.2.2 i j
  rw [hi] at w; rw [hj] at z
  simp [x] at w z
  exact (by decide : (0 : Port) ≠ 1) (w.symm.trans z)
end FiveCDC.Graph
