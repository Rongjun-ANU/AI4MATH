import HomologicalSnark.Cubic

/-! Finite certificates for binary obstruction ranks.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark
namespace Presentation

def support : List (Star m) → BitVec m
  | [] => 0
  | s :: ss => s.mask ||| support ss

/-- Extend a partial assignment by one star, keeping all compatible choices. -/
def enumerateChoices (choices : Star m → List (BitVec m)) : List (Star m) → List (BitVec m)
  | [] => [0]
  | s :: ss =>
    let known := support ss
    (enumerateChoices choices ss).flatMap fun partialMask =>
      ((choices s).filter fun localMask => partialMask &&& s.mask == localMask &&& known).map
        fun localMask => localMask ||| partialMask

def enumerateFactors (ss : List (Star m)) := enumerateChoices Star.pairs ss
def enumerateCycles (ss : List (Star m)) := enumerateChoices (fun s => 0 :: s.pairs) ss

private theorem restrict_mem (choices : Star m → List (BitVec m)) (x : BitVec m) (ss : List (Star m))
    (h : ∀ s ∈ ss, x &&& s.mask ∈ choices s) :
    x &&& support ss ∈ enumerateChoices choices ss := by
  induction ss with
  | nil => simp [support, enumerateChoices]
  | cons s ss ih =>
    rw [support, BitVec.and_or_distrib_left]
    apply List.mem_flatMap.mpr
    refine ⟨x &&& support ss, ih (fun t ht => h t (by simp [ht])), ?_⟩
    apply List.mem_map.mpr
    refine ⟨x &&& s.mask, List.mem_filter.mpr ⟨h s (by simp), ?_⟩, rfl⟩
    apply beq_iff_eq.mpr
    rw [BitVec.and_assoc, BitVec.and_comm (support ss) s.mask, ← BitVec.and_assoc]

/-- A contraction can leave unused edge indices. The restriction to the retained
indices occurs in the star enumeration even in that case. -/
theorem factor_restriction_mem {G : Presentation m} {x : BitVec m} (h : G.Factor x) :
    x &&& support G.stars ∈ enumerateFactors G.stars := restrict_mem Star.pairs x G.stars h

theorem factor_mem_enumeration {G : Presentation m} (covered : support G.stars = BitVec.allOnes m)
    {x : BitVec m} (h : G.Factor x) : x ∈ enumerateFactors G.stars := by
  simpa only [covered, BitVec.and_allOnes] using factor_restriction_mem h

theorem cycle_mem_enumeration {G : Presentation m} (covered : support G.stars = BitVec.allOnes m)
    {x : BitVec m} (h : G.IsCycle x) : x ∈ enumerateCycles G.stars := by
  simpa only [enumerateCycles, covered, BitVec.and_allOnes] using restrict_mem (fun s => 0 :: s.pairs) x G.stars h

/-- One linear form, evaluated as the parity of its listed edge coordinates. -/
def parity : List (Fin m) → BitVec m → Bool
  | [], _ => false
  | i :: tail, x => x.getLsbD i.val ^^ parity tail x

theorem parity_xor (indices : List (Fin m)) (x y : BitVec m) :
    parity indices (x ^^^ y) = (parity indices x ^^ parity indices y) := by
  induction indices with
  | nil => rfl
  | cons i tail ih =>
    simp only [parity, BitVec.getLsbD_xor, ih]
    cases x.getLsbD i.val <;> cases y.getLsbD i.val <;>
      cases parity tail x <;> cases parity tail y <;> rfl

/-- The first listed form is the most significant output bit. -/
def linearForms : (rows : List (List (Fin m))) → BitVec m → BitVec rows.length
  | [], _ => 0
  | row :: rows, x => BitVec.cons (parity row x) (linearForms rows x)

private theorem linearForms_xor (rows : List (List (Fin m))) (x y : BitVec m) :
    linearForms rows (x ^^^ y) = linearForms rows x ^^^ linearForms rows y := by
  induction rows with
  | nil => simp [linearForms]
  | cons row rows ih =>
    simp only [linearForms, BitVec.cons_xor_cons, parity_xor, ih]

def formMap (G : Presentation m) (rows : List (List (Fin m))) : G.CycleMap rows.length where
  eval x := linearForms rows x.val
  add x y := linearForms_xor rows x.val y.val

theorem forms_give_upper_bound {G : Presentation m} (rows : List (List (Fin m)))
    {fs : List (BitVec m)} (complete : ∀ x, G.Factor x → x ∈ fs)
    (check : ∀ a ∈ fs, ∀ b ∈ fs, ∀ c ∈ fs,
      linearForms rows a ^^^ linearForms rows b ^^^ linearForms rows c ≠ 0) :
    (G.formMap rows).SumFreeImage := by
  intro a b c ha hb hc
  simpa only [CycleMap.read, dite_eq_left ha.isCycle, dite_eq_left hb.isCycle,
    dite_eq_left hc.isCycle, formMap] using check a (complete _ ha) b (complete _ hb) c (complete _ hc)

/-- Two listed factors determine the candidate third factor. -/
def TripleFrom (fs : List (BitVec m)) (z : BitVec m) : Prop :=
  ∃ a ∈ fs, ∃ b ∈ fs, z ^^^ a ^^^ b ∈ fs

instance (fs : List (BitVec m)) (z : BitVec m) : Decidable (TripleFrom fs z) := by
  unfold TripleFrom; infer_instance

theorem tripleFrom_forbidden {G : Presentation m} {fs : List (BitVec m)}
    (valid : ∀ x ∈ fs, G.Factor x) {z : BitVec m} (h : TripleFrom fs z) : G.Forbidden z := by
  obtain ⟨a, ha, b, hb, hc⟩ := h
  refine ⟨a, b, z ^^^ a ^^^ b, valid _ ha, valid _ hb, valid _ hc, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases z.getLsbD i <;> rfl

/-- If all pairwise differences in a list of cycles are forbidden, every sum-free
map must send its entries to distinct target vectors. -/
theorem separating_cycles_bound {G : Presentation m} {r : Nat} (L : G.CycleMap r)
    (sf : L.SumFreeImage) (xs : List (BitVec m)) (cycles : ∀ x ∈ xs, G.IsCycle x)
    (sep : xs.Pairwise fun a b => G.Forbidden (a ^^^ b)) : xs.length ≤ 2 ^ r := by
  have nd : (xs.map L.read).Nodup := by
    apply List.pairwise_map.mpr
    apply sep.imp_of_mem
    intro a b ha hb hab eq
    have nz := (sumFree_iff_kernel_avoids L).mp sf _ hab
    apply nz
    rw [L.read_xor (cycles _ ha) (cycles _ hb), eq, BitVec.xor_self]
    exact BitVec.eq_of_toNat_eq (by simp)
  let target := List.ofFn (fun i : Fin (2 ^ r) => BitVec.ofFin i)
  have sub : xs.map L.read ⊆ target := by
    intro v _
    exact List.mem_ofFn.mpr ⟨v.toFin, rfl⟩
  simpa [target] using nd.length_le_of_subset sub

/-- A finite upper-bound map and a collection of cycles forcing its minimality. -/
structure RankCertificate (m : Nat) where
  factors : List (BitVec m)
  forms : List (List (Fin m))
  images : List (BitVec forms.length)
  separated : List (BitVec m)

def RankCertificate.Valid (c : RankCertificate m) (G : Presentation m) : Prop :=
  support G.stars = BitVec.allOnes m ∧ enumerateFactors G.stars = c.factors ∧
  (∀ x ∈ c.factors, G.Factor x) ∧
  (∀ x ∈ c.factors, linearForms c.forms x ∈ c.images) ∧
  (∀ a ∈ c.images, ∀ b ∈ c.images, ∀ d ∈ c.images, a ^^^ b ^^^ d ≠ 0) ∧
  (∀ x ∈ c.separated, G.IsCycle x) ∧
  (c.separated.Pairwise fun a b => TripleFrom c.factors (a ^^^ b)) ∧
  0 < c.forms.length ∧ 2 ^ (c.forms.length - 1) < c.separated.length

private def allPairs (p : α → α → Bool) : List α → Bool
  | [] => true
  | a :: xs => xs.all (p a) && allPairs p xs

private theorem allPairs_correct (p : α → α → Bool) (xs : List α) :
    allPairs p xs = true ↔ xs.Pairwise (fun a b => p a b = true) := by
  induction xs with
  | nil => simp [allPairs]
  | cons a xs ih => simp [allPairs, List.pairwise_cons, ih, List.all_eq_true]

/-- All searches here are over the explicit lists, including the search for
the three factors witnessing each separated pair. -/
def RankCertificate.check (c : RankCertificate m) (G : Presentation m) : Bool :=
  support G.stars == BitVec.allOnes m && enumerateFactors G.stars == c.factors &&
  (c.factors.all fun x => G.stars.all fun s => s.pairs.contains (x &&& s.mask)) &&
  (c.factors.all fun x => c.images.contains (linearForms c.forms x)) &&
  (c.images.all fun a => c.images.all fun b => c.images.all fun d => a ^^^ b ^^^ d != 0) &&
  (c.separated.all fun x => G.stars.all fun s => (0 :: s.pairs).contains (x &&& s.mask)) &&
  allPairs (fun a b => c.factors.any fun x => c.factors.any fun y =>
    c.factors.contains (a ^^^ b ^^^ x ^^^ y)) c.separated &&
  decide (0 < c.forms.length) && decide (2 ^ (c.forms.length - 1) < c.separated.length)

theorem RankCertificate.valid_of_check {c : RankCertificate m} {G : Presentation m}
    (h : c.check G = true) : c.Valid G := by
  simpa only [RankCertificate.check, RankCertificate.Valid, Factor, IsCycle, TripleFrom,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true, List.any_eq_true,
    List.contains_iff_mem, allPairs_correct, decide_eq_true_eq, and_assoc] using h

theorem RankCertificate.rank {c : RankCertificate m} {G : Presentation m}
    (h : c.Valid G) : G.HasRank c.forms.length := by
  obtain ⟨covered, enumerated, valid, mapped, sf, cycles, separated, positive, large⟩ := h
  have complete : ∀ x, G.Factor x → x ∈ c.factors := fun _ hx =>
    enumerated ▸ factor_mem_enumeration covered hx
  refine ⟨positive, ⟨G.formMap c.forms, forms_give_upper_bound c.forms complete ?_⟩, ?_⟩
  · exact fun a ha b hb d hd => sf _ (mapped a ha) _ (mapped b hb) _ (mapped d hd)
  · rintro k _ ⟨L, good⟩
    have bound := separating_cycles_bound L good c.separated cycles
      (separated.imp (tripleFrom_forbidden valid))
    by_cases ge : c.forms.length ≤ k
    · exact ge
    · have le : k ≤ c.forms.length - 1 := by omega
      have := Nat.pow_le_pow_right (by decide : 0 < 2) le
      omega

end Presentation
end HomologicalSnark
