import SnarkRank.Examples

/-! Remark 1.2. Counting incidences and taking the even cycle subspace.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Weight
open Bl Colour Domain
variable {m : Nat} {ss : List (Star m)} {x : BitVec m}

def weight (x : BitVec m) : Nat :=
  (List.finRange m).countP fun i => x.getLsbD i.val

private theorem incidences (G : Cubic ss) :
    (ss.flatMap ports).Perm (List.finRange m ++ List.finRange m) :=
  List.perm_iff_count.mpr fun e => by simp [G.twice, (List.nodup_finRange m).count]

theorem handshake (G : Cubic ss) : 3 * ss.length = 2 * m := by
  have h : (ss.flatMap ports).length = 3 * ss.length := by
    clear G
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      have : (ports s).length = 3 := rfl
      omega
  have len := (incidences G).length_eq
  rw [List.length_append,List.length_finRange,h] at len
  omega

theorem orderEven (G : Cubic ss) : ss.length % 2 = 0 := by
  have := handshake G
  omega

private theorem selected (ss : List (Star m)) (x : BitVec m) (h : (ambient ss).factor x) :
    (ss.flatMap ports).countP (fun i => x.getLsbD i.val) = 2 * ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have localCount : ∀ a b c : Bool, star true a b c = true →
        [a,b,c].countP id = 2 := by decide
    have two : (ports s).countP (fun i => x.getLsbD i.val) = 2 := by
      have t := localCount _ _ _ (h s (by simp))
      simpa [ports,List.countP_cons] using t
    rw [List.flatMap_cons,List.countP_append,two,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)), List.length_cons]
    omega

/-- Every vertex contributes two selected incidences and every selected
edge contributes twice, so the number of selected edges equals the order. -/
theorem factorWeight (G : Cubic ss) (h : (ambient ss).factor x) :
    weight x = ss.length := by
  have hc := (incidences G).countP_eq (fun i => x.getLsbD i.val)
  rw [selected ss x h,List.countP_append] at hc
  unfold weight
  omega

theorem xorParity (x y : BitVec m) :
    weight (x ^^^ y) % 2 = (weight x + weight y) % 2 := by
  unfold weight
  induction List.finRange m with
  | nil => rfl
  | cons i is ih =>
    simp only [List.countP_cons,BitVec.getLsbD_xor]
    cases x.getLsbD i.val <;> cases y.getLsbD i.val <;> simp at ih ⊢ <;> omega

def EvenCycle (ss : List (Star m)) (x : BitVec m) :=
  (ambient ss).cycle x ∧ weight x % 2 = 0

/-- The intersection of all subspaces containing the factors. -/
def FactorSpan (ss : List (Star m)) (x : BitVec m) :=
  ∀ S : BitVec m → Prop, Subspace S → (∀ f, (ambient ss).factor f → S f) → S x

theorem evenSubspace (ss : List (Star m)) : Subspace (EvenCycle ss) := by
  constructor
  · exact ⟨by intro s _; simp [meets,star],by simp [weight]⟩
  · intro a b ha hb
    refine ⟨(regularStars ss).2 _ _ ha.1 hb.1, ?_⟩
    rw [xorParity, Nat.add_mod, ha.2, hb.2]

theorem spanSubspace (ss : List (Star m)) : Subspace (FactorSpan ss) :=
  ⟨fun _ sub _ => sub.1, fun _ _ a b S sub contains =>
    sub.2 _ _ (a S sub contains) (b S sub contains)⟩

theorem factorSpan (h : (ambient ss).factor x) : FactorSpan ss x :=
  fun _ _ contains => contains _ h

theorem factorEven (G : Cubic ss) (h : (ambient ss).factor x) : EvenCycle ss x :=
  ⟨(regularStars ss).1 _ h, by rw [factorWeight G h,orderEven G]⟩

theorem spanEven (G : Cubic ss) (h : FactorSpan ss x) : EvenCycle ss x :=
  h _ (evenSubspace ss) (fun _ => factorEven G)

/-- The same dimensions admit sum-free maps on the factor span,
the even cycle space and the entire cycle space. -/
theorem invariant (G : Cubic ss) (r : Nat) :
    ((space (FactorSpan ss) (ambient ss).factor).Admits r ↔
      (space (EvenCycle ss) (ambient ss).factor).Admits r) ∧
    ((space (EvenCycle ss) (ambient ss).factor).Admits r ↔ (ambient ss).Admits r) :=
  ⟨domainInvariance (spanSubspace ss) (fun _ => factorSpan) (fun _ => spanEven G),
   domainInvariance (evenSubspace ss) (fun _ => factorEven G) (fun _ h => h.1)⟩
end SnarkRank.Weight
