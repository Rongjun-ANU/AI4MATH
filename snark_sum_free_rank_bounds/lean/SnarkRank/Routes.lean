import SnarkRank.Normalization
/-! Section 2. A kernel has a unique sequence of independent choices
and dependent representative choices. Testing the incremental coset
is equivalent to testing safety on the whole extended span.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Census
open Domain
variable {m : Nat} {K L : V m → Prop} {v : V m} {bs : List (V m)}

def Branch (K : V m → Prop) (bs : List (V m)) (v : V m) : Option (V m) → Prop
  | none => ¬ ∃ y ∈ span bs, K (v ^^^ y)
  | some t => (∃ b, decode (pivots K bs) b = t) ∧ K (v ^^^ t)

private theorem cancelOld (a b c : V m) : (a ^^^ b) ^^^ (b ^^^ c) = a ^^^ c := by
  rw [BitVec.xor_assoc,← BitVec.xor_assoc b,BitVec.xor_self,BitVec.zero_xor]

theorem branchUnique (sub : Subspace K) (bs : List (V m)) (v : V m) :
    ∃ a, Branch K bs v a ∧ ∀ d, Branch K bs v d → a = d := by
  have t := greedy sub bs
  by_cases dep : ∃ y ∈ span bs, K (v ^^^ y)
  · obtain ⟨y,hy,hk⟩ := dep
    obtain ⟨b,hb⟩ := t.covers y hy
    have hv := sub.2 _ _ hk hb
    rw [cancelOld] at hv
    refine ⟨some (decode _ b),⟨⟨b,rfl⟩,hv⟩,?_⟩
    rintro (_|a) ha
    · exact (ha ⟨y,hy,hk⟩).elim
    · obtain ⟨⟨c,rfl⟩,hc⟩ := ha
      rw [labelsUnique sub t hv hc]
  · refine ⟨none,dep,?_⟩
    rintro (_|a) ha
    · rfl
    · obtain ⟨⟨b,rfl⟩,hb⟩ := ha
      exact (dep ⟨_,t.mem b,hb⟩).elim

def Route (K : V m → Prop) : List (V m) → List (Option (V m)) → Prop
  | [], [] => True
  | v::xs, a::as => Branch K xs v a ∧ Route K xs as
  | _, _ => False

theorem routeUnique (sub : Subspace K) (bs : List (V m)) :
    ∃ path, Route K bs path ∧ ∀ q, Route K bs q → path = q := by
  induction bs with
  | nil =>
    refine ⟨[],trivial,?_⟩
    intro q h
    cases q <;> simp_all [Route]
  | cons v xs ih =>
    obtain ⟨a,ha,ua⟩ := branchUnique sub xs v
    obtain ⟨p,hp,up⟩ := ih
    refine ⟨a::p,⟨ha,hp⟩,?_⟩
    intro q h
    cases q with
    | nil => contradiction
    | cons b qs => rw [ua b h.1,up qs h.2]

theorem kernelUnique (sub : Subspace K) (sub' : Subspace L)
    {path} (p : Route K bs path) (q : Route L bs path) :
    ∀ x ∈ span bs, K x ↔ L x := by
  induction bs generalizing path with
  | nil =>
    intro x hx
    simp [span] at hx
    subst x
    exact iff_of_true sub.1 sub'.1
  | cons v xs ih =>
    cases path with
    | nil => contradiction
    | cons a ps =>
      have old := ih p.2 q.2
      have same (y) : (y ∈ span xs ∧ K y) ↔ (y ∈ span xs ∧ L y) :=
        ⟨fun h => ⟨h.1,(old _ h.1).mp h.2⟩,fun h => ⟨h.1,(old _ h.1).mpr h.2⟩⟩
      intro x hx
      suffices (x ∈ span (v::xs) ∧ K x) ↔ (x ∈ span (v::xs) ∧ L x) by simpa [hx]
      cases a with
      | none => exact (independent p.1 x).trans ((same _).trans (independent q.1 x).symm)
      | some t =>
        have ht : t ∈ span xs := by
          obtain ⟨b,rfl⟩ := p.1.1
          exact (greedy sub xs).mem b
        rw [coset sub ht p.1.2,coset sub' ht q.1.2,same]
        apply or_congr_right
        exact ⟨fun ⟨k,hk,h,e⟩ => ⟨k,hk,(old k hk).mp h,e⟩,
          fun ⟨k,hk,h,e⟩ => ⟨k,hk,(old k hk).mpr h,e⟩⟩

def Safe (K forbidden : V m → Prop) (bs : List (V m)) :=
  ∀ x ∈ span bs, K x → ¬forbidden x

def testPart (K forbidden : V m → Prop) (v : V m) (bs : List (V m)) :
    Option (V m) → Prop
  | none => True
  | some t => ∀ z ∈ span bs, K z → ¬forbidden (v ^^^ t ^^^ z)

theorem increment (sub : Subspace K) (forbidden : V m → Prop) {a}
    (choice : Branch K bs v a) :
    Safe K forbidden (v::bs) ↔ Safe K forbidden bs ∧ testPart K forbidden v bs a := by
  constructor
  · intro h
    refine ⟨fun x hx => h x ((inSpan _ _ _).mpr (.inl hx)),?_⟩
    cases a with
    | none => trivial
    | some t =>
      have ht : t ∈ span bs := by
        obtain ⟨b,rfl⟩ := choice.1
        exact (greedy sub bs).mem b
      intro z hz hk
      have u := (coset sub ht choice.2 _).mpr (.inr ⟨_,hz,hk,rfl⟩)
      exact h _ u.1 u.2
  · rintro ⟨old,check⟩ x hx hk
    cases a with
    | none => exact old _ ((independent choice x).mp ⟨hx,hk⟩).1 hk
    | some t =>
      have ht : t ∈ span bs := by
        obtain ⟨b,rfl⟩ := choice.1
        exact (greedy sub bs).mem b
      rcases (coset sub ht choice.2 x).mp ⟨hx,hk⟩ with h|⟨z,hz,h,rfl⟩
      · exact old _ h.1 h.2
      · exact check z hz h

/-- The final rank of the normalized map is intrinsic. Any other linear
map with this kernel separates all binary labels of the pivot basis. -/
theorem labelBound (sub : Subspace K) {r} (g : V m → BitVec r)
    (linear : ∀ x y, x ∈ span bs → y ∈ span bs → g (x ^^^ y) = g x ^^^ g y)
    (ker : ∀ x ∈ span bs, g x = 0 ↔ K x) :
    (pivots K bs).length ≤ r := by
  have t := greedy sub bs
  apply Model.bits_le (fun b => g (decode (pivots K bs) b))
  intro a b eq
  apply BitVec.xor_eq_zero_iff.mp
  apply t.sep
  apply (ker _ (t.mem _)).mp
  rw [decode_add,linear _ _ (t.mem a) (t.mem b),eq,BitVec.xor_self]
  rfl
end SnarkRank.Census
