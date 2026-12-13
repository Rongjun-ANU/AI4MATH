import SnarkRank.Routes
/-! Critical number as the minimum codimension of a subspace missing
every nonzero forbidden point in the factor span.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Census
open Domain
variable {m : Nat} {bs : List (V m)} {F : V m → Prop}
def onSpan (bs : List (V m)) (F : V m → Prop) := space (· ∈ span bs) F

theorem spaceRegular (sub : ∀ x, F x → x ∈ span bs) :
    (onSpan bs F).Regular := ⟨sub,fun _ _ => closed bs⟩

/-- Intersect the ambient subspace K with span bs. The number of
independent pivot labels is the dimension of its quotient. -/
def AvoidingFlat (bs : List (V m)) (F : V m → Prop) (r : Nat) :=
  ∃ K, Subspace K ∧ (pivots K bs).length = r ∧
    ∀ v, v ≠ 0 → (onSpan bs F).Forbidden v → ¬ K v

def CriticalNumber (bs : List (V m)) (F : V m → Prop) (r : Nat) :=
  AvoidingFlat bs F r ∧ ∀ d, AvoidingFlat bs F d → r ≤ d

theorem forbid_mem (inc : ∀ x, F x → x ∈ span bs) {v}
    (h : (onSpan bs F).Forbidden v) : v ∈ span bs := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := h
  exact closed bs (closed bs (inc a ha) (inc b hb)) (inc c hc)

theorem flatBound (inc : ∀ x, F x → x ∈ span bs) {r}
    (h : (onSpan bs F).Admits r) : ∃ d, d ≤ r ∧ AvoidingFlat bs F d := by
  let U : V m → Prop := fun _ => True
  have sub : Subspace (fun x => x ∈ span bs) :=
    ⟨zeroSpan _,fun _ _ => closed bs⟩
  obtain ⟨g,lin,ok⟩ := (domainInvariance (T:=U) sub inc (fun _ _ => trivial)).mp h
  let K := fun x => g x = 0
  have ksub : Subspace K := by
    constructor
    · have e : g (0 ^^^ 0) = g 0 ^^^ g 0 := lin _ _ trivial trivial
      simpa [K] using e
    · intro x y hx hy
      change g (x ^^^ y) = 0
      have e : g (x ^^^ y) = g x ^^^ g y := lin _ _ trivial trivial
      rw [e,show g x = 0 from hx,show g y = 0 from hy,BitVec.xor_self]
      rfl
  refine ⟨_,labelBound (bs:=bs) ksub g (fun x y _ _ => lin x y trivial trivial)
    (fun _ _ => Iff.rfl),K,ksub,rfl,?_⟩
  have l : (onSpan bs F).Linear g := fun x y _ _ => lin x y trivial trivial
  exact fun v _ hv => ((onSpan bs F).kernel_criterion (spaceRegular inc) l).mp ok v hv

theorem quotientOfFlat (inc : ∀ x, F x → x ∈ span bs)
    (nz : ¬(onSpan bs F).Forbidden 0) {r} (h : AvoidingFlat bs F r) :
    (onSpan bs F).Admits r := by
  obtain ⟨K,ksub,rfl,disj⟩ := h
  obtain ⟨g,⟨lin,ker,_⟩,_⟩ := canonical ksub bs
  refine ⟨g,lin,((onSpan bs F).kernel_criterion (spaceRegular inc) lin).mpr ?_⟩
  intro v hv e
  exact disj v (by rintro rfl; contradiction) hv ((ker v (forbid_mem inc hv)).mp e)

theorem rank_critical (inc : ∀ x, F x → x ∈ span bs)
    (nz : ¬(onSpan bs F).Forbidden 0) {r} :
    (onSpan bs F).HasRank r ↔ 0 < r ∧ CriticalNumber bs F r := by
  constructor
  · rintro ⟨pos,ok,minimal⟩
    obtain ⟨d,le,h⟩ := flatBound inc ok
    have low (n) (t : AvoidingFlat bs F n) := minimal n (quotientOfFlat inc nz t)
    exact ⟨pos,(Nat.le_antisymm le (low d h)) ▸ h,low⟩
  · rintro ⟨pos,h,low⟩
    refine ⟨pos,quotientOfFlat inc nz h,?_⟩
    intro d ok
    obtain ⟨s,le,t⟩ := flatBound inc ok
    exact Nat.le_trans (low s t) le
end SnarkRank.Census
