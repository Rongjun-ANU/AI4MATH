import SnarkRank.Core
/-! Definition 1.1 and Remark 1.2. Extension on binary subspaces.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Domain
variable {m r : Nat}
abbrev E (m : Nat) := BitVec m
def space (S F : E m → Prop) : Model (E m) := ⟨(· ^^^ ·),S,F⟩
def Subspace (S : E m → Prop) :=
  S 0 ∧ ∀ x y, S x → S y → S (x ^^^ y)

private theorem twice (x v : E m) : x ^^^ v ^^^ v = x := by
  rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

/-- Adjoin a vector outside S, assigning it value zero. -/
theorem one {S F : E m → Prop} (sub : Subspace S) (inc : ∀ x, F x → S x)
    (h : (space S F).Admits r) (v : E m) :
    ∃ T, Subspace T ∧ (∀ x, S x → T x) ∧ T v ∧ (space T F).Admits r := by
  classical
  by_cases hv : S v
  · exact ⟨S,sub,fun _ hx => hx,hv,h⟩
  let T := fun x => S x ∨ S (x ^^^ v)
  obtain ⟨f,lin,free⟩ := h
  let g := fun x => if S x then f x else f (x ^^^ v)
  have a (x) (hx : S x) : g x = f x := ite_eq_left hx
  have b (x) (hx : S (x ^^^ v)) : g x = f (x ^^^ v) := by
    apply ite_eq_right
    intro hs
    have := sub.2 _ _ hs hx
    rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor] at this
    exact hv this
  have both (x y) : (x ^^^ v) ^^^ (y ^^^ v) = x ^^^ y := by
    rw [show (x ^^^ v) ^^^ (y ^^^ v) = x ^^^ y ^^^ v ^^^ v by ac_rfl,twice]
  have move (x y) : (x ^^^ v) ^^^ y = x ^^^ y ^^^ v := by ac_rfl
  refine ⟨T,⟨.inl sub.1,?_⟩,fun _ hx => .inl hx,.inr (by rw [BitVec.xor_self]; exact sub.1),
    g,?_,?_⟩
  · rintro x y (hx|hx) (hy|hy)
    · exact .inl (sub.2 _ _ hx hy)
    · exact .inr (by rw [BitVec.xor_assoc]; exact sub.2 _ _ hx hy)
    · exact .inr (by rw [← move]; exact sub.2 _ _ hx hy)
    · exact .inl (by rw [← both x y]; exact sub.2 _ _ hx hy)
  · intro x y hx hy
    change g (x ^^^ y) = _
    change T x at hx
    change T y at hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · rw [a _ hx,a _ hy,a _ (sub.2 _ _ hx hy)]; exact lin _ _ hx hy
    · rw [a _ hx,b _ hy,b _ (by rw [BitVec.xor_assoc]; exact sub.2 _ _ hx hy),BitVec.xor_assoc]
      exact lin _ _ hx hy
    · rw [b _ hx,a _ hy,b _ (by rw [← move]; exact sub.2 _ _ hx hy),← move]
      exact lin _ _ hx hy
    · rw [b _ hx,b _ hy,a _ (by rw [← both x y]; exact sub.2 _ _ hx hy),← both x y]
      exact lin _ _ hx hy
  · intro x y z hx hy hz
    rw [a _ (inc _ hx),a _ (inc _ hy),a _ (inc _ hz)]
    exact free _ _ _ hx hy hz

theorem extend {S F : E m → Prop} (sub : Subspace S) (inc : ∀ x, F x → S x)
    (h : (space S F).Admits r) (xs : List (E m)) :
    ∃ T, Subspace T ∧ (∀ x, S x → T x) ∧ (∀ x ∈ xs, T x) ∧ (space T F).Admits r := by
  induction xs with
  | nil => exact ⟨S,sub,fun _ hx => hx,by simp,h⟩
  | cons x xs ih =>
    obtain ⟨U,hu,i,j,ok⟩ := ih
    obtain ⟨T,ht,i',hx,g⟩ := one hu (fun x h => i _ (inc x h)) ok x
    refine ⟨T,ht,fun _ h => i' _ (i _ h),?_,g⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h'
    · exact hx
    · exact i' _ (j _ h')

theorem domainInvariance {S T F : E m → Prop} (sub : Subspace S)
    (inc : ∀ x, F x → S x) (incl : ∀ x, S x → T x) :
    (space S F).Admits r ↔ (space T F).Admits r := by
  constructor
  · intro h
    obtain ⟨U,_,_,allU,f,lin,ok⟩ := extend sub inc h (List.ofFn fun i : Fin (2^m) => BitVec.ofFin i)
    have u (x : E m) := allU x (List.mem_ofFn.mpr ⟨x.toFin,rfl⟩)
    exact ⟨f,fun x y _ _ => lin x y (u x) (u y),ok⟩
  · rintro ⟨f,lin,ok⟩
    exact ⟨f,fun x y hx hy => lin x y (incl x hx) (incl y hy),ok⟩

/-- Critical number via r binary linear forms with no common zero in
the represented point set. Requiring v ≠ 0 matters at colourable graphs. -/
def Avoids (G : Model (E m)) (r : Nat) :=
  ∃ f : E m → BitVec r, G.Linear f ∧ ∀ v, v ≠ 0 → G.Forbidden v → f v ≠ 0

theorem critical {S F : E m → Prop} (reg : (space S F).Regular)
    (nonzero : ¬(space S F).Forbidden 0) :
    (space S F).Admits r ↔ Avoids (space S F) r := by
  constructor
  · rintro ⟨f,lin,ok⟩
    exact ⟨f,lin,fun v _ => ((space S F).kernel_criterion reg lin).mp ok v⟩
  · rintro ⟨f,lin,ok⟩
    refine ⟨f,lin,((space S F).kernel_criterion reg lin).mpr ?_⟩
    exact fun v hv => ok v (by rintro rfl; contradiction) hv
end SnarkRank.Domain
