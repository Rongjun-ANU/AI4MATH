import HomologicalSnark.NamedSeparation
import HomologicalSnark.BoundarySpan

/-! Five-dimensional subspaces whose nonzero vectors are forbidden.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Dots
open BinarySubspaces Presentation NamedExamples

variable {m : Nat} {P : Presentation m} {fs : List (BitVec m)}

/-- Six bits per factor index, three indices per decomposition. -/
private def triples (fs : List (BitVec m)) : List (BitVec m) → Nat → Bool
  | [],_ => true
  | x::xs,w =>
    match fs[w%64]?,fs[(w/64)%64]?,fs[(w/4096)%64]? with
    | some a,some b,some c => (a ^^^ b ^^^ c == x) && triples fs xs (w/262144)
    | _,_,_ => false

private theorem triples_sound (fac : ∀ x ∈ fs, P.Factor x) (xs : List (BitVec m))
    (w : Nat) (ok : triples fs xs w = true) : ∀ x ∈ xs, P.Forbidden x := by
  induction xs generalizing w with
  | nil => simp
  | cons y ys ih =>
    rw [triples] at ok
    split at ok
    · rename_i a b c ha hb hc
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨a,b,c,fac a (List.mem_of_getElem? ha),fac b (List.mem_of_getElem? hb),
          fac c (List.mem_of_getElem? hc),ok.1⟩
      exact ih _ ok.2 x hx
    contradiction

private theorem cycle_of_forbidden {x : BitVec m} (h : P.Forbidden x) : P.IsCycle x := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := h
  exact xor_isCycle (xor_isCycle ha.isCycle hb.isCycle) hc.isCycle

private def difference (fs xs : List (BitVec m)) :=
  match fs with
  | a::b::_ => xs.contains (a ^^^ b)
  | _ => false

def obstruction (P : Presentation m) (fs : List (BitVec m)) (w : Nat) :=
  let xs := sums (fs.take 5)
  (fs.all fun x => P.stars.all fun s => s.pairs.contains (x &&& s.mask)) &&
    (xs.length == 32 && decide xs.Nodup) && (triples fs xs.tail w && difference fs xs.tail)

/-- The 32 elements of this subspace must be separated by any sum-free
map. The difference between the first two generators also gives a
five-factor zero sum. -/
theorem obstruction_sound {w : Nat} (h : obstruction P fs w = true) :
    ExcludesFour P ∧ OddSumLength P 5 := by
  simp only [obstruction,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨fac,len,nd⟩,ts,d⟩ := h
  let xs := sums (fs.take 5)
  have head (vs : List (BitVec m)) : ∃ ys, sums vs = 0::ys := by
    induction vs with
    | nil => exact ⟨[],rfl⟩
    | cons v vs ih =>
      obtain ⟨ys,e⟩ := ih
      exact ⟨_,by rw [sums,e,List.cons_append]⟩
  have nz (x) (hx : x ∈ xs) (ne : x ≠ 0) : P.Forbidden x := by
    apply triples_sound (P := P) fac _ _ ts x
    obtain ⟨ys,e⟩ := head (fs.take 5)
    unfold xs at hx
    rw [e] at hx ⊢
    exact (List.mem_cons.mp hx).resolve_left ne
  have sep : xs.Pairwise fun a b => P.Forbidden (a ^^^ b) :=
    List.Pairwise.imp_of_mem (fun ha hb ne =>
      nz _ (span_closed _ ha hb) (fun e => ne (BitVec.xor_eq_zero_iff.mp e))) nd
  constructor
  · intro L sf
    have cy (x) (hx : x ∈ xs) : P.IsCycle x := by
      by_cases e : x = 0
      · subst x
        intro s _
        simp
      exact cycle_of_forbidden (nz x hx e)
    have upper := separating_cycles_bound L sf xs cy sep
    unfold xs at upper
    rw [len] at upper
    contradiction
  · cases fs with
    | nil => contradiction
    | cons a fs =>
      cases fs with
      | nil => contradiction
      | cons b fs =>
        have diff := triples_sound (P := P) fac _ _ ts _ (List.contains_iff_mem.mp d)
        obtain ⟨x,y,z,hx,hy,hz,eq⟩ := diff
        refine ⟨[a,b,x,y,z],?_,rfl,rfl,?_⟩
        · intro t ht
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          rcases ht with rfl|rfl|rfl|rfl|rfl
          · exact fac _ (by simp)
          · exact fac _ (by simp)
          · exact hx
          · exact hy
          exact hz
        simp only [cycleListSum,← BitVec.xor_assoc]
        rw [BitVec.xor_assoc (a ^^^ b ^^^ x),BitVec.xor_assoc (a ^^^ b),
          ← BitVec.xor_assoc x y z,eq,BitVec.xor_self]
        simp

end HomologicalSnark.Dots
