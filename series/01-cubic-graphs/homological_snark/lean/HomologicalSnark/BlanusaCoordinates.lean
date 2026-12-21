import HomologicalSnark.Blanusa
import HomologicalSnark.BinarySubspaces

/-! The two nine-dimensional factor spans in Theorem 5.1(a). Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark
open Presentation BinarySubspaces

inductive FactorSpan (G : Presentation m) : BitVec m → Prop
  | zero : FactorSpan G 0
  | factor {f} : G.Factor f → FactorSpan G f
  | add {x y} : FactorSpan G x → FactorSpan G y → FactorSpan G (x ^^^ y)

namespace BlanusaCensus

/-- Evaluate binary coordinates in a list of edge vectors, least significant bit first. -/
def expand (u : V) (j : Nat) : List (BitVec m) → BitVec m
  | [] => 0
  | x :: xs => if u.getLsbD j then x ^^^ expand u (j+1) xs else expand u (j+1) xs

theorem expand_xor (u v : V) (bs : List (BitVec m)) (j : Nat) :
    expand (u ^^^ v) j bs = expand u j bs ^^^ expand v j bs := by
  induction bs generalizing j with
  | nil => simp [expand]
  | cons x xs ih =>
    simp only [expand, BitVec.getLsbD_xor, ih]
    cases u.getLsbD j <;> cases v.getLsbD j <;> simp only [Bool.false_xor, Bool.true_xor,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor]
      cases x.getLsbD i <;> cases (expand u (j+1) xs).getLsbD i <;>
        cases (expand v (j+1) xs).getLsbD i <;> rfl

private theorem inSpan (G : Presentation m) (u : V) (j : Nat) (bs : List (BitVec m))
    (hf : ∀ b ∈ bs, G.Factor b) : FactorSpan G (expand u j bs) := by
  induction bs generalizing j with
  | nil => exact .zero
  | cons b bs ih =>
    have ht := ih (j+1) (fun x hx => hf x (by simp [hx]))
    rw [expand]
    split
    · exact .add (.factor (hf _ (by simp))) ht
    · exact ht

structure Chart where
  basis : List (BitVec 27)
  fs : List V
  pool : Code

def first : Chart where
  basis := [0x28ffabb,0x28fffa5,0x19f7d75,0x19f7eba,0x7bb40ff,0x7bb57c6,
    0x64defad,0x7e5a0ff,0x376d97b]
  fs := [1,2,4,8,16,32,64,124,70,117,128,176,256,271,99,111,183,139,471,488]
  pool := 0x20000660066040000000602664060000066000000006066062460000000060060800011001100800000010011001000001100800080001101001000000001001

def second : Chart where
  basis := [0x28feabf,0x28ffb5b,0x19f7d6b,0x7bb40ff,0x7bb57d2,0x7bb5eac,
    0x64dfb5d,0x7e5a0ff,0x376c97f]
  fs := [1,2,4,8,16,32,64,117,70,128,152,168,163,256,283,83,159,511,463]
  pool := 0x2084804600264082007000600066060087640a80000080604046a000000020061001000800081001001000800080010001100a00000000101001a10001001001

def Chart.embed (c : Chart) (v : V) := expand v 0 c.basis

private def triples (fs : List V) := fs.flatMap fun a => fs.flatMap fun b => fs.map (fun d => a ^^^ b ^^^ d)

private def valid (c : Chart) (edgeFactors : List (BitVec 27)) : Bool :=
  c.basis.all (fun b => edgeFactors.contains b) && c.fs.map c.embed == edgeFactors &&
  c.embed 0 == 0 && (vectors 9).all (fun v => c.embed v != 0 || v == 0) &&
  mask (triples c.fs) == ~~~c.pool && has c.pool 0

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

private theorem first_valid : valid first certificateOne.factors = true := by decide +kernel
private theorem second_valid : valid second certificateTwo.factors = true := by decide +kernel

/-- An additive bijection from all nine-bit vectors onto the graph's factor span.
Its pool is exactly the complement of the forbidden set in those coordinates. -/
structure Coordinates (c : Chart) (G : Presentation 27) : Prop where
  additive : ∀ u v, c.embed (u ^^^ v) = c.embed u ^^^ c.embed v
  injective : ∀ {u v}, c.embed u = c.embed v → u = v
  span_eq : ∀ z, FactorSpan G z ↔ ∃ v, c.embed v = z
  allowed : ∀ v, has c.pool v = true ↔ ¬ G.Forbidden (c.embed v)
  zero_allowed : has c.pool 0 = true

private theorem coordinates {G : Presentation 27} {edgeFactors : List (BitVec 27)} (c : Chart)
    (h : valid c edgeFactors = true) (factors : ∀ z, z ∈ edgeFactors ↔ G.Factor z) :
    Coordinates c G := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hb, mapped⟩, zero⟩, kernel⟩, pool⟩, zeroOK⟩ := h
  have add : ∀ u v, c.embed (u ^^^ v) = c.embed u ^^^ c.embed v := fun u v => expand_xor u v _ 0
  have inj : ∀ {u v}, c.embed u = c.embed v → u = v := by
    intro u v eq
    have h0 : c.embed (u ^^^ v) = 0 := by rw [add, eq]; simp
    have k := kernel (u ^^^ v) (mem_vectors _)
    simp only [h0, bne_self_eq_false, Bool.false_or, beq_iff_eq] at k
    exact BitVec.xor_eq_zero_iff.mp k
  have factor_iff : ∀ z, G.Factor z ↔ ∃ v ∈ c.fs, c.embed v = z := by
    intro z; rw [← factors, ← mapped, List.mem_map]
  refine ⟨add, inj, ?_, ?_, zeroOK⟩
  · intro z
    constructor
    · intro zs
      induction zs with
      | zero => exact ⟨0,zero⟩
      | factor hf => obtain ⟨v,_,eq⟩ := (factor_iff _).mp hf; exact ⟨v,eq⟩
      | add _ _ px py =>
        obtain ⟨u,rfl⟩ := px
        obtain ⟨v,rfl⟩ := py
        exact ⟨u ^^^ v, add u v⟩
    · rintro ⟨v,rfl⟩
      exact inSpan G v 0 c.basis fun b mem => (factors b).mp (hb b mem)
  · intro v
    have forb : G.Forbidden (c.embed v) ↔ v ∈ triples c.fs := by
      simp only [Forbidden, triples, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨a,b,d,ha,hb,hd,eq⟩
        obtain ⟨i,hi,rfl⟩ := (factor_iff _).mp ha
        obtain ⟨j,hj,rfl⟩ := (factor_iff _).mp hb
        obtain ⟨l,hl,rfl⟩ := (factor_iff _).mp hd
        exact ⟨i,hi,j,hj,l,hl,inj (by rw [add, add, eq])⟩
      · rintro ⟨i,hi,j,hj,l,hl,rfl⟩
        exact ⟨_,_,_,(factor_iff _).mpr ⟨i,hi,rfl⟩,(factor_iff _).mpr ⟨j,hj,rfl⟩,
          (factor_iff _).mpr ⟨l,hl,rfl⟩,by rw [add, add]⟩
    rw [forb, ← has_mask, pool]
    have hv : v.toNat < 512 := v.isLt
    simp only [has, BitVec.getLsbD_not, hv, decide_true, Bool.true_and]
    cases c.pool.getLsbD v.toNat <;> decide

theorem first_coordinates : Coordinates first blanusaOne := coordinates first first_valid blanusaOne_factors
theorem second_coordinates : Coordinates second blanusaTwo := coordinates second second_valid blanusaTwo_factors

end BlanusaCensus
end HomologicalSnark
