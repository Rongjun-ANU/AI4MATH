import HomologicalSnark.BinarySubspaces

/-! The cycle-space quotient by a list of binary boundaries.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.BinarySubspaces
open Presentation

theorem zero_sum_mem (vs : List (BitVec m)) : 0 ∈ sums vs := by
  induction vs with
  | nil => simp [sums]
  | cons _ _ ih => exact List.mem_append_left _ ih

theorem span_closed (vs : List (BitVec m)) {x y} (hx : x ∈ sums vs) (hy : y ∈ sums vs) :
    x ^^^ y ∈ sums vs := by
  induction vs generalizing x y with
  | nil => simp_all [sums]
  | cons a vs ih =>
    simp only [sums,List.mem_append,List.mem_map] at *
    rcases hx with hx|⟨p,hp,rfl⟩ <;> rcases hy with hy|⟨q,hq,rfl⟩
    · exact .inl (ih hx hy)
    · exact .inr ⟨_,ih hx hq,by ac_rfl⟩
    · exact .inr ⟨_,ih hp hy,by ac_rfl⟩
    · have e : (a ^^^ p) ^^^ (a ^^^ q) = p ^^^ q := by
        calc _ = (a ^^^ a) ^^^ (p ^^^ q) := by ac_rfl
             _ = _ := by simp
      exact .inl (e ▸ ih hp hq)

def boundarySetoid (G : Presentation m) (bs : List (BitVec m)) : Setoid G.Cycle where
  r x y := x.val ^^^ y.val ∈ sums bs
  iseqv := ⟨fun x => by simpa using zero_sum_mem bs,
    fun {x y} h => (BitVec.xor_comm x.val y.val) ▸ h,
    fun {x y z} h k => by
      have e : (x.val ^^^ y.val) ^^^ (y.val ^^^ z.val) = x.val ^^^ z.val := by
        rw [BitVec.xor_assoc,← BitVec.xor_assoc y.val y.val z.val,BitVec.xor_self,BitVec.zero_xor]
      exact e ▸ span_closed bs h k⟩

def boundaryClass {G : Presentation m} (bs : List (BitVec m)) (x : G.Cycle) :=
  Quotient.mk (boundarySetoid G bs) x

def SumFreeClasses (G : Presentation m) (bs : List (BitVec m)) :=
  ∀ a b c : G.Cycle, G.Factor a.val → G.Factor b.val → G.Factor c.val →
    boundaryClass bs (cycleSum a b) ≠ boundaryClass bs c

theorem sum_free_classes_iff (G : Presentation m) (bs : List (BitVec m)) :
    SumFreeClasses G bs ↔ ∀ z ∈ sums bs, ¬ G.Forbidden z := by
  constructor
  · rintro sf _ mem ⟨a,b,c,ha,hb,hc,rfl⟩
    exact sf ⟨a,ha.isCycle⟩ ⟨b,hb.isCycle⟩ ⟨c,hc.isCycle⟩ ha hb hc
      (Quotient.sound (s := boundarySetoid G bs) mem)
  · intro avoids a b c ha hb hc eq
    exact avoids _ (Quotient.exact (s := boundarySetoid G bs) eq)
      ⟨a.val,b.val,c.val,ha,hb,hc,rfl⟩

end HomologicalSnark.BinarySubspaces
