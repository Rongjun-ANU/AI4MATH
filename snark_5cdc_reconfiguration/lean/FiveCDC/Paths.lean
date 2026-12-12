-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Fibre
namespace FiveCDC
variable {E : Type} {G : Code E} {p : Port → E} {A A' : Lab E}
variable {B D : Lab (Up E)} {σ : Equiv.Perm Col}
variable {i j : Col} {x : Bits (Up E)}

def Edge (G : Code E) (A B : Lab E) :=
  ∃ i j x, Move G A i j x ∧ Same (flip A i j x) B

-- The relation includes the diagonal, which does not change connectivity.
def Step (G : Code E) (A B : Lab E) := Same A B ∨ Edge G A B
inductive Path (G : Code E) : Lab E → Lab E → Prop
  | one {A B : Lab E} : Step G A B → Path G A B
  | concat {A B C : Lab E} : Path G A B → Path G B C → Path G A C

theorem Step.valid (s : Step G A A') (v : Valid G A) : Valid G A' := by
  rcases s with h | ⟨_,_,_,m,h⟩
  · exact h.valid v
  exact h.valid (m.valid v)

theorem Path.valid (s : Path G A A') (v : Valid G A) : Valid G A' := by
  induction s with
  | one h => exact h.valid v
  | concat _ _ h k => exact k (h v)

theorem Step.before {C : Lab E} (s : Step G A A') (h : Same C A) : Step G C A' := by
  rcases s with g | ⟨i,j,c,m,g⟩
  · exact .inl (h.trans g)
  obtain ⟨τ,r⟩ := h.symm
  have eq : C = A ∘ τ := funext r
  rw [eq]
  obtain ⟨k,q⟩ := m.transport τ
  refine .inr ⟨_,_,_,k,?_⟩
  rw [q]
  exact Same.trans (Same.symm ⟨τ,fun _ => rfl⟩) g

theorem Step.after {C : Lab E} (s : Step G A A') (h : Same A' C) : Step G A C := by
  rcases s with g | ⟨i,j,c,m,g⟩
  · exact .inl (g.trans h)
  exact .inr ⟨_,_,_,m,g.trans h⟩

theorem Step.symm (s : Step G A A') : Step G A' A := by
  rcases s with g | ⟨i,j,c,m,g⟩
  · exact .inl g.symm
  apply Step.before _ g.symm
  refine .inr ⟨i,j,c,m.undo.1,?_⟩
  rw [m.undo.2]; exact Same.refl _

theorem Path.symm (s : Path G A A') : Path G A' A := by
  induction s with
  | one h => exact .one h.symm
  | concat _ _ h k => exact k.concat h

theorem Same.contract (h : Same B D) : Same (FiveCDC.contract B) (FiveCDC.contract D) := by
  obtain ⟨τ,h⟩ := h
  exact ⟨τ,fun i => congrArg down (h i)⟩

theorem Same.straight (h : Same B D) (q : FiveCDC.straight p B) : FiveCDC.straight p D := by
  obtain ⟨τ,h⟩ := h
  intro i a; unfold FiveCDC.contract down; rw [h]; exact q _ _

theorem contract_flip :
    contract (flip B i j x) = flip (contract B) i j (down x) := rfl

theorem project_step (s : Star G p) (h : Step (expand G p) B D) :
    Step G (contract B) (contract D) := by
  rcases h with g | ⟨i,j,x,m,g⟩
  · exact .inl g.contract
  apply Step.after _ g.contract
  rw [contract_flip]
  rcases project_circuit s m.1 with rfl | hc
  · exact .inl (Same.refl _)
  exact .inr ⟨i,j,down x,⟨hc,down_sub m.2⟩,Same.refl _⟩

theorem preserve_straight (s : Star G p) (v : Valid (expand G p) B)
    (st : straight p B) (h : Step (expand G p) B D) : straight p D := by
  rcases h with g | ⟨i,j,x,m,g⟩
  · exact g.straight st
  apply g.straight
  have eq (a : Port) : x (.inr a) = down x (p a) := by
    obtain ⟨ex,d,hd⟩ := m.1.1
    cases d with
    | false => simpa using hd a
    | true =>
      have all (u : Port) : down (diff B i j) (p u) = true := by
        cases e : down x (p u)
        · have k := m.2 (.inr u) (by rw [hd,e]; rfl)
          change (B i (.inr u) ^^ B j (.inr u)) = true at k
          rw [st,st] at k
          exact k
        · exact down_sub m.2 _ e
      have bad := s (down (diff B i j)) (G.plus (v.1 i).1 (v.1 j).1)
      rw [all,all,all] at bad
      contradiction
  intro k a
  change (if x (.inr a) then B (Equiv.swap i j k) (.inr a) else B k (.inr a)) =
    (if down x (p a) then contract B (Equiv.swap i j k) (p a) else contract B k (p a))
  rw [st,st,eq]

theorem project_path (s : Star G p) (v : Valid (expand G p) B)
    (h : Path (expand G p) B D) :
    Path G (contract B) (contract D) ∧ (straight p B ↔ straight p D) := by
  induction h with
  | one h => exact ⟨.one (project_step s h),
      (fun t => preserve_straight s v t h), (fun t => preserve_straight s (h.valid v) t h.symm)⟩
  | concat a _ ha hb =>
    obtain ⟨k,q⟩ := ha v
    obtain ⟨l,r⟩ := hb (a.valid v)
    exact ⟨k.concat l,q.trans r⟩

end FiveCDC
