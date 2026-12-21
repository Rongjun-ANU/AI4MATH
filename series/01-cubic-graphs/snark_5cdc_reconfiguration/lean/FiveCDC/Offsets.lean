-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Arcs
namespace FiveCDC.Parallel
open scoped Classical
variable {w d : Nat} {k t h : List Nat} {z : Nat}
noncomputable def diagonal (w : Nat) (k : List Nat) (b : Nat) :=
  Finset.univ.filter (fun p : Fin w × Fin w =>
    p.2.val = p.1.val + b ∧ value p.1.val k = value p.2.val k)

theorem diagonal_card (p : w ≤ 2^d) (k : List Nat) (b : Nat) :
    (diagonal w k b).card = hitsAt w k d b := by
  rw [hitsAt,count_card (show w-b ≤ 2^d by omega)]
  symm
  let f := fun i : Fin (w-b) => ((⟨i.val,by omega⟩ : Fin w),(⟨i.val+b,by omega⟩ : Fin w))
  apply Finset.card_bij (fun i _ => f i)
  · intro i m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,
      (sameAt_spec (show i.val < w by omega) k b).mp (Finset.mem_filter.mp m).2⟩
  · intro i _ j _ r
    have t := congrArg (fun x : Fin w × Fin w => x.1.val) r
    exact Fin.ext t
  · rintro ⟨i,j⟩ m
    obtain ⟨_,e,q⟩ := Finset.mem_filter.mp m
    change j.val = i.val+b at e
    change value i.val k = value j.val k at q
    rw [e] at q
    exact ⟨⟨i.val,by omega⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(sameAt_spec i.isLt _ _).mpr q⟩,Prod.ext rfl (Fin.ext e.symm)⟩

theorem Runs.offsets (a : Runs w k t h z) (v : narrow w k) (p : w ≤ 2^d) :
    forward w (fun i j => value i.val k = value j.val k) =
      hitsAt w k d 1 + hitsAt w k d 2 + hitsAt w k d 3 := by
  let R := fun i j : Fin w => value i.val k = value j.val k
  have e : (Finset.univ.filter (fun y : Fin w × Fin w => y.1 < y.2 ∧ R y.1 y.2)) =
      (diagonal w k 1 ∪ diagonal w k 2) ∪ diagonal w k 3 := by
    ext ⟨i,j⟩
    simp only [R,diagonal,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def]
    have r : value i.val k = value j.val k → j.val < i.val + 4 :=
      fun u => a.close v u
    omega
  have b (i j : Nat) (h : i ≠ j) : Disjoint (diagonal w k i) (diagonal w k j) := by
    apply Finset.disjoint_left.mpr
    intro p t u
    have x := (Finset.mem_filter.mp t).2.1
    have y := (Finset.mem_filter.mp u).2.1
    omega
  change forward w R = _
  trans ((diagonal w k 1 ∪ diagonal w k 2) ∪ diagonal w k 3).card
  · rw [forward,← e]; congr 1; ext x; simp
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨b 1 3 (by decide),b 2 3 (by decide)⟩),Finset.card_union_of_disjoint (b 1 2 (by decide)),
    diagonal_card p,diagonal_card p,diagonal_card p]
end FiveCDC.Parallel
