-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Lower
import Fullerene.Labels
namespace Fullerene
variable {p q n K : Nat}
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem sharp52 (hn : 3 ≤ n) (c : Connected (PM 5 n) (Sec 5 n 2) K) : 14 ≤ K := by
  apply seam_lower (by decide) barrier52 _ (by decide) hn c
  decide +kernel

theorem sharp62 (hn : 4 ≤ n) (c : Connected (PM 6 n) (Sec 6 n 2) K) : 18 ≤ K := by
  apply seam_lower (by decide) barrier62 _ (by decide) hn c
  decide +kernel

theorem sharp64 (hn : 1 ≤ n) (c : Connected (PM 6 n) (Sec 6 n 4) K) : 12 ≤ K := by
  apply seam_lower (by decide) barrier64 _ (by decide) hn c
  decide +kernel

theorem sector_lower (h : Admissible p q) (hn : 1 ≤ n)
    (c : Connected (PM p n) (Sec p n q) K) : limit p n q ≤ K := by
  rcases h with ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl|rfl⟩
  · exact Nat.zero_le _
  · by_cases t : 3 ≤ n
    · simpa [limit,t] using sharp52 t c
    · simpa [limit,t] using local52 hn c
  · simpa [limit] using local54 hn c
  · exact Nat.zero_le _
  · by_cases t : 4 ≤ n
    · simpa [limit,t] using sharp62 t c
    · simpa [limit,t] using local62 hn c
  · exact sharp64 hn c
  · exact local66 hn c



theorem admissible_of {w} (hp : Width p) (h : PM p n w) : Admissible p (holes w) := by
  have t : (caps p).all (fun e => pc e.d == 0 || pc e.d == 2 || pc e.d == 4 ||
      (p == 6 && pc e.d == 6)) = true := by
    rcases hp with rfl|rfl <;> decide +kernel
  obtain ⟨e,v,rfl,_,he,eq⟩ := h
  have hh := List.all_eq_true.mp t _ he
  simp only [Bool.or_eq_true, Bool.and_eq_true,beq_iff_eq,eq] at hh
  change Admissible p (pc (node v))
  unfold Admissible
  unfold Width at hp
  omega

end Fullerene
