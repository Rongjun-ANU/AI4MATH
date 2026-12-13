import HomologicalSnark.FlowerSaturation
import HomologicalSnark.FlowerLinear

/-! Algebraic sum-free rank and the Euler-characteristic obstruction in Theorem 4.1.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerCells

theorem flower_rank (k : Nat) (large : 5 ≤ k) (odd : k%2 = 1) : HasRank k (2*k) := by
  apply rank_of_saturation (by omega) odd
  exact fun s => flower_saturation s.val (by rwa [s.property.1]) (by rwa [s.property.1])

/-- Euler's identity for a cellular embedding is b + F = 2k + 2, with b its mod-2 Betti number.
The conclusion applies to every linear map into this target dimension. -/
theorem flower_euler_obstruction {k b faces : Nat} (large : 5 ≤ k) (odd : k%2 = 1)
    (euler : b + faces = 2*k+2) (many : 3 ≤ faces) (L : LinearMap k b) : ¬ SumFree L := by
  intro sf
  cases b with
  | zero =>
    let one : LinearMap k 1 := ⟨fun _ => 0,fun _ _ => rfl⟩
    have good : SumFree one := by
      intro x y z hx hy hz _
      exact sf x y z hx hy hz BitVec.of_length_zero
    have lower := (flower_rank k large odd).2.2 1 (by decide) ⟨one,good⟩
    omega
  | succ b =>
    have lower := (flower_rank k large odd).2.2 (b+1) (by omega) ⟨L,sf⟩
    omega

theorem flower_orientable_euler {k genus faces : Nat} (large : 5 ≤ k) (odd : k%2 = 1)
    (euler : 2*genus + faces = 2*k+2) (nonempty : 0 < faces)
    (L : LinearMap k (2*genus)) (sf : SumFree L) : faces = 2 ∧ genus = k := by
  have bound : ¬ 3 ≤ faces := fun many => flower_euler_obstruction large odd euler many L sf
  omega

end HomologicalSnark.FlowerCells
