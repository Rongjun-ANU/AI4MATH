/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Marked

namespace JFlat.Disk
noncomputable section
open Module

variable {X Y Z U V W : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- A commuting triple of isomorphisms preserves the homology dimension
of any complex finite at the middle term. -/
theorem invariant [FiniteDimensional F Y]
    (u : X ≃ₗ[F] U) (v : Y ≃ₗ[F] V) (w : Z ≃ₗ[F] W)
    {f : X →ₗ[F] Y} {g : Y →ₗ[F] Z} {p : U →ₗ[F] V} {q : V →ₗ[F] W}
    (left : p.comp u.toLinearMap = v.toLinearMap.comp f)
    (right : q.comp v.toLinearMap = w.toLinearMap.comp g)
    (cycle : g.comp f = 0) : quotientDim p q = quotientDim f g := by
  let _ : FiniteDimensional F V := Module.Finite.equiv v
  have target : q.comp p = 0 := by
    ext x
    obtain ⟨y,rfl⟩ := u.surjective x
    change q (p (u.toLinearMap y)) = 0
    rw [show p (u.toLinearMap y) = v.toLinearMap (f y) from LinearMap.congr_fun left y]
    change (q.comp v.toLinearMap) (f y) = 0
    rw [right,LinearMap.comp_apply]
    change w.toLinearMap ((g.comp f) y) = 0
    rw [cycle,LinearMap.zero_apply,map_zero]
  rw [quotient_formula target,quotient_formula cycle,
    transported_rank u.surjective v.bijective left,
    transported_rank v.surjective w.bijective right,v.finrank_eq]

/-- A natural identification would in particular give these four
commuting isomorphisms. Opposite equality is an external premise on
the comparison theory. -/
theorem c30_no_intertwining {D : Diagram} {t : Frame} (trace : cFrame = some t)
    (realization : Geometric D t false) (reduced : Reductions D cDims)
    {a : X →ₗ[F] Y} {b : Y →ₗ[F] Z} {c : Z →ₗ[F] W} {d : W →ₗ[F] X}
    (equal : quotientDim d a = quotientDim b c)
    (x : D.L0.State ≃ₗ[F] X) (y : D.L1.State ≃ₗ[F] Y)
    (z : D.K0.State ≃ₗ[F] Z) (w : D.K1.State ≃ₗ[F] W)
    (ha : a.comp x.toLinearMap = y.toLinearMap.comp D.a.induced)
    (hb : b.comp y.toLinearMap = z.toLinearMap.comp D.b.induced)
    (hc : c.comp z.toLinearMap = w.toLinearMap.comp D.c.induced)
    (hd : d.comp w.toLinearMap = x.toLinearMap.comp D.d.induced) : False := by
  have h := c30_ordinary trace realization reduced
  let _ : FiniteDimensional F D.L0.State := reduced.capacity.1.1
  let _ : FiniteDimensional F D.K0.State := reduced.capacity.2.2.1.1
  rw [invariant w x y hd ha h.1.2.2.2.1,
      invariant y z w hb hc h.2.2.1.2.2.2.1] at equal
  exact (c30_unequal trace realization reduced).2.2 equal

end
end JFlat.Disk
