/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnLocal

/-! No triangle of the checked movie is degenerate. A horizontal
    side and a vertex at a different level give unique barycentric
    coordinates. Distinctness within a level is an integer test. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Rays Tri

def Independent (a b c : XYZ) :=
  ∀ r s t : ℝ, r+s+t = 0 → bary a b c r s t = 0 → r = 0 ∧ s = 0 ∧ t = 0

theorem Independent.rotate {a b c : XYZ} (h : Independent a b c) : Independent b c a := by
  intro r s t e g
  have v := h t r s (by linarith) (by rw [bary,← g,bary]; ac_rfl)
  exact ⟨v.2.1,v.2.2,v.1⟩

theorem side_independent {a b c : XYZ} (ne : a ≠ b)
    (h : a.2.2 = b.2.2) (d : c.2.2 ≠ b.2.2) : Independent a b c := by
  intro r s t e g
  have k : r*a.2.2+s*b.2.2+t*c.2.2 = 0 := congrArg PL.up g
  rw [h] at k
  have u : t * (c.2.2 - b.2.2) = 0 := by linarith only [k,congrArg (· * b.2.2) e]
  have z := (mul_eq_zero.mp u).resolve_right (sub_ne_zero.mpr d)
  have f : s = -r := by linarith
  rw [bary,z,zero_smul,add_zero,f,neg_smul,← sub_eq_add_neg,← smul_sub] at g
  have r0 := (smul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr ne)
  exact ⟨r0,by linarith,z⟩

theorem same_level {p q : Node} : p.point.2.2 = q.point.2.2 ↔ p.h = q.h := by
  simp [Node.point]

theorem distinct {p q : Node} (hp : 0 < p.d) (hq : 0 < q.d)
    (u : (p.h != q.h || direction p q != (0,0)) = true) : p.point ≠ q.point := by
  intro e
  have he := same_level.mp (congrArg PL.up e : p.point.2.2 = q.point.2.2)
  have a : (p.d:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have b : (q.d:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have x : (p.x:ℝ)*q.d = (q.x:ℝ)*p.d := (div_eq_div_iff a b).mp (congrArg Prod.fst e)
  have y : (p.y:ℝ)*q.d = (q.y:ℝ)*p.d := (div_eq_div_iff a b).mp (congrArg (fun x => x.2.1) e)
  have k : direction p q = (0,0) :=
    Prod.ext (sub_eq_zero.mpr (by exact_mod_cast x)) (sub_eq_zero.mpr (by exact_mod_cast y))
  simp [he,k] at u

variable {A : Cell} {S : List Cell}

theorem independent (ok : test S = true) (nom : named S = true) (ha : A ∈ S) :
    Independent A.p.point A.q.point A.r.point := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 A ha
  have k := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp nom).2).1 A ha
  have a := (Cell.bounds h A.p (by simp [nodes])).1
  have b := (Cell.bounds h A.q (by simp [nodes])).1
  have c := (Cell.bounds h A.r (by simp [nodes])).1
  obtain ⟨v,r⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  obtain ⟨v,q⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨m,p⟩ := Bool.and_eq_true_iff.mp v
  simp only [nonflat.hdiff,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at m k
  rcases k with (x|x)|x
  · exact side_independent (distinct a b p) (same_level.mpr x)
      (fun e => by have := same_level.mp e; grind)
  · exact (side_independent (distinct a c q).symm (same_level.mpr x.symm)
      (fun e => by have := same_level.mp e; grind)).rotate
  · exact (side_independent (distinct b c r) (same_level.mpr x)
      (fun e => by have := same_level.mp e; grind)).rotate.rotate

theorem bary_unique (ok : test S = true) (nom : named S = true) (ha : A ∈ S)
    {r s t u v w : ℝ} (g : r+s+t = 1) (k : u+v+w = 1)
    (e : bary A.p.point A.q.point A.r.point r s t = bary A.p.point A.q.point A.r.point u v w) :
    r = u ∧ s = v ∧ t = w := by
  have n : bary A.p.point A.q.point A.r.point (r-u) (s-v) (t-w) = 0 := by
    rw [← sub_self (bary A.p.point A.q.point A.r.point u v w)]
    conv_rhs => lhs; rw [← e]
    simp only [bary,add_smul,neg_smul,sub_eq_add_neg,neg_add]
    ac_rfl
  simpa only [sub_eq_zero] using independent ok nom ha _ _ _ (by linarith) n

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
