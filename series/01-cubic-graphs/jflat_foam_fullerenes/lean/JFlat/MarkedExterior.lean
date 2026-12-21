/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedRim

/-! The cyclic order and the outer face use the same projected
coordinates as the registered tests and the sewing strips. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
noncomputable section
open Rays Set
variable {w : Web} {s : ℤ} {r : Ring} {i j k e : ℕ}

def Outer (V : View w) (s : ℤ) (i j : ℕ) :=
  let e := rimLabel w (i,j)
  e ∈ edges w ∧ Incident w e i j ∧
    ∀ z ∈ V.diagram, area s (site V i) (site V j) z ≤ 0 ∧
      (area s (site V i) (site V j) z = 0 ↔ z ∈ stroke V e)

structure Drawing (V : View w) (s : ℤ) (r : Ring) : Prop where
  trace : ∀ z, z ∈ V.diagram ↔ ∃ e ∈ edges w, z ∈ stroke V e
  edges_drawn : ∀ e ∈ edges w, let p := ends ((mesh w).getD default) e
    Incident w e p.1 p.2 ∧ stroke V e = segment (site V p.1) (site V p.2)
  star : ∀ i < w.length, ∀ e ∈ labels w[i]!,
    e ∈ edges w ∧ Incident w e i (far w i e) ∧
    stroke V e = segment (site V i) (site V (far w i e))
  rotation : ∀ i < w.length, Turn V s i
  simple : (walk w).Nodup
  boundary : (cyclicPairs (walk w)).map (rimLabel w) = r
  outer : ∀ ij ∈ cyclicPairs (walk w), Outer V s ij.1 ij.2

theorem exterior (h : test w s r = true) (f : sighted w = true)
    (p : (i,j) ∈ cyclicPairs (walk w)) : Outer (chart w f) s i j := by
  have test_e := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (i,j) p
  obtain ⟨q,t⟩ := Bool.and_eq_true_iff.mp test_e
  have m := incident q
  have a := m.2.2.1
  have b := m.2.2.2.1
  have bound (k : ℕ) (hk : k < w.length) :
      OnSide s (site (chart w f) i) (site (chart w f) j) (site (chart w f) k) := by
    have u := List.all_eq_true.mp t k (List.mem_range.mpr hk)
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at u
    rcases u with (rfl|rfl)|c
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl ((read h f a b hk).2.2.mpr c)
  refine ⟨(listed h a m.2.2.2.2.1).1,m,?_⟩
  intro z hz
  obtain ⟨e,he,mem⟩ := (whole _).mp hz
  have y := listedEdge h he
  rw [edge_image h f y] at mem
  rw [edge_image h f m]
  exact segment_line (bound _ y.2.2.1) (bound _ y.2.2.2.1) mem

theorem drawing (h : test w s r = true) (f : sighted w = true) : Drawing (chart w f) s r := by
  have q := (Bool.and_eq_true_iff.mp h).1
  have a := (Bool.and_eq_true_iff.mp q).1
  refine ⟨fun _ => whole _,fun e he => ⟨listedEdge h he,edge_image h f (listedEdge h he)⟩,
    ?_,fun _ => turns h f,of_decide_eq_true (Bool.and_eq_true_iff.mp a).2,
    eq_of_beq (Bool.and_eq_true_iff.mp q).2,fun (i,j) p => exterior h f p⟩
  intro i hi e he
  have m := listed h hi he
  exact ⟨m.1,m.2,edge_image h f m.2⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
