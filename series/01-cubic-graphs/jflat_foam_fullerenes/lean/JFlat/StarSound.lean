/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Segments
import JFlat.Corners

namespace JFlat.Disk.Spherical.Radial
noncomputable section
open Set Rays
variable {d : Grid} {a : Table} {b : Block} {v : Pair} {x : Coeff}

theorem witness {i : ℕ} (u : stars d = true) (h : i ∈ d.graph.nodes)
    (m : v ∈ corners (d.cell i)) (k : ¬ Hits d v) :
    (starTable d)[v]? = some (.inl (d.graph.name i)) := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp u _ h) _ m
  change fit d (starTable d) v (d.graph.name i) = true at t
  unfold fit at t
  cases r : (starTable d)[v]? with
  | none => rw [r] at t; contradiction
  | some val =>
    rw [r] at t
    rcases val with j|⟨j,e⟩
    · have eq : j = d.graph.name i := eq_of_beq t
      rw [eq]
    · simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,decide_eq_true_eq] at t
      exact (k ⟨j,List.mem_range.mpr t.1.1.1,e,t.1.1.2,t.1.2,t.2⟩).elim

def VertexAt (a : Table) (v : Pair) (x : Coeff) :=
  radius a x = (v.2:ℝ) ∧ 0 < x v.1 ∧ ∀ j, j ≠ v.1 → x j = 0

theorem corner_of (r : Ready a b) (p : VertexAt a v x) (h : x ∈ Closed a b) :
    v ∈ corners b := by
  obtain ⟨_,_,l,u,f⟩ := closed_iff.mp h
  have k : v.1 ∈ b.keys := by_contra fun c => p.2.1.ne' (f v.1 c)
  rw [p.1] at l u
  have hl : b.lo ≤ v.2 := by exact_mod_cast l
  have hu : v.2 ≤ b.hi := by exact_mod_cast u
  have step := r.2.2.1
  refine List.mem_flatMap.mpr ⟨v.1,k,?_⟩
  rcases (show v.2 = b.lo ∨ v.2 = b.hi by omega) with eq|eq <;> simp [← eq]

end
end JFlat.Disk.Spherical.Radial
