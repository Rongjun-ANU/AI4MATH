/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Exhaust
import JFlat.Reduction

namespace JFlat.Disk.Exhaust
noncomputable section

/-- One coordinate per active edge in increasing order. An arbitrary
assignment is accepted precisely when its vertex triples are proper. -/
def Coloring (w : Web) := {p : List Nat // ∃ f, Tait w f ∧ (edges w).map f = p}

variable {w : Web} {b : Bool} {cs : List Paint}

theorem key_iff (h : Exact w cs) (p : List Nat) :
    p ∈ cs.map (key w) ↔ ∃ f, Tait w f ∧ (edges w).map f = p := by
  constructor
  · intro hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact ⟨_,h.sound c hc,rfl⟩
  · rintro ⟨f,t,rfl⟩
    obtain ⟨c,hc,he⟩ := h.complete _ t
    exact List.mem_map.mpr ⟨c,hc,List.map_congr_left he⟩

def number (h : Exact w cs) (j : Fin (cs.map (key w)).length) : Coloring w :=
  ⟨_,(key_iff h _).mp (List.get_mem _ j)⟩

theorem number_bijective (h : Exact w cs) : Function.Bijective (number h) := by
  constructor
  · intro i j e
    exact h.distinct.get_inj_iff.mp (congrArg Subtype.val e)
  · rintro ⟨p,hp⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((key_iff h _).mpr hp)
    exact ⟨i,Subtype.ext hi⟩

def indexing (h : Exact w cs) : Fin cs.length ≃ Coloring w :=
  (finCongr (show cs.length = (cs.map (key w)).length by simp)).trans
    (Equiv.ofBijective (number h) (number_bijective h))

theorem tait_count (hw : (w,b) ∈ marked) :
    Nat.card (Coloring w) = (enumerate w).size := by
  rw [Nat.card_congr (indexing (all_eight hw)).symm]
  simp

theorem marked_counts :
    marked.map (fun z => Nat.card (Coloring z.1)) =
      [132,222,204,114,180,168,72,84] := by
  have sizes := eq_of_beq (Bool.and_eq_true_iff.mp disk_replay).1
  have vals := congrArg (List.map fun z : Nat × Nat × Nat => z.2.1) sizes
  simp only [census,List.map_map,Function.comp_def] at vals
  refine Eq.trans (List.map_congr_left (l:=marked)
    (g:=fun z => (enumerate z.1).size) ?_) vals
  intro z hz
  exact tait_count (w:=z.1) (b:=z.2) hz

/-- Use any basis indexed by the actual colorings. The specializing
form need not have full rank. -/
theorem color_reduction {A : Boundary} {S V : Type} [CommRing S] [AddCommGroup V]
    [Module S V] (hw : (w,b) ∈ marked)
    (e : S →+* F) (basis : Module.Basis (Coloring w) S V)
    (B : V →ₗ[S] V →ₗ[S] S) (p : A.Foam → V)
    (closed : ∀ x y, A.closed x y = e (B (p x) (p y))) :
    Reduced A (enumerate w).size := by
  have eq : (enumerate w).toList.length = (enumerate w).size := by simp
  let iso := (indexing (all_eight hw)).symm.trans (finCongr eq)
  exact free_reduction e (basis.reindex iso) B p closed

end
end JFlat.Disk.Exhaust
