/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ClosedKR

/-! The union of the closed facets selected by a pigment test commutes
with pasting, including when a component crosses the cut repeatedly. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology

variable {X : Type} [TopologicalSpace X] {s t u : Set X}

def chosen (f : Components s → ℕ) (k : ℕ) := {x | ∃ h : x ∈ s, f (atom h) ≠ k}

theorem closure_chosen [Finite (Components s)] (f : Components s → ℕ) (k : ℕ) :
    closure (chosen f k) = band f (· ≠ k) := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (closed_band _ _)
    rintro x ⟨h,n⟩
    exact mem_iUnion.mpr ⟨⟨atom h,n⟩,subset_closure (mem_connectedComponentIn h)⟩
  · apply iUnion_subset
    rintro ⟨⟨_,x,h,rfl⟩,n⟩
    refine closure_mono ?_
    intro y m
    have p : y ∈ s := connectedComponentIn_subset _ _ m
    have e : atom h = atom p := Subtype.ext (connectedComponentIn_eq m)
    exact ⟨p,by rw [← e]; exact n⟩

theorem band_inside [Finite (Components s)] (f : Components s → ℕ) (k : ℕ)
    (h : s ⊆ t) (c : IsClosed t) : band f (· ≠ k) ⊆ t := by
  rw [← closure_chosen]
  exact closure_minimal (fun _ m => h m.choose) c

theorem chosen_moved (e : X ≃ₜ X) (f : Components (e '' s) → ℕ) (k : ℕ) :
    chosen f k = e '' chosen (f ∘ transfer e.isEmbedding (s:=s) rfl) k := by
  have mv {y : X} (h : y ∈ s) : transfer e.isEmbedding rfl (atom h) =
      atom (mem_image_of_mem e h) := transfer_at e.isEmbedding rfl h (mem_image_of_mem e h)
  ext x
  constructor
  · rintro ⟨m,n⟩
    obtain ⟨y,h,rfl⟩ := m
    exact ⟨y,⟨h,by rwa [Function.comp_apply,mv]⟩,rfl⟩
  · rintro ⟨y,⟨h,n⟩,rfl⟩
    refine ⟨mem_image_of_mem e h,?_⟩
    rw [Function.comp_apply,mv] at n
    exact n

theorem band_join [Finite (Components s)] [Finite (Components t)] [Finite (Components u)]
    (e : X ≃ₜ X) (h : u = s ∪ e '' t) (f : Components u → ℕ) (k : ℕ) :
    band f (· ≠ k) =
      band (f ∘ push (show s ⊆ u from h.symm ▸ subset_union_left)) (· ≠ k) ∪
      e '' band ((f ∘ push (show e '' t ⊆ u from h.symm ▸ subset_union_right)) ∘
        transfer e.isEmbedding (s:=t) rfl) (· ≠ k) := by
  subst u
  rw [← closure_chosen,← closure_chosen,← closure_chosen,e.image_closure,
      ← chosen_moved,← closure_union]
  apply congrArg closure
  ext x
  constructor
  · rintro ⟨h,n⟩
    rcases h with h|h
    · exact Or.inl ⟨h,by rwa [Function.comp_apply,push_atom]⟩
    · exact Or.inr ⟨h,by rwa [Function.comp_apply,push_atom]⟩
  · rintro (⟨h,n⟩|⟨h,n⟩)
    · exact ⟨Or.inl h,by rwa [Function.comp_apply,push_atom] at n⟩
    · exact ⟨Or.inr h,by rwa [Function.comp_apply,push_atom] at n⟩

end
end JFlat.Disk.Spherical.Fixed
