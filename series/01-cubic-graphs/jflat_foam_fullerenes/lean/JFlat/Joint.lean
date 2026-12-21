/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RegisteredDisk

/-! Two-sided product charts at the actual gluing planes. The regular
locus in the open slab is exactly the union of the open edge products.
The argument applies after arbitrary previous sewings. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Set Rays Radial Sewn

theorem across {X Y : Set XYZ} {u : PL.Plane} {c t : ℝ} {p : Prop}
    (below : ∀ x ∈ X, PL.up x ≤ c) (above : ∀ x ∈ Y, c ≤ PL.up x)
    (left : ∀ s : ℝ, 0 ≤ s → s < 1 → (PL.atLevel u (c-s) ∈ X ↔ p))
    (right : ∀ s : ℝ, 0 ≤ s → s < 1 → (PL.atLevel u (c+s) ∈ Y ↔ p))
    (lo : -1 < t) (hi : t < 1) : PL.atLevel u (c+t) ∈ X ∪ Y ↔ p := by
  constructor
  · rintro (h|h)
    · have ht : c+t ≤ c := below _ h
      rw [show c+t = c-(-t) by ring] at h
      exact (left _ (by linarith) (by linarith)).mp h
    · have ht : c ≤ c+t := above _ h
      exact (right t (by linarith) hi).mp h
  · intro h
    rcases le_total 0 t with k|k
    · exact Or.inr ((right t k hi).mpr h)
    · rw [show c+t = c-(-t) by ring]
      exact Or.inl ((left _ (by linarith) (by linarith)).mpr h)

variable {w : Web} {V : View w}

def Body.Collared (D : Body V) :=
  ∀ u z, D.height < z → z ≤ D.height + 1 →
    (PL.atLevel u z ∈ D.regular ↔ ∃ e ∈ edges w, rim V e u)

def Joint (V : View w) (c : ℝ) (X Y : Set XYZ) :=
  ∀ u t, -1 < t → t < 1 →
    (PL.atLevel u (c+t) ∈ X ↔ u ∈ V.diagram) ∧
    (PL.atLevel u (c+t) ∈ Y ↔ ∃ e ∈ edges w, rim V e u)

theorem joint (D : Body V) (H : D.Collared)
    {X Y : Set XYZ} (sub : Y ⊆ X) (high : ∀ x ∈ X, D.height + 1 ≤ PL.up x)
    (full : ∀ u t, 0 ≤ t → t < 1 → (PL.atLevel u (D.height + 1 + t) ∈ X ↔ u ∈ V.diagram))
    (openEdges : ∀ u t, 0 ≤ t → t < 1 →
      (PL.atLevel u (D.height + 1 + t) ∈ Y ↔ ∃ e ∈ edges w, rim V e u)) :
    Joint V (D.height + 1) (D.support ∪ X) (D.regular ∪ Y) := by
  intro u t lo hi
  exact ⟨across (fun x hx => (D.limits x hx).2) high
      (fun _ _ _ => D.product u _ (by linarith) (by linarith)) (full u) lo hi,
    across (fun x hx => (D.limits x (D.subset hx)).2) (fun x hx => high x (sub hx))
      (fun _ _ _ => H u _ (by linarith) (by linarith)) (openEdges u) lo hi⟩

theorem Stack.joint_at_lid (D E : Body V) (h : D.Collared) (k : E.Collared) :
    Joint V (D.height + 1) (Stack.whole D E) (Stack.smooth D E) := by
  have eq (u : PL.Plane) (t : ℝ) : turn D E (PL.atLevel u (E.height + 1 - t)) =
      PL.atLevel u (D.height + 1 + t) := by
    simp [turn,PL.atLevel,PL.xy,PL.up]
    ring
  refine joint D h (image_mono E.subset) ?_ ?_ ?_
  · rintro _ ⟨x,m,rfl⟩
    change _ ≤ D.height + 1 + (E.height + 1) - PL.up x
    linarith [(E.limits _ m).2]
  · intro u t _ _
    rw [← eq,← mem_preimage,preimage_image_eq _ (turn D E).injective]
    exact E.product u _ (by linarith) (by linarith)
  · intro u t _ _
    rw [upper,← eq,← mem_preimage,preimage_image_eq _ (turn D E).injective]
    exact k u _ (by linarith) (by linarith)

namespace Sewn.Strip
variable {a : Input} {j : ℕ} {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!}
    (P : Strip a j X Y) (o : Bool) (D : Body (diagram (a:=a) (j:=j) X Y o))

theorem joint_at_floor (h : D.Collared) :
    Joint (diagram (a:=a) (j:=j) X Y o) (D.height + 1) (P.whole o D) (P.smooth o D) := by
  have eq (u : PL.Plane) (t : ℝ) : dock D o (PL.atLevel u (level o t)) =
      PL.atLevel u (D.height + 1 + t) := by
    cases o <;> simp [dock,PL.atLevel,PL.xy,PL.up,level]
  refine joint D h (image_mono P.subset) ?_ ?_ ?_
  · rintro _ ⟨x,m,rfl⟩
    change _ ≤ D.height + 1 + level o (PL.up x)
    obtain ⟨l,r⟩ := P.bounds _ m
    cases o <;> simp [level] <;> linarith
  · intro u t ht hlt
    rw [← eq,← mem_preimage,preimage_image_eq _ (dock D o).injective]
    exact P.collar _ _ _ ht hlt.le
  · intro u t ht hlt
    rw [upper,← eq,← mem_preimage,preimage_image_eq _ (dock D o).injective]
    exact P.openEdge _ _ _ ht hlt.le

theorem collared (h : D.Traced) : (P.attach o D h).Collared := by
  intro u z lo hi
  change D.height + 3 < z at lo
  change z ≤ D.height + 3 + 1 at hi
  change PL.atLevel u z ∈ P.smooth o D ↔ _
  let t := D.height + 4 - z
  have e : dock D o (PL.atLevel u (level (!o) t)) = PL.atLevel u z := by
    rw [at_roof,show D.height + 4 - t = z by dsimp [t]; ring]
  have missing : PL.atLevel u z ∉ D.regular := by
    intro m
    have v : z ≤ D.height + 1 := (D.limits _ (D.subset m)).2
    linarith
  rw [smooth,upper,mem_union,or_iff_right missing,← e,← mem_preimage,
    preimage_image_eq _ (dock D o).injective]
  exact P.openEdge _ _ _ (by dsimp [t]; linarith) (by dsimp [t]; linarith)

end Sewn.Strip
end
end JFlat.Disk.Spherical.Fixed.Ordinary
