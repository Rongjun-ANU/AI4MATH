/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnStrip

/-! Attach the same physical strip in either direction. Translation
    and reflection preserve the entire polyhedral support and carry
    component colors. Closed-cover pasting gives the global colors. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
noncomputable section
open Set Topology Rays Radial Roots Interface

variable {w : Web} {U : View w}
  {a : Input} {j : Nat} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}

def dock (D : Body U) (o : Bool) : XYZ ≃ₜ XYZ where
  toFun p := PL.atLevel (PL.xy p) (D.height + 1 + level o (PL.up p))
  invFun p := PL.atLevel (PL.xy p) (level o (PL.up p - (D.height + 1)))
  left_inv := by
    intro p
    cases o <;> simp [PL.atLevel,PL.xy,PL.up,level]
  right_inv := by
    intro p
    cases o <;> simp [PL.atLevel,PL.xy,PL.up,level]
  continuous_toFun := by
    cases o <;> simp only [level,PL.atLevel,PL.xy,PL.up,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  continuous_invFun := by
    cases o <;> simp only [level,PL.atLevel,PL.xy,PL.up,Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem at_floor (D : Body U) (o : Bool) (u : PL.Plane) :
    dock D o (PL.atLevel u (level o 0)) = D.lid u := by
  cases o <;> simp [dock,Body.lid,PL.atLevel,PL.xy,PL.up,level]

theorem at_roof (D : Body U) (o : Bool) (u : PL.Plane) (t : ℝ) :
    dock D o (PL.atLevel u (level (!o) t)) = PL.atLevel u (D.height + 4 - t) := by
  cases o <;> simp [dock,PL.atLevel,PL.xy,PL.up,level] <;> ring

namespace Strip
variable (P : Strip a j V W) (o : Bool) (D : Body (diagram (a:=a) (j:=j) V W o))

def whole := D.support ∪ dock D o '' P.support
def upper := dock D o '' P.regular
def smooth := D.regular ∪ P.upper o D

theorem flat : PL.Polyhedral (P.whole o D) := by
  have eq : (dock D o : XYZ → XYZ) =
      PL.axis (D.height + 1 + level o 0) (if o then -1 else 1) := by
    funext p
    cases o <;> simp [dock,level,PL.axis,PL.atLevel,PL.xy,PL.up]
    ring
  rw [whole,eq]
  exact .join D.polyhedral (P.polyhedral.axis_image _ _)

theorem compact_whole : IsCompact (P.whole o D) :=
  D.compact.union (P.compact.image (dock D o).continuous)

theorem limits {x : XYZ} (hx : x ∈ P.whole o D) :
    0 < PL.up x ∧ PL.up x ≤ D.height + 3 + 1 := by
  rcases hx with h|⟨y,hy,rfl⟩
  · obtain ⟨b,t⟩ := D.limits _ h
    exact ⟨b,by linarith⟩
  obtain ⟨b,t⟩ := P.bounds _ hy
  have l := D.positive
  change 0 < D.height + 1 + level o (PL.up y) ∧ D.height + 1 + level o (PL.up y) ≤ _
  cases o <;> simp only [level,Bool.false_eq_true,↓reduceIte] <;> constructor <;> linarith

theorem seam {x y : XYZ} (hx : x ∈ D.support) (hy : y ∈ P.support)
    (e : dock D o y = x) :
    ∃ u, x = D.lid u ∧ y = PL.atLevel u (level o 0) := by
  have eq : D.height + 1 + level o (PL.up y) = PL.up x := congrArg PL.up e
  have k := (D.limits x hx).2
  obtain ⟨b,t⟩ := P.bounds _ hy
  have v : x = D.lid (PL.xy x) := by
    unfold Body.lid
    rw [show D.height + 1 = PL.up x by
      cases o <;> simp [level] at eq <;> linarith]
    rfl
  refine ⟨_,v,(dock D o).injective ?_⟩
  rw [at_floor,e,v.symm]

theorem product (u : PL.Plane) (z : ℝ) (h : D.height + 3 ≤ z)
    (k : z ≤ D.height + 3 + 1) :
    PL.atLevel u z ∈ P.whole o D ↔ u ∈ (diagram (a:=a) (j:=j) V W (!o)).diagram := by
  let t := D.height + 4 - z
  have e : dock D o (PL.atLevel u (level (!o) t)) = PL.atLevel u z := by
    rw [at_roof,show D.height + 4 - t = z by dsimp [t]; ring]
  have missing : PL.atLevel u z ∉ D.support := by
    intro m
    have w : z ≤ D.height + 1 := (D.limits _ m).2
    linarith
  rw [whole,mem_union,or_iff_right missing,← e,← mem_preimage,
    preimage_image_eq _ (dock D o).injective]
  exact P.collar _ _ _ (by dsimp [t]; linarith) (by dsimp [t]; linarith)

theorem top (u : PL.Plane) :
    PL.atLevel u (D.height + 3 + 1) ∈ P.smooth o D ↔
      ∃ e ∈ edges (graph a j (!o)), rim (diagram (a:=a) (j:=j) V W (!o)) e u := by
  have e : dock D o (PL.atLevel u (level (!o) 0)) = PL.atLevel u (D.height + 3 + 1) := by
    rw [at_roof,show D.height + 4 - 0 = D.height + 3 + 1 by ring]
  have missing : PL.atLevel u (D.height + 3 + 1) ∉ D.regular := by
    intro m
    have w : D.height + 3 + 1 ≤ D.height + 1 := (D.limits _ (D.subset m)).2
    linarith
  rw [smooth,upper,mem_union,or_iff_right missing,← e,
    ← mem_preimage,preimage_image_eq _ (dock D o).injective]
  exact P.openEdge _ _ _ le_rfl zero_le_one

theorem cover (h : D.Traced) : Cover D.regular (P.upper o D) (P.smooth o D) := by
  refine ⟨rfl,?_,?_⟩
  · rintro x ⟨hx,k⟩
    rcases hx with m|⟨y,hy,e⟩
    · exact m
    have s := closure_minimal D.subset D.compact.isClosed k
    obtain ⟨u,rfl,rfl⟩ := P.seam o D s (P.subset hy) e
    exact (h.top u).mpr ((P.openEdge _ _ _ le_rfl zero_le_one).mp hy)
  · rintro x ⟨hx,k⟩
    rcases hx with m|m
    · have q : P.upper o D ⊆ dock D o '' P.support := image_mono P.subset
      obtain ⟨y,hy,e⟩ := closure_minimal q (P.compact.image (dock D o).continuous).isClosed k
      obtain ⟨u,v,t⟩ := P.seam o D (D.subset m) hy e
      exact ⟨_,t.symm ▸ (P.openEdge _ _ _ le_rfl zero_le_one).mpr ((h.top u).mp (v ▸ m)),e⟩
    · exact m

def moved : Components P.regular ≃ Components (P.upper o D) :=
  transfer (dock D o).isEmbedding rfl

theorem moved_at {y : XYZ} (hy : y ∈ P.regular) {x : XYZ} (hx : x ∈ P.upper o D)
    (e : dock D o y = x) : P.moved o D (atom hy) = atom hx := by
  subst x
  exact transfer_at (dock D o).isEmbedding rfl hy hx

theorem finite_whole : Finite (Components (P.smooth o D)) := by
  let _ := D.finite
  let _ := P.finite
  let _ : Finite (Components (P.upper o D)) := Finite.of_surjective _ (P.moved o D).surjective
  apply Finite.of_surjective (Sum.elim
    (push (show D.regular ⊆ P.smooth o D from subset_union_left))
    (push (show P.upper o D ⊆ P.smooth o D from subset_union_right)))
  rintro ⟨_,x,hx,rfl⟩
  rcases hx with k|k
  · exact ⟨Sum.inl (atom k),push_atom subset_union_left _⟩
  · exact ⟨Sum.inr (atom k),push_atom subset_union_right _⟩

abbrev PaintAll := Components (P.smooth o D) → Nat

def base (F : P.PaintAll o D) := F ∘ push (show D.regular ⊆ P.smooth o D from subset_union_left)
def strip (F : P.PaintAll o D) :=
  (F ∘ push (show P.upper o D ⊆ P.smooth o D from subset_union_right)) ∘ P.moved o D

theorem ext (h : D.Traced) {F G : P.PaintAll o D} (l : P.base o D F = P.base o D G)
    (r : P.strip o D F = P.strip o D G) : F = G := by
  apply (P.cover o D h).same l
  funext i
  obtain ⟨x,rfl⟩ := (P.moved o D).surjective i
  exact congrFun r x

theorem paste (h : D.Traced) {c : Paint} (f : D.Color c)
    {g : Components P.regular → Nat} (hg : P.reads o c g) :
    ∃ F : P.PaintAll o D, P.base o D F = f.val ∧ P.strip o D F = g := by
  let _ := D.finite
  let _ := P.finite
  let _ : Finite (Components (P.upper o D)) := Finite.of_surjective _ (P.moved o D).surjective
  let r := g ∘ (P.moved o D).symm
  have m (x : XYZ) (hx : x ∈ D.regular) (k : x ∈ P.upper o D) :
      f.val (atom hx) = r (atom k) := by
    obtain ⟨y,hy,e⟩ := show x ∈ dock D o '' P.regular from k
    obtain ⟨u,t,v⟩ := P.seam o D (D.subset hx) (P.subset hy) e
    have move := P.moved_at o D hy k e
    simp only [r,Function.comp_apply,← move,Equiv.symm_apply_apply]
    clear move k e
    subst x y
    obtain ⟨i,hi,hu⟩ := (h.top u).mp hx
    rw [h.agrees f i hi _ hu hx,P.contact o i hi _ hu hy,hg _ hi]
  obtain ⟨F,⟨l,k⟩,_⟩ := (P.cover o D h).paste f.val r m
  refine ⟨F,l,?_⟩
  change (F ∘ push (P.cover o D h).inr) ∘ P.moved o D = _
  rw [k]
  funext i
  exact congrArg g ((P.moved o D).symm_apply_apply i)

end Strip
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
