import Toroidal.RayTraceCover

namespace Toroidal.PhysicalEdgeEmbedding
open Dir EmbeddedHoneycomb OriginalRegions HoneycombEuler FlatHexagons TorusCover PhysicalTiles
open PhysicalCellPaths PlanarComplement Set Topology
noncomputable section
variable {a b : ℤ}

private theorem interior_tiles {z w : Grid} {d : Dir} {t : Time} (t₀ : 0<t.val) (t₁ : t.val<1)
    (hw : line (anchor z d) d t ∈ hex w) : w=z ∨ w=neighborCenter z d := by
  have hz := (side_tiles z d t).1
  rcases neighbors hz hw with rfl|⟨k,rfl⟩|⟨k,eq⟩
  · exact Or.inl rfl
  · cases k <;> cases d <;> first | exact Or.inr rfl | exfalso; norm_num [line,anchor,neighborCenter,hex,integerGrid,physA,physB,offset,abs_le] at hw <;> linarith
  · subst z
    cases k <;> cases d <;> exfalso <;>
      norm_num [line,anchor,neighborCenter,hex,integerGrid,physA,physB,offset,abs_le] at hw <;> linarith

private theorem up_rank (z : Grid) (d : Dir) : z.1+z.2<(neighborCenter z d).1+(neighborCenter z d).2 := by
  cases d <;> simp [neighborCenter] <;> omega

private theorem lower_at (z w : Grid) (d k : Dir) {t u : Time} (t₀ : 0<t.val) (t₁ : t.val<1)
    (eq : line (anchor z d) d t=line (anchor w k) k u) : z=w ∧ d=k ∧ t=u := by
  obtain ⟨hw,hk⟩ := side_tiles w k u
  rw [←eq] at hw hk
  have zw := interior_tiles t₀ t₁ hw
  have wk := interior_tiles t₀ t₁ hk
  have less₁ := up_rank z d
  have less₂ := up_rank w k
  rcases zw with rfl|eq'
  · rcases wk with h|h
    · rw [h] at less₂; omega
    · have dd : d=k := by cases d <;> cases k <;> simp [neighborCenter,Prod.ext_iff] at h ⊢
      subst k
      refine ⟨rfl,rfl,Subtype.ext ?_⟩
      have coord := congrArg Prod.fst eq
      cases d <;> norm_num [line,integerGrid,physA,physB,offset] at coord <;> linarith
  · rcases wk with h|h <;> rw [h,eq'] at less₂ <;> omega

private def lower (z : Grid) (d : Dir) := if d=Dir.up then z+(0,1) else z
private theorem lower_anchor (z : Grid) (d : Dir) : anchor (lower z d) d=z := by cases d <;> simp [lower,anchor]

/-- Uniqueness of a lifted physical segment before any period quotient. -/
theorem plane_unique (z w : Grid) (d k : Dir) {t u : Time} (t₀ : 0<t.val) (t₁ : t.val<1)
    (eq : line z d t=line w k u) : z=w ∧ d=k ∧ t=u := by
  obtain ⟨h,dd,tu⟩ := lower_at (lower z d) (lower w k) d k t₀ t₁ (by simpa only [lower_anchor] using eq)
  subst k
  exact ⟨by simpa only [lower_anchor] using congrArg (fun s => anchor s d) h,rfl,tu⟩

/-- At an interior point of an original changed or unchanged edge the
physical edge and its parameter are unique among *all* projected edges. -/
theorem interior_unique (x y : X a b) (d k : Dir) {t u : Time} (t₀ : 0<t.val) (t₁ : t.val<1)
    (eq : edgePath x d t=edgePath y k u) : x=y ∧ d=k ∧ t=u := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  rw [←line_projects,←line_projects] at eq
  obtain ⟨i,hi,h⟩ := fiber eq
  have shift : line w k u + integerGrid i=line (w+i) k u := by unfold line; rw [map_add]; abel
  rw [shift] at h
  obtain ⟨h₁,h₂,h₃⟩ := lower_at (lower z d) (lower (w+i) k) d k t₀ t₁ (by simpa only [lower_anchor] using h)
  subst k
  have el := congrArg (fun t => anchor t d) h₁
  simp only [lower_anchor] at el
  have period : project a b i=0 := (QuotientAddGroup.eq_zero_iff _).2 hi
  exact ⟨by rw [el,map_add,period,add_zero],rfl,h₃⟩

theorem different_sides (x y : X a b) : point (false,x)≠point (true,y) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  intro eq
  have atA : point (false,project a b z)=Q a b (integerGrid z+physA) := by rw [map_add]; rfl
  have atB : point (true,project a b w)=Q a b (integerGrid w+physB) := by rw [map_add]; rfl
  rw [atA,atB] at eq
  obtain ⟨i,_,e⟩ := fiber eq
  have xc := congrArg Prod.fst e
  change (z.1:ℝ)+1/3=(w.1:ℝ)+2/3+(i.1:ℝ) at xc
  have h : (3:ℝ)*z.1=3*w.1+3*i.1+1 := by linarith
  have hz : 3*z.1=3*w.1+3*i.1+1 := by exact_mod_cast h
  omega

/-- Each original parametrized segment is a topological embedding in the
actual torus, including the endpoint cases. -/
theorem edge_embeds (x : X a b) (d : Dir) : IsEmbedding (edgePath x d) := by
  let : T1Space (Realization (lattice a b)) := QuotientAddGroup.t1Space_iff.mpr
    (grid_embedding.isClosedMap _ (isClosed_discrete _))
  have inj : Function.Injective (edgePath x d) := by
    intro t u eq
    by_cases ti : 0<t.val ∧ t.val<1
    · exact (interior_unique x x d d ti.1 ti.2 eq).2.2
    by_cases ui : 0<u.val ∧ u.val<1
    · exact (interior_unique x x d d ui.1 ui.2 eq.symm).2.2.symm
    have ends (s : Time) (hn : ¬(0<s.val ∧ s.val<1)) :
        s=(0:unitInterval) ∨ s=(1:unitInterval) := by
      have h := s.property
      rcases le_or_gt s.val 0 with l|l
      · exact Or.inl (Subtype.ext (le_antisymm l h.1))
      · exact Or.inr (Subtype.ext (le_antisymm h.2 (le_of_not_gt (fun k => hn ⟨l,k⟩))))
    rcases ends t ti with rfl|rfl <;> rcases ends u ui with rfl|rfl
    · rfl
    · exact (different_sides _ _ (((endpoints x d).1).symm.trans (eq.trans (endpoints x d).2))).elim
    · exact (different_sides _ _ (((endpoints x d).1).symm.trans (eq.symm.trans (endpoints x d).2))).elim
    · rfl
  exact ((continuous_segment _ _ _ _).isClosedEmbedding inj).isEmbedding

end
end Toroidal.PhysicalEdgeEmbedding
