/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellArcs

/-! Drawing the prescribed boundary before selecting any face.
All source assumptions are about incidence of a finite labelled
polygonal drawing in the plane. Cyclic order and face disks enter
separately in the construction of the reductions. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Prescribed
noncomputable section
open Set Topology
open PL (Space Plane xy)
open Terminal (Strand Ends)
open scoped Classical

variable {P : Diagram} {W : Set Plane} {w : Web} {k : ℝ}
  {i j : ℕ} {u : Plane} {R : Sketch}

def traceEdge (P : Diagram) (i : ℕ) := view P (· = i)

theorem trace_sub (P : Diagram) (i : ℕ) : traceEdge P i ⊆ view P all := by
  rintro x ⟨e,h,_,t⟩
  exact ⟨e,h,trivial,t⟩

structure PlaneDrawing (P : Diagram) (w : Web) (W : Set Plane) : Prop where
  plan : Plan P
  finite : W.Finite
  uses : ∀ e ∈ P, e.1 ∈ edges w
  vertices : ∀ x ∈ W, ∃ v ∈ w, ∀ i, x ∈ traceEdge P i ↔ i ∈ labels v
  separate : ∀ i j, i ≠ j → traceEdge P i ∩ traceEdge P j ⊆ W
  arcs : ∀ i ∈ edges w, ∃ a ∈ W, ∃ b ∈ W, Arc a b (traceEdge P i) ∧
    ∀ x ∈ traceEdge P i, x ∈ W → x = a ∨ x = b
  verticesAtFlags : ∃ point : Vertex → Plane,
    ∀ u ∈ w.flatMap Rotation.flags, point u ∈ W ∧
      (∀ i ∈ labels u, point u ∈ traceEdge P i) ∧
      ∀ v ∈ w.flatMap Rotation.flags, v ∉ Rotation.flags u → point u ≠ point v

namespace PlaneDrawing
variable (d : PlaneDrawing P w W) (m : Positioned k P R)

include d in
theorem subset : W ⊆ view P all := by
  intro x h
  obtain ⟨u,_,e⟩ := d.vertices x h
  exact trace_sub P u.1 ((e u.1).mpr (by simp [labels]))

include d in
theorem active (i : ℕ) {x : Plane} (a : x ∈ traceEdge P i) : i ∈ edges w := by
  obtain ⟨e,v,r,t⟩ := a
  change e.1 = i at r
  exact r ▸ d.uses e v

include m in
theorem on_edge (h : u ∈ view P all) :
    put k u ∈ edge R i ↔ u ∈ traceEdge P i := by
  rw [edge,m.matching]
  constructor
  · rintro ⟨v,l,r⟩
    exact (m.fits.inj m.pos (trace_sub _ _ l) h r) ▸ l
  · exact mem_image_of_mem _

include d m in
theorem run (i : ℕ) (a : i ∈ edges w) :
    ∃ x ∈ put k '' W, ∃ y ∈ put k '' W,
      Ends (put k '' W) R i x y ∧ CellTree (edge R i) := by
  obtain ⟨x,v,y,t,e,q⟩ := d.arcs i a
  obtain ⟨r,s⟩ := e.lift m.pos (m.box (· = i))
  have g : edge R i = put k '' traceEdge P i := m.matching _
  simp only [Ends,g]
  refine ⟨_,mem_image_of_mem _ v,_,mem_image_of_mem _ t,⟨r,?_⟩,s⟩
  rintro _ ⟨u,l,rfl⟩ ⟨z,b,f⟩
  have j := m.fits.inj m.pos (d.subset b) (trace_sub _ _ l) f
  rcases q u l (j ▸ b) with o|o
  · exact .inl (congrArg _ o)
  · exact .inr (congrArg _ o)

include d m in
theorem drawing (q : Curves R) (r : Uses w R) : Drawing w R (put k '' W) := by
  refine ⟨q,r,d.finite.image _,?_,?_,?_,?_⟩
  · rintro _ ⟨u,h,rfl⟩
    obtain ⟨v,t,e⟩ := d.vertices _ h
    exact ⟨v,t,fun i => (on_edge m (d.subset h)).trans (e i)⟩
  · intro i a
    obtain ⟨_,b,_,c,⟨v,f⟩,_⟩ := d.run m i a
    exact trace_interval v b c f
  · intro i j a
    rw [edge,edge,m.matching,m.matching]
    rintro _ ⟨⟨x,b,rfl⟩,⟨y,c,f⟩⟩
    have e := m.fits.inj m.pos (trace_sub _ _ c) (trace_sub _ _ b) f
    exact mem_image_of_mem _ (d.separate i j a ⟨b,e ▸ c⟩)
  · intro i a
    obtain ⟨_,_,_,_,_,p⟩ := d.run m i a
    exact p

include d m in
theorem embedded : Terminal.Embedded w R (put k '' W) := by
  obtain ⟨pt,g⟩ := d.verticesAtFlags
  refine ⟨put k ∘ pt,?_⟩
  intro u a v b ne
  obtain ⟨x,j,t⟩ := g u a
  obtain ⟨y,l,_⟩ := g v b
  have distinct : put k (pt u) ≠ put k (pt v) :=
    fun e => t v b ne (m.fits.inj m.pos (d.subset x) (d.subset y) e)
  refine ⟨distinct,?_⟩
  intro i r q
  obtain ⟨s,_,z,_,e,_⟩ := d.run m i (d.active i (j i r))
  have p := e.2 _ ((on_edge m (d.subset x)).mpr (j i r)) (mem_image_of_mem _ x)
  have h := e.2 _ ((on_edge m (d.subset y)).mpr (l i q)) (mem_image_of_mem _ y)
  change Ends (put k '' W) R i (put k (pt u)) (put k (pt v))
  rcases p with p|p <;> rcases h with h|h
  · exact (distinct (p.trans h.symm)).elim
  · rw [p,h]; exact e
  · rw [p,h]; exact e.swap
  · exact (distinct (p.trans h.symm)).elim

include d in
theorem prepare_lift :
    ∃ k, Positioned k P (raise k P) ∧ Drawing w (raise k P) (put k '' W) ∧
      Terminal.Embedded w (raise k P) (put k '' W) ∧
      large k '' lens.diagram (put k '' W) = W ∧
      ∀ I, large k '' lens.diagram (showAt I (raise k P)) = view P I := by
  obtain ⟨k,t,a⟩ := prepare d.plan
  have r : Uses w (raise k P) := by
    intro e h
    obtain ⟨j,q,rfl⟩ := List.mem_map.mp h
    exact d.uses _ q
  exact ⟨k,t,d.drawing t a r,d.embedded t,
    project t.pos (fun u i => t.fits u (d.subset i)),t.exact⟩

end PlaneDrawing
end
end JFlat.Disk.Unbounded.Shell.Joint.Prescribed
