/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellStandard
import JFlat.SewnCertificate
import JFlat.FilmSupport

/-! A closed star assembled from finitely many triangles gives a chart
when the two projections of its graph are injective and both images
contain neighborhoods of the chosen points. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Set Topology Filter Tri
open Unbounded.Shell.Joint
open Rays (XYZ)
open scoped Classical
namespace StripChart

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [Zero Y]
  {S : Set XYZ} {T : Set Y} {x : XYZ}

theorem open_part {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {f : E → F} (e : IsEmbedding f) {U : Set E} (o : IsOpen U)
    (m : ∀ u ∈ U, f u ∈ interior (range f)) :
    IsOpenEmbedding (fun u : U => f u.val) := by
  refine ⟨e.comp IsEmbedding.subtypeVal,?_⟩
  obtain ⟨V,q,h⟩ := e.isInducing.image_eq_isOpen_inter_range o
  have eq : (range fun u : U => f u.val) = V ∩ interior (range f) := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨(h.subset (mem_image_of_mem f u.property)).1,m _ u.property⟩
    · rintro ⟨a,b⟩
      obtain ⟨u,k,rfl⟩ := h.symm.subset ⟨a,interior_subset b⟩
      exact ⟨⟨u,k⟩,rfl⟩
  rw [eq]
  exact q.inter isOpen_interior

theorem chart {G : Set (XYZ × Y)} (k : IsCompact G)
    (uniq : ∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 ↔ p.2 = q.2)
    (base : (x,0) ∈ G)
    (maps : ∀ p ∈ G, p.1 ∈ S ∧ p.2 ∈ T)
    (left : ∀ᶠ z in 𝓝 x, z ∈ S → ∃ y, (z,y) ∈ G)
    (right : ∀ᶠ y in 𝓝 (0:Y), y ∈ T → ∃ z, (z,y) ∈ G) :
    Neighborhood S x T 0 := by
  let _ : CompactSpace G := isCompact_iff_compactSpace.mp k
  let i : G → S := fun p => ⟨p.val.1,(maps _ p.property).1⟩
  let j : G → T := fun p => ⟨p.val.2,(maps _ p.property).2⟩
  let p : G := ⟨(x,0),base⟩
  have hi : IsEmbedding i := ((show Continuous i by unfold i; fun_prop).isClosedEmbedding (by
    intro u v e
    have h : u.val.1 = v.val.1 := congrArg Subtype.val e
    exact Subtype.ext (Prod.ext h ((uniq _ u.property _ v.property).mp h)))).isEmbedding
  have hj : IsEmbedding j := ((show Continuous j by unfold j; fun_prop).isClosedEmbedding (by
    intro u v e
    have h : u.val.2 = v.val.2 := congrArg Subtype.val e
    exact Subtype.ext (Prod.ext ((uniq _ u.property _ v.property).mpr h) h))).isEmbedding
  let U := (i ⁻¹' interior (range i)) ∩ (j ⁻¹' interior (range j))
  have op : IsOpen U := (isOpen_interior.preimage hi.continuous).inter
    (isOpen_interior.preimage hj.continuous)
  have a : i p ∈ interior (range i) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(continuous_subtype_val.tendsto (i p)).eventually left] with u hu
    obtain ⟨y,m⟩ := hu u.property
    exact ⟨⟨(u.val,y),m⟩,rfl⟩
  have b : j p ∈ interior (range j) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(continuous_subtype_val.tendsto (j p)).eventually right] with v hv
    obtain ⟨z,m⟩ := hv v.property
    exact ⟨⟨(z,v.val),m⟩,rfl⟩
  exact ⟨U,inferInstance,⟨p,a,b⟩,_,_,open_part hi op (fun _ h => h.1),
    open_part hj op (fun _ h => h.2),rfl,rfl⟩

abbrev Param := ℝ × ℝ
def simplex : Set Param := {u | 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1+u.2 ≤ 1}

theorem compact_simplex : IsCompact simplex := by
  have e : simplex = ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)) ∩ {u : Param | u.1+u.2 ≤ 1} := by
    ext u
    simp only [simplex,Set.mem_ofPred_eq,mem_inter_iff,mem_prod,mem_Icc]
    exact ⟨fun ⟨a,b,c⟩ => ⟨⟨⟨a,by linarith⟩,⟨b,by linarith⟩⟩,c⟩,fun m =>
      ⟨m.1.1.1,m.1.2.1,m.2⟩⟩
  rw [e]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

def tri (p q r : Node) (u : Param) : XYZ :=
  bary p.point q.point r.point (1-u.1-u.2) u.1 u.2

theorem on_page (p q r : Node) : tri p q r '' simplex = page p.point q.point r.point := by
  ext z
  constructor
  · rintro ⟨⟨u,v⟩,⟨i,j,k⟩,rfl⟩
    exact ⟨1-u-v,u,v,by dsimp at *; linarith,i,j,by ring,rfl⟩
  · rintro ⟨s,u,v,i,j,k,e,rfl⟩
    have eq : s = 1-u-v := by linarith
    exact ⟨(u,v),⟨j,k,by dsimp; linarith⟩,by rw [eq]; rfl⟩

theorem param_chart {D L : List Cell} (inc : Incident D x L)
    (p q r : Cell → Node) (tile : ∀ A ∈ L, page (p A).point (q A).point (r A).point = Closed A)
    (g : Cell → Param → Y) (cont : ∀ A, Continuous (g A))
    (unique : ∀ A ∈ L, ∀ B ∈ L, ∀ u ∈ simplex, ∀ v ∈ simplex,
      tri (p A) (q A) (r A) u = tri (p B) (q B) (r B) v ↔ g A u = g B v)
    (base : ∃ A ∈ L, ∃ u ∈ simplex, tri (p A) (q A) (r A) u = x ∧ g A u = 0)
    (maps : ∀ A ∈ L, ∀ u ∈ simplex, g A u ∈ T)
    (onto : ∀ᶠ y in 𝓝 (0:Y), y ∈ T → ∃ A ∈ L, ∃ u ∈ simplex, g A u = y) :
    Neighborhood (support D) x T 0 := by
  let f := fun A u => (tri (p A) (q A) (r A) u,g A u)
  let G := ⋃ A ∈ ({A | A ∈ L} : Set Cell), f A '' simplex
  have finite : ({A | A ∈ L} : Set Cell).Finite := L.finite_toSet
  have k : IsCompact G := by
    apply finite.isCompact_biUnion
    intro A _
    apply compact_simplex.image
    exact Continuous.prodMk (by unfold tri bary; fun_prop) (cont A)
  have page_eq (A) (h : A ∈ L) :
      tri (p A) (q A) (r A) '' simplex = Closed A := (on_page _ _ _).trans (tile _ h)
  refine chart k ?_ ?_ ?_ ?_ ?_
  · intro a i b j
    obtain ⟨A,m,u,h,rfl⟩ := mem_iUnion₂.mp i
    obtain ⟨B,n,v,l,rfl⟩ := mem_iUnion₂.mp j
    exact unique A m B n u h v l
  · obtain ⟨A,m,u,h,b,e⟩ := base
    exact mem_iUnion₂.mpr ⟨A,m,u,h,Prod.ext b e⟩
  · intro a i
    obtain ⟨A,m,u,h,rfl⟩ := mem_iUnion₂.mp i
    exact ⟨⟨A,((inc A).mp m).1,(page_eq A m).subset ⟨u,h,rfl⟩⟩,maps A m u h⟩
  · obtain ⟨U,o,m,l⟩ := local_union inc
    filter_upwards [o.mem_nhds m] with z hz
    intro a
    obtain ⟨A,b,h⟩ := (l.subset ⟨hz,a⟩).2
    obtain ⟨u,k,rfl⟩ := (page_eq A b).symm.subset h
    exact ⟨_,mem_iUnion₂.mpr ⟨A,b,u,k,rfl⟩⟩
  · filter_upwards [onto] with y hy
    intro a
    obtain ⟨A,b,u,k,rfl⟩ := hy a
    exact ⟨_,mem_iUnion₂.mpr ⟨A,b,u,k,rfl⟩⟩

end StripChart

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
