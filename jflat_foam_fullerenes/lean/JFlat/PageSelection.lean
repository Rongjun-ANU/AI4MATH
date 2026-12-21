/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PageMeasure

/-! The executable list selects precisely the surviving page indices.
Its cell names are distinct by the grid index certificate. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount
noncomputable section
open Set Topology Rays Radial
open scoped Classical
variable {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : ℕ}
  {b e : Block} {H : Common w a ts d s n} {V : View w} {x : Coeff}

def chosen (d : Grid) (f : ℕ → ℕ) (k : ℕ) := (Retain.selected d f k).map Prod.fst

theorem lookup {r : Block × ℕ} {i : ℕ} (m : (r,i) ∈ d.cells.toList.zipIdx) :
    i ∈ d.graph.nodes ∧ r.1 = d.cell i ∧ r.2 = d.owner i := by
  obtain ⟨h,e⟩ := List.mem_zipIdx' m
  have l : i < d.cells.size := by simpa using h
  have v : r = d.cells[i] := by simpa using e
  rw [Grid.cell,Grid.owner,getElem!_pos d.cells i l,v]
  exact ⟨List.mem_range.mpr l,rfl,rfl⟩

theorem distinct (h : Radial.Sound d ts s) (f : ℕ → ℕ) (k : ℕ) : (chosen d f k).Nodup := by
  rw [chosen,Retain.selected,List.map_map]
  apply List.Nodup.map_on _ (List.Nodup.filter _ (List.Nodup.of_map Prod.snd
    (by rw [List.zipIdx_map_snd]; exact List.nodup_range')))
  rintro ⟨x,i⟩ p ⟨y,j⟩ q e
  obtain ⟨a,u,v⟩ := lookup (List.mem_filter.mp p).1
  obtain ⟨b,z,t⟩ := lookup (List.mem_filter.mp q).1
  have eq : d.cell i = d.cell j := u.symm.trans ((show x.1 = y.1 from e).trans z)
  have r := h.tags i a
  rw [eq,h.tags j b] at r
  obtain rfl := List.singleton_inj.mp r
  exact Prod.ext (Prod.ext (u.trans z.symm) (v.trans t.symm)) rfl

theorem selection {f : ℕ → ℕ} {k : ℕ} :
    b ∈ chosen d f k ↔ ∃ i : Page d, f i.val ≠ k ∧ b = face i := by
  constructor
  · rintro m
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨⟨x,i⟩,p,rfl⟩ := List.mem_map.mp h
    obtain ⟨q,t⟩ := List.mem_filter.mp p
    obtain ⟨l,e,_⟩ := lookup q
    exact ⟨⟨i,l⟩,bne_iff_ne.mp t,e⟩
  · rintro ⟨i,u,rfl⟩
    have l : i.val < d.cells.size := List.mem_range.mp i.property
    refine List.mem_map.mpr ⟨d.cells[i.val],List.mem_map.mpr ⟨(d.cells[i.val],i.val),
      List.mem_filter.mpr ⟨?_,bne_iff_ne.mpr u⟩,rfl⟩,?_⟩
    · simp [List.mem_zipIdx_iff_getElem?,l]
    · rw [face,Grid.cell,getElem!_pos d.cells i.val l]

def vertices (L : List Block) := (L.flatMap Radial.corners).toFinset.image node
def edgesOf (L : List Block) := (L.flatMap Block.sides).toFinset
def all (L : List Block) := (vertices L ∪ edgesOf L) ∪ L.toFinset

theorem vertices_mem {L : List Block} : e ∈ vertices L ↔ ∃ b ∈ L, e ∈ points b := by
  simp only [vertices,points,Finset.mem_image,List.mem_toFinset,List.mem_flatMap]
  constructor
  · rintro ⟨x,⟨b,p,q⟩,rfl⟩
    exact ⟨b,p,x,q,rfl⟩
  · rintro ⟨b,p,x,q,rfl⟩
    exact ⟨x,⟨b,p,q⟩,rfl⟩

theorem edges_mem {L : List Block} : e ∈ edgesOf L ↔ ∃ b ∈ L, e ∈ lines b := by
  simp [edgesOf,lines]

def Valid (H : Common w a ts d s n) (L : List Block) :=
  ∀ b ∈ L, Good H b ∧ b.sane ts = true

theorem valid_selection (H : Common w a ts d s n) (f : ℕ → ℕ) (k : ℕ) :
    Valid H (chosen d f k) := by
  intro b m
  obtain ⟨i,_,rfl⟩ := selection.mp m
  exact ⟨Good.face H i,H.spatial.grid.shape _ i.property⟩

variable {L : List Block}

theorem vertex_shape (g : Valid H L) (m : e ∈ vertices L) :
    Good H e ∧ e.keys.length = 1 ∧ e.lo = e.hi := by
  obtain ⟨b,p,q⟩ := vertices_mem.mp m
  have u := (g b p).1
  exact ⟨u.point q,(point_in q u.ready.2.1).2⟩

theorem edge_shape (g : Valid H L) (m : e ∈ edgesOf L) : Good H e ∧ e.side = true := by
  obtain ⟨b,p,q⟩ := edges_mem.mp m
  have u := (g b p).1
  exact ⟨u.line q,(line_in q u.ready.2.1).2⟩

theorem all_values (h : Law H V) (g : Valid H L) (m : e ∈ all L) :
    Good H e ∧ Integral H V e := by
  rcases Finset.mem_union.mp m with u|u
  · rcases Finset.mem_union.mp u with v|v
    · obtain ⟨p,k,l⟩ := vertex_shape g v
      exact ⟨p,point_value h p k l⟩
    · obtain ⟨p,k⟩ := edge_shape g v
      exact ⟨p,line_value h p k⟩
  · obtain ⟨p,k⟩ := g _ (List.mem_toFinset.mp u)
    exact ⟨p,page_value h p k⟩

theorem alternating (g : Valid H L) (n : L.Nodup) :
    (∑ b ∈ all L, sign b) =
      ((L.flatMap Radial.corners).toFinset.card : ℤ) - (L.flatMap Block.sides).toFinset.card +
        L.length := by
  have p : Disjoint (vertices L) (edgesOf L) := by
    apply Finset.disjoint_left.mpr
    intro e m t
    obtain ⟨_,k,u⟩ := vertex_shape g m
    have h := side_length (edge_shape g t).2
    omega
  have q : Disjoint (vertices L ∪ edgesOf L) L.toFinset := by
    apply Finset.disjoint_left.mpr
    intro e m t
    have h := (g e (List.mem_toFinset.mp t)).2
    rcases Finset.mem_union.mp m with v|v
    · have := (vertex_shape g v).2.1
      have := (sizes h).2.2.1
      omega
    exact no_side h (edge_shape g v).2
  have v (e) (m : e ∈ vertices L) : sign e = 1 := by
    obtain ⟨_,k,l⟩ := vertex_shape g m
    simp [sign,Block.side,k,l]
  have i (e) (m : e ∈ edgesOf L) : sign e = -1 := by simp [sign,(edge_shape g m).2]
  have j (e) (m : e ∈ L.toFinset) : sign e = 1 := by
    simp [sign,no_side (g _ (List.mem_toFinset.mp m)).2]
  rw [all,Finset.sum_union q,Finset.sum_union p,Finset.sum_congr rfl v,
    Finset.sum_congr rfl i,Finset.sum_congr rfl j]
  simp [vertices,edgesOf,List.toFinset_card_of_nodup n,Finset.card_image_of_injective _ node_inj,
    sub_eq_add_neg]

theorem count (h : Law H V) (f : ℕ → ℕ) (k : ℕ) :
    Sweep.Measure 3 (Sweep.char (unionOf H V (all (chosen d f k)))) (Retain.pageEuler d f k) := by
  have g := valid_selection H f k
  have u := total (all (chosen d f k)) (fun _ m => all_values h g m)
  rw [alternating g (distinct H.spatial.grid f k)] at u
  simpa only [chosen,Retain.pageEuler,List.flatMap_map,List.length_map] using u

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount
