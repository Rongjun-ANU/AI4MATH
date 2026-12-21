/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.StarSound

/-! Components in actual three-space. Keep polygon interiors,
one- and two-page side interiors and all vertices away from triple
edges. A vertex on a triple edge is deleted with the edge. -/
namespace JFlat.Disk.Spherical.Radial
noncomputable section
open Set Rays
abbrev Page (d : Grid) := d.graph.Site
variable {a : Table} {ts : Web} {d : Grid} {s : Soup} {i j : Page d} {p q : XYZ}

def face (i : Page d) := d.cell i.val
def polygon (a : Table) (i : Page d) := Rays.collapse a '' Closed a (face i)
def atCenter (a : Table) (i : Page d) := Rays.collapse a (center (face i))

def Part (a : Table) (i : Page d) (p : XYZ) : Prop :=
  ∃ x, Rays.collapse a x = p ∧ (Inner a (face i) x ∨
    (∃ e, e.side = true ∧ e.keys.Pairwise (· < ·) ∧ e.incl (face i) = true ∧
         (d.index e).length ≤ 2 ∧ Inner a e x) ∨
    (x ∈ Closed a (face i) ∧ ∃ v, VertexAt a v x ∧ ¬ Hits d v))

def regular (a : Table) (d : Grid) := {p | ∃ i : Page d, Part a i p}
def carrier (a : Table) (d : Grid) := ⋃ i : Page d, polygon a i

theorem contained (h : Part a i p) : p ∈ polygon a i := by
  obtain ⟨x,rfl,r⟩ := h
  refine ⟨x,?_,rfl⟩
  rcases r with z|⟨_,_,_,inc,_,z⟩|⟨z,_⟩
  · exact z.1
  · exact mono inc z.1
  · exact z

instance (d : Grid) : Finite (Page d) :=
  (List.finite_toSet d.graph.nodes).to_subtype

theorem compact_carrier (a : Table) (d : Grid) : IsCompact (carrier a d) :=
  isCompact_iUnion fun i => (compact a (face i)).image (continuous_collapse a)

theorem closed_piece (a : Table) (i : Page d) : IsClosed (polygon a i) :=
  ((compact _ _).image (continuous_collapse a)).isClosed

theorem regular_subset : regular a d ⊆ carrier a d := by
  rintro _ ⟨i,h⟩
  exact mem_iUnion.mpr ⟨i,contained h⟩

structure Spatial (a : Table) (ts : Web) (d : Grid) (s : Soup) : Prop where
  rays : valid a ts = true
  grid : Sound d ts s
  vertices : stars d = true

namespace Spatial
variable (H : Spatial a ts d s)

include H in
theorem admissible (i : Page d) : Ready a (face i) :=
  ready H.rays (H.grid.shape i.val i.property)

include H in
theorem contacts {e : Block} (k : e.side = true) (f : e.keys.Pairwise (· < ·))
    (r : e.incl (face i) = true) : i.val ∈ d.index e :=
  (H.grid.side _ i.property e (side_of_incl k f (H.grid.shape _ i.property) r)).1

include H in
theorem overlap (h : Part a i p) (u : p ∈ polygon a j) :
    d.graph.name i.val = d.graph.name j.val := by
  obtain ⟨x,rfl,k⟩ := h
  obtain ⟨y,hy,e⟩ := u
  have t : x ∈ Closed a (face i) := by
    rcases k with l|⟨_,_,_,r,_,v⟩|⟨z,_⟩
    · exact l.1
    · exact mono r v.1
    · exact z
  have hi := H.grid.shape _ i.property
  have hj := H.grid.shape _ j.property
  have eq := faithful H.rays (closed_in_cone hj hy) (closed_in_cone hi t) e
  subst y
  rcases k with l|⟨w,r,f,inc,n,m⟩|⟨_,v,r,k⟩
  · have z := face_eq hj hi (contact (H.admissible i) l hy)
    have same := congrArg d.index z
    rw [H.grid.tags _ i.property,H.grid.tags _ j.property] at same
    rw [List.singleton_inj.mp same]
  · have l := contact (side_ready (H.admissible i) r inc) m hy
    have b := H.contacts (i:=j) r f l
    have hit := H.grid.side _ i.property w (side_of_incl r f hi inc)
    exact ((hit.2.2.2 j.val b).2.2.resolve_left (by omega)).symm
  · have left := witness H.vertices i.property (corner_of (H.admissible i) r t) k
    have right := witness H.vertices j.property (corner_of (H.admissible j) r hy) k
    exact Sum.inl.inj (Option.some.inj (left.symm.trans right))

include H in
theorem centered (h : Part a i p) :
    connectedComponentIn (regular a d) p = connectedComponentIn (regular a d) (atCenter a i) := by
  obtain ⟨x,rfl,k⟩ := h
  have u : Part a i (Rays.collapse a x) := ⟨x,rfl,k⟩
  refine to_center ?_ ⟨i,u⟩ (H.admissible i) (fun z hz => ⟨i,z,rfl,Or.inl hz⟩)
  rcases k with l|⟨_,_,_,r,_,v⟩|⟨z,_⟩
  · exact l.1
  · exact mono r v.1
  · exact z

include H in
theorem center_mem (i : Page d) : Part a i (atCenter a i) :=
  ⟨_,rfl,Or.inl (central (H.admissible i))⟩

include H in
theorem joined (b : d.graph.related i j) :
    connectedComponentIn (regular a d) (atCenter a i) =
      connectedComponentIn (regular a d) (atCenter a j) := by
  obtain ⟨e,k,m,n,t,f⟩ := H.grid.adjacent (i.val,j.val) b
  have z := central (side_ready (H.admissible i) k m)
  have l : (d.index e).length ≤ 2 := by rw [t]; simp
  have r : Part a i (Rays.collapse a (center e)) := ⟨_,rfl,Or.inr (Or.inl ⟨e,k,f,m,l,z⟩)⟩
  have s' : Part a j (Rays.collapse a (center e)) := ⟨_,rfl,Or.inr (Or.inl ⟨e,k,f,n,l,z⟩)⟩
  exact (H.centered r).symm.trans (H.centered s')

def cover (a : Table) (d : Grid) (P : ℕ → Prop) :=
  ⋃ i : Page d, ⋃ (_ : P (d.graph.name i.val)), polygon a i

theorem closed_cover (P : ℕ → Prop) : IsClosed (cover a d P) :=
  isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => closed_piece a i

include H in
theorem separate (h : Part a i p) (u : Part a j q)
    (k : connectedComponentIn (regular a d) p = connectedComponentIn (regular a d) q) :
    Quot.mk d.graph.related i = Quot.mk _ j := by
  apply Graph.connected H.grid.links
  by_contra ne
  let n := d.graph.name i.val
  let S := connectedComponentIn (regular a d) p
  let A := cover a d (· = n)
  let B := cover a d (· ≠ n)
  have one : p ∈ S ∩ A := ⟨mem_connectedComponentIn (show p ∈ regular a d from ⟨i,h⟩),
    mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨rfl,contained h⟩⟩⟩
  have two : q ∈ S ∩ B := ⟨k.ge (mem_connectedComponentIn (show q ∈ regular a d from ⟨j,u⟩)),
    mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Ne.symm ne,contained u⟩⟩⟩
  have sub : S ⊆ A ∪ B := by
    intro z hz
    obtain ⟨l,hl⟩ := connectedComponentIn_subset _ _ hz
    by_cases e : d.graph.name l.val = n
    · exact Or.inl (mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨e,contained hl⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨e,contained hl⟩⟩)
  obtain ⟨z,hz,l,r⟩ := isPreconnected_closed_iff.mp (show IsPreconnected S from
      isPreconnected_connectedComponentIn)
    A B (closed_cover _) (closed_cover _) sub ⟨p,one⟩ ⟨q,two⟩
  obtain ⟨v,hv⟩ := connectedComponentIn_subset _ _ hz
  simp only [A,B,cover,mem_iUnion] at l r
  obtain ⟨i',hi,pi⟩ := l
  obtain ⟨j',hj,pj⟩ := r
  exact hj (((H.overlap hv pj).symm.trans (H.overlap hv pi)).trans hi)

abbrev Facets (a : Table) (d : Grid) :=
  {C : Set XYZ // ∃ x ∈ regular a d, connectedComponentIn (regular a d) x = C}

def component (H : Spatial a ts d s) : d.graph.Component → Facets a d :=
  Quot.lift (fun i => ⟨_,atCenter a i,⟨i,H.center_mem i⟩,rfl⟩)
    (fun _ _ b => Subtype.ext (H.joined b))

theorem bijective : Function.Bijective H.component := by
  constructor
  · intro r t
    induction r using Quot.inductionOn with
    | _ i =>
      induction t using Quot.inductionOn with
      | _ j =>
        intro e
        exact H.separate (H.center_mem i) (H.center_mem j) (congrArg Subtype.val e)
  · rintro ⟨_,x,⟨i,p⟩,rfl⟩
    exact ⟨Quot.mk _ i,Subtype.ext (H.centered p).symm⟩

def facets (H : Spatial a ts d s) (m : (raw s).certified) : Region s ≃ Facets a d :=
  (Equiv.mk (H.grid.lift m) (H.grid.descend m) (H.grid.left m) (H.grid.right m)).trans
    (Equiv.ofBijective _ H.bijective)

theorem on_page (m : (raw s).certified) (h : Part a i p) :
    (H.facets m (Quot.mk _ (H.grid.project i))).val =
      connectedComponentIn (regular a d) p := by
  have q := H.grid.right m (Quot.mk _ i)
  change (H.component (H.grid.lift m (H.grid.descend m (Quot.mk _ i)))).val = _
  rw [q]
  exact (H.centered h).symm

end Spatial
end
end JFlat.Disk.Spherical.Radial
