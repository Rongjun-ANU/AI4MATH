/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PageImages

/-! Each point in the projected grid has a unique relatively open
cell. The names of vertices and sides are shared by all their incident
pages. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount
noncomputable section
open Set Topology Rays Radial
open scoped Classical
variable {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : ℕ}
  {b e : Block} {H : Common w a ts d s n} {V : View w} {x : Coeff}

def node (v : Pair) : Block := ⟨[v.1],v.2,v.2⟩

def points (b : Block) := (Radial.corners b).toFinset.image node
def lines (b : Block) := b.sides.toFinset

theorem node_inj : Function.Injective node := by
  rintro ⟨i,j⟩ ⟨m,n⟩
  simp [node]

theorem point_in (m : e ∈ points b) (l : b.lo ≤ b.hi) :
    e.incl b = true ∧ e.keys.length = 1 ∧ e.lo = e.hi := by
  obtain ⟨v,h,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨i,a,z⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl|rfl <;> simp [node,included,a,l]

theorem line_in (m : e ∈ lines b) (l : b.lo ≤ b.hi) :
    e.incl b = true ∧ e.side = true := by
  obtain ⟨v,q⟩ := List.mem_filter.mp (List.mem_eraseDups.mp (List.mem_toFinset.mp m))
  obtain ⟨t,h,u⟩ := List.mem_flatMap.mp v
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  have f := VertexLink.sub_keys h
  rcases u with rfl|rfl|rfl <;> exact ⟨included.mpr ⟨by simp [l],by simp [l],fun _ a => f a⟩,q⟩

theorem Good.point (g : Good H b) (m : e ∈ points b) : Good H e := by
  have h := point_in m g.ready.2.1
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp m
  exact g.sub (by simp [node]) (by simp [node]) h.1 le_rfl

theorem Good.line (g : Good H b) (m : e ∈ lines b) : Good H e := by
  have h := line_in m g.ready.2.1
  exact ⟨side_ready g.ready h.2 h.1,side_sorted g.ord (List.mem_toFinset.mp m),
    (mono h.1).trans g.inside⟩

theorem Good.face (H : Common w a ts d s n) (i : Page d) : Good H (Radial.face i) :=
  ⟨H.spatial.admissible i,(sizes (H.spatial.grid.shape _ i.property)).1,
    fun _ h => mem_iUnion.mpr ⟨i,h⟩⟩

theorem unique (p : Good H b) (q : Good H e) {y : XYZ} (m : y ∈ region H V b)
    (l : y ∈ region H V e) : b = e := by
  obtain ⟨x,h,rfl⟩ := m
  obtain ⟨z,k,t⟩ := l
  change Inner a b x at h
  change Inner a e z at k
  obtain rfl := injective H V (q.inside k.1) (p.inside h.1) t
  obtain ⟨l,r,s⟩ := included.mp (contact p.ready h k.1)
  obtain ⟨v,u,d⟩ := included.mp (contact q.ready k h.1)
  have f := sublist_sorted p.ord q.ord s
  have g := sublist_sorted q.ord p.ord d
  have a := f.eq_of_length (Nat.le_antisymm f.length_le g.length_le)
  have j := Nat.le_antisymm l v
  have i := Nat.le_antisymm r u
  cases b; cases e
  simp_all only

theorem to_point (g : Good H b) (h : e.incl b = true) (u : e.keys.length = 1)
    (l : e.lo = e.hi) : e ∈ points b := by
  obtain ⟨i,v⟩ := List.length_eq_one_iff.mp u
  obtain ⟨s,r,d⟩ := included.mp h
  have step := g.ready.2.2.1
  refine Finset.mem_image.mpr ⟨(i,e.lo),List.mem_toFinset.mpr ?_,?_⟩
  · refine List.mem_flatMap.mpr ⟨i,d i (by simp [v]),?_⟩
    rcases (show e.lo = b.lo ∨ e.lo = b.hi by omega) with z|z <;> simp [z]
  · cases e
    simp_all [node]

theorem side_parts (g : Good H b) (h : b.side = true) (hx : x ∈ Radial.Closed a b) :
    Inner a b x ∨ ∃ e ∈ points b, Inner a e x := by
  obtain ⟨u,ord,ne,inc,t⟩ := smallest g.ready g.ord hx
  have p := side_length h
  obtain ⟨l,r,d⟩ := included.mp inc
  have f := sublist_sorted ord g.ord d
  have k := f.length_le
  have m := List.length_pos_of_ne_nil ne
  have z : u.lo ≤ u.hi := by
    have y := closed_iff.mp t.1
    exact_mod_cast le_trans y.2.2.1 y.2.2.2.1
  by_cases q : u.keys.length = 1 ∧ u.lo = u.hi
  · exact .inr ⟨u,to_point g inc q.1 q.2,t⟩
  have s : u.side = true := by
    simp only [Block.side,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
    omega
  exact .inl ((subside h s g.ord ord inc) ▸ t)

theorem face_parts (g : Good H b) (h : b.sane ts = true) (hx : x ∈ Radial.Closed a b) :
    Inner a b x ∨ ∃ e ∈ points b ∪ lines b, Inner a e x := by
  obtain ⟨u,ord,ne,inc,t⟩ := smallest g.ready g.ord hx
  rcases Radial.classify h ord ne inc t with rfl|k|⟨i,j,l⟩
  · exact .inl t
  · exact .inr ⟨u,Finset.mem_union.mpr (.inr (List.mem_toFinset.mpr (side_of_incl k ord h inc))),t⟩
  · exact .inr ⟨u,Finset.mem_union.mpr (.inl (to_point g inc (by simp [j]) l)),t⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount
