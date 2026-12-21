/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FilmRail

/-! The image of all retained boundary edges equals the union of
the corresponding open bar interiors and all boundary vertices. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount
noncomputable section
open Set Topology Sewn Sewn.Film Tri
open Rays (XYZ)
open scoped Classical
variable {S : List Cell} {A : Cell} {x y : XYZ} {u v : Node} {e : Node × Node}

open Film.Boundary
variable {a : Input} {j : ℕ} {w : Web} {c : Paint} {k d f : ℕ}
  {s : ℤ} {r : Spherical.Ring}

def retained (L : View w) (c : Paint) (k : ℕ) :=
  {u | ∃ d ∈ edges w, hue c d ≠ k ∧ u ∈ stroke L d}

variable {L : View w} (D : Boundary.Drawing L s r)

include D in
theorem compact_edge (p : d ∈ edges w) : IsCompact (stroke L d) := by
  rw [(D.edges_drawn d p).2]
  have q (u v : PL.Plane) : IsCompact (Boundary.segment u v) := by
    have e : Boundary.segment u v = blend u v '' Icc (0:ℝ) 1 := by ext; simp [Boundary.segment,and_assoc]
    rw [e]
    exact isCompact_Icc.image (by unfold blend; fun_prop)
  exact q _ _

include D in
theorem compact_cut (c : Paint) (k : ℕ) : IsCompact (retained L c k) := by
  let I := {d | d ∈ edges w ∧ hue c d ≠ k}
  have f := (edges w).finite_toSet.subset (show I ⊆ _ from fun _ h => h.1)
  have eq : retained L c k = ⋃ d ∈ I, stroke L d := by ext; simp [I,retained,and_assoc]
  rw [eq]
  exact f.isCompact_biUnion fun d p => compact_edge D p.1

include D in
theorem closure_cut (o : AtRim L) (T : Body L) :
    closure (T.traceSet c k) = T.lid '' retained L c k := by
  have g : Continuous T.lid := by unfold Body.lid PL.atLevel; fun_prop
  apply Subset.antisymm
  · refine closure_minimal ?_ ((compact_cut D c k).image g).isClosed
    rintro _ ⟨u,d,h,⟨z,m,_,rfl⟩,n,rfl⟩
    exact ⟨_,⟨d,h,n,_,m,rfl⟩,rfl⟩
  · rintro _ ⟨u,⟨d,h,n,y⟩,rfl⟩
    have f : MapsTo T.lid {v | rim L d v} (T.traceSet c k) :=
      fun v p => ⟨v,d,h,p,n,rfl⟩
    exact f.closure g (Intrinsic.edge_dense D o h y)

include D in
theorem vert_retained (t : Exhaust.Tait w (hue c)) (_p : k < 3) {i : ℕ} (b : i < w.length) :
    Boundary.site L i ∈ retained L c k := by
  obtain ⟨l,g,u⟩ : ∃ l, l < 3 ∧ l ≠ k := by
    by_cases h : k = 0
    · exact ⟨1,by omega⟩
    · exact ⟨0,by omega⟩
  obtain ⟨e,y,z⟩ := Intrinsic.star_color t b l g
  obtain ⟨a,_,m⟩ := D.star i b e y
  exact ⟨e,a,by rwa [z],by rw [m]; exact left_mem⟩

theorem open_bar (w : Web) (d : ℕ) :
    (Part.bar (edge w d)).region =
    Sweep.line (vertex w (sorted w d).1).point (vertex w (sorted w d).2).point := by
  unfold edge spoke
  split
  · rfl
  ext x
  constructor <;> rintro ⟨u,h,t,rfl⟩ <;> refine ⟨1-u,by linarith,by linarith,?_⟩ <;>
    simp [mix,add_comm]

def raise (z : ℝ) (x : XYZ) := PL.axis z 1 x
def region (l : List Part) := {x | ∃ i ∈ l, x ∈ i.region}

theorem point_image (h : sighted w = true) (T : Body (chart w h)) (i : ℕ) :
    raise (T.height+1) (vertex w i).point = T.lid (Boundary.site (chart w h) i) := by
  rw [raise,PL.axis,Body.lid,vertex,node_xy h]
  simp [Boundary.site,PL.up,Node.point,node,Film.projected,Film.band]

theorem cut {h : sighted a.web[j]! = true} (ok : test (scene a j) = true)
    (D : Boundary.Drawing (chart _ h) s r) (t : Exhaust.Tait a.web[j]! (hue c)) (p : k < 3)
    (T : Body (chart _ h)) :
    T.lid '' retained (chart _ h) c k = raise (T.height+1) '' region (list a.web[j]! c k) := by
  let w := a.web[j]!
  have vert (i : ℕ) (q : i < w.length) : (vertex w i).point ∈ region (list w c k) :=
    ⟨Part.pt _,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr q,rfl⟩)),rfl⟩
  have side (d : ℕ) (u : ℝ) :
      raise (T.height+1) (mix (vertex w (sorted w d).1).point (vertex w (sorted w d).2).point u) =
        T.lid ((rail a j (false,d)).along u) := by
    change raise (T.height+1) (mix (rail a j (false,d)).u.point (rail a j (false,d)).v.point u) = _
    rw [Rail.bottom]
    change PL.atLevel _ (T.height+1+1*(0:ℝ)) = _
    rw [mul_zero,add_zero]
    rfl
  apply Subset.antisymm
  · rintro _ ⟨u,⟨d,q,n,m⟩,rfl⟩
    obtain ⟨z,l,b,rfl⟩ := (covers_edge (o:=false) ok h q).mpr m
    have e := (D.edges_drawn d q).1
    have f : (sorted w d).1 < w.length ∧ (sorted w d).2 < w.length :=
      ⟨lt_of_le_of_lt (min_le_left _ _) e.2.2.1,max_lt e.2.2.1 e.2.2.2.1⟩
    refine ⟨_,?_,side d z⟩
    rcases l.eq_or_lt with rfl|l
    · simpa [mix] using vert _ f.1
    rcases b.eq_or_lt with rfl|b
    · simpa [mix] using vert _ f.2
    exact ⟨Part.bar (edge w d),List.mem_append.mpr (.inr (List.mem_map.mpr
      ⟨d,List.mem_filter.mpr ⟨q,bne_iff_ne.mpr n⟩,rfl⟩)),by rw [open_bar]; exact ⟨z,l,b,rfl⟩⟩
  · rintro _ ⟨x,⟨i,m,g⟩,rfl⟩
    rcases List.mem_append.mp m with u|u
    · obtain ⟨z,l,rfl⟩ := List.mem_map.mp u
      have v : x = (vertex w z).point := g
      rw [v,point_image h T]
      exact mem_image_of_mem _ (vert_retained D t p (List.mem_range.mp l))
    · obtain ⟨d,q,rfl⟩ := List.mem_map.mp u
      obtain ⟨l,b⟩ := List.mem_filter.mp q
      change x ∈ (Part.bar (edge w d)).region at g
      rw [open_bar] at g
      obtain ⟨z,m,n,rfl⟩ := g
      exact ⟨_,⟨d,l,bne_iff_ne.mp b,(covers_edge (o:=false) ok h l).mp ⟨z,m.le,n.le,rfl⟩⟩,(side d z).symm⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount
