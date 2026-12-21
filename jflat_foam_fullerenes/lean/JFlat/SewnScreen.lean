/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnLens

/-! Match the two rails with the *whole* projected edge. At a knot
    some vertical side is singular. Conversely an open edge maps
    into the regular part by strict positivity of the parameter. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Rays

def ab (w : Web) (e : Nat) : Edge :=
  let r := sorted w e
  (ray (vertices w) r.1,ray (vertices w) r.2)

theorem order (w : Web) (e : Nat) :
    endpoints w e = ab w e ∨ endpoints w e = ((ab w e).2,(ab w e).1) := by
  rw [ab,sorted,endpoints]
  cases ends ((mesh w).getD default) e with
  | mk i k =>
    rcases le_total i k with l|l
    · left
      simp [min_eq_left l,max_eq_right l]
    · right
      simp [min_eq_right l,max_eq_left l]

theorem track (w : Web) (e : Nat) : line (endpoints w e) = line (ab w e) := by
  rcases order w e with h|h
  · rw [h]
  · rw [h,reverse_line]

theorem knot_iff {w : Web} {v : Rays.Vec} :
    v ∈ knots w ↔ ∃ e ∈ edges w, v = (ab w e).1 ∨ v = (ab w e).2 := by
  simp only [knots,List.mem_eraseDups,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  apply exists_congr
  intro e
  rcases order w e with h|h
  · rw [h]
  · rw [h,or_comm]

variable {a : Input} {j : Nat} {o : Bool} {e : Nat} {x : PL.Plane}
  (ok : test (scene a j) = true) (h : rails a j = true) (k : sighted (graph a j o) = true)

theorem ends_draw :
    (rail a j (o,e)).left = draw (chart _ k) (point (ab (graph a j o) e).1) ∧
    (rail a j (o,e)).right = draw (chart _ k) (point (ab (graph a j o) e).2) :=
  ⟨node_xy k _ 0 o,node_xy k _ 0 o⟩

include ok in
theorem ends_pos (he : e ∈ edges (graph a j o)) :
    0 < dist (chart _ k) (point (ab (graph a j o) e).1) ∧
    0 < dist (chart _ k) (point (ab (graph a j o) e).2) := by
  have hs : Present a j (o,e) := he
  let d := rail a j (o,e)
  have m := inside hs (first_in _ _ _)
  have u := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ m
  exact ⟨node_pos k (o:=o) (i:=d.x) (h:=0)
    (Cell.bounds u d.u (by simp [d,nodes,Rail.first])).1,
    node_pos k (o:=o) (i:=d.y) (h:=0) (Cell.bounds u d.v (by simp [d,nodes,Rail.first])).1⟩

include ok in
theorem covers_edge (he : e ∈ edges (graph a j o)) :
    (rail a j (o,e)).Arc x ↔
      ∃ z ∈ line (endpoints (graph a j o) e), draw (chart _ k) z = x := by
  obtain ⟨l,r⟩ := ends_draw (e:=e) k
  obtain ⟨u,v⟩ := ends_pos ok k he
  rw [track]
  constructor
  · rintro ⟨t,ht,lt,rfl⟩
    obtain ⟨p,q⟩ := Ratio.range v u ht lt
    refine ⟨_,⟨_,⟨p,q⟩,rfl⟩,?_⟩
    rw [interpolates _ u v p q,Ratio.recover u v ht lt,Rail.along,l,r]
  · rintro ⟨_,⟨t,⟨ht,lt⟩,rfl⟩,rfl⟩
    obtain ⟨p,q⟩ := Ratio.range u v ht lt
    exact ⟨_,p,q,by rw [Rail.along,l,r,interpolates _ u v ht lt]⟩

include ok h in
theorem at_rim (he : e ∈ edges (graph a j o)) (m : rim (chart _ k) e x) :
    PL.atLevel x (level o 0) ∈ regular a j (scene a j) := by
  obtain ⟨z,hz,n,rfl⟩ := m
  rw [track] at hz
  obtain ⟨t,⟨ht,lt⟩,rfl⟩ := hz
  have ht' : 0 < t := ht.lt_of_ne (by
    intro eq
    apply n
    exact ⟨_,knot_iff.mpr ⟨_,he,Or.inl rfl⟩,by simp [← eq,mix]⟩)
  have lt' : t < 1 := lt.lt_of_ne (by
    intro eq
    apply n
    exact ⟨_,knot_iff.mpr ⟨_,he,Or.inr rfl⟩,by simp [eq,mix]⟩)
  obtain ⟨l,r⟩ := ends_draw (e:=e) k
  obtain ⟨u,v⟩ := ends_pos ok k he
  obtain ⟨p,q⟩ := Ratio.strict u v ht' lt'
  have x' := atInterior ok h (s:=(o,e)) he p q
  rw [Rail.along,l,r,← interpolates _ u v ht lt] at x'
  exact x'

include h k in
theorem no_knots {z : XYZ} (m : PL.atLevel (draw (chart _ k) z) (level o 0) ∈
    regular a j (scene a j)) : ¬ ∃ v ∈ knots (graph a j o), z = point v := by
  rintro ⟨v,hv,rfl⟩
  obtain ⟨i,hi,p⟩ := knot_iff.mp hv
  obtain ⟨l,r⟩ := ends_draw (e:=i) k
  have hs : Present a j (o,i) := hi
  rcases p with rfl|rfl
  · rw [← l] at m
    exact left_out h hs m
  · rw [← r] at m
    exact right_out h hs m

include ok h in
theorem support_slice {t : ℝ} (ht : 0 ≤ t) (lt : t ≤ 1) :
    PL.atLevel x (level o t) ∈ support (scene a j) ↔ x ∈ (chart _ k).diagram := by
  rw [footprint h ht lt]
  constructor
  · rintro ⟨e,he,m⟩
    obtain ⟨z,hz,u⟩ := (covers_edge ok k he).mp m
    exact ⟨_,⟨z,⟨e,he,hz⟩,rfl⟩,u⟩
  · rintro ⟨_,⟨z,⟨e,he,hz⟩,rfl⟩,u⟩
    exact ⟨_,he,(covers_edge ok k he).mpr ⟨z,hz,u⟩⟩

include ok h in
theorem regular_slice (g : joined a j = true) {t : ℝ} (ht : 0 ≤ t) (lt : t ≤ 1) :
    PL.atLevel x (level o t) ∈ regular a j (scene a j) ↔
      ∃ e ∈ edges (graph a j o), rim (chart _ k) e x := by
  constructor
  · intro m
    have u := propagate h g ht lt le_rfl zero_le_one m
    obtain ⟨e,he,p⟩ := (footprint h ht lt).mp m.1
    obtain ⟨z,hz,rfl⟩ := (covers_edge ok k he).mp p
    exact ⟨_,he,z,hz,no_knots h k u,rfl⟩
  · rintro ⟨_,he,p⟩
    exact propagate h g le_rfl zero_le_one ht lt (at_rim ok h k he p)

include ok h in
theorem contact (g : joined a j = true) (he : e ∈ edges (graph a j o))
    (m : rim (chart _ k) e x) (u : PL.atLevel x (level o 0) ∈ regular a j (scene a j)) :
    atom u = face ok g (o,e) := by
  obtain ⟨z,hz,_,p⟩ := m
  have hs : Present a j (o,e) := he
  have b := (covers_edge ok k he).mpr ⟨z,hz,p⟩
  obtain ⟨A,ha,r⟩ := (fiber h hs le_rfl zero_le_one).mpr ⟨rfl,b⟩
  exact (toward ok (inside hs ha) r u).trans (on_ribbon ok g hs ha)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
