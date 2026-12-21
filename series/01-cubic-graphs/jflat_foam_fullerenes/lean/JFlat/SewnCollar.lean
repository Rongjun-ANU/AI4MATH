/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnSlice

/-! Membership in each ribbon is constant along a vertical collar
    fibre. The same is then true of the regular locus and of the
    boundary page on which a regular point lies. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Set Rays

variable {a : Input} {j : Nat} {s : Slot} {o : Bool} {t : ℝ} {x : PL.Plane}

theorem fiber (h : rails a j = true) (hs : Present a j s) (ht : 0 ≤ t) (lt : t ≤ 1) :
    (∃ A ∈ ribbon a j s, PL.atLevel x (level o t) ∈ Closed A) ↔
    s.1 = o ∧ (rail a j s).Arc x := by
  constructor
  · rintro ⟨A,ha,m⟩
    exact (rail a j s).slice (band_ok h hs ha) lt m
  · rintro ⟨rfl,r,hr,lr,rfl⟩
    rcases (rail a j s).rectangle s hr lr ht lt with p|p
    · exact ⟨_,first_in _ _ _,p⟩
    · exact ⟨_,second_in _ _ _,p⟩

theorem footprint (h : rails a j = true) (ht : 0 ≤ t) (lt : t ≤ 1) :
    PL.atLevel x (level o t) ∈ support (scene a j) ↔
    ∃ e ∈ edges (graph a j o), (rail a j (o,e)).Arc x := by
  constructor
  · rintro ⟨A,ha,m⟩
    obtain ⟨⟨k,e⟩,hk,v⟩ := List.mem_flatMap.mp ha
    obtain ⟨eq,u⟩ := (fiber h (slot_iff.mp hk) ht lt).mp ⟨_,v,m⟩
    change k = o at eq
    subst k
    exact ⟨_,slot_iff.mp hk,u⟩
  · rintro ⟨e,he,p⟩
    have he' : Present a j (o,e) := he
    obtain ⟨_,v,m⟩ := (fiber h he' ht lt).mpr ⟨rfl,p⟩
    exact ⟨_,inside he' v,m⟩

theorem propagate (h : rails a j = true) (g : joined a j = true)
    {r : ℝ} (hr : 0 ≤ r) (lr : r ≤ 1) (ht : 0 ≤ t) (lt : t ≤ 1)
    (hx : PL.atLevel x (level o r) ∈ regular a j (scene a j)) :
    PL.atLevel x (level o t) ∈ regular a j (scene a j) := by
  refine ⟨(footprint h ht lt).mpr ((footprint h hr lr).mp hx.1),?_⟩
  intro A ha xa B hb xb
  obtain ⟨s,hs,p⟩ := List.mem_flatMap.mp ha
  obtain ⟨u,hu,q⟩ := List.mem_flatMap.mp hb
  have l := slot_iff.mp hs
  have k := slot_iff.mp hu
  obtain ⟨C,hc,xc⟩ := (fiber h l hr lr).mpr ((fiber h l ht lt).mp ⟨A,p,xa⟩)
  obtain ⟨D,hd,xd⟩ := (fiber h k hr lr).mpr ((fiber h k ht lt).mp ⟨B,q,xb⟩)
  have w := hx.2 C (inside l hc) xc D (inside k hd) xd
  rwa [owned g l p,owned g k q,← owned g l hc,← owned g k hd]

theorem atInterior (ok : test (scene a j) = true) (h : rails a j = true)
    (hs : Present a j s) {r : ℝ} (hr : 0 < r) (lr : r < 1) :
    PL.atLevel ((rail a j s).along r) (level s.1 0) ∈ regular a j (scene a j) := by
  let d := rail a j s
  have ha := inside hs (first_in _ _ _)
  have u : d.u ∈ nodes (d.first s) := by simp [nodes,Rail.first]
  have v : d.v ∈ nodes (d.first s) := by simp [nodes,Rail.first]
  have k := closed_mix _ _ _ (atNode u) (atNode v) hr.le lr.le
  rw [← show mix d.u.point d.v.point r = PL.atLevel (d.along r) (level s.1 0) from d.bottom r]
  apply regular_at ha k
  intro B hb xb
  have eq : (d.first s).owner = B.owner := by
    by_contra ne
    obtain ⟨p,q⟩ := edge_line ok ha hb u v hr lr xb ne
    have m := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (at_rail h hs)).1).2
    have c : B.owner = s := by
      simpa [pair,d,p,q] using List.all_eq_true.mp m B hb
    exact ne c.symm
  rw [eq]
  exact .refl _

theorem not_regular (h : rails a j = true) (hs : Present a j s)
    {p : Node} (m : p ∈ nodes ((rail a j s).first s))
    (k : Rail.fork a j (scene a j) s p = true) :
    p.point ∉ regular a j (scene a j) := by
  obtain ⟨B,hb,u⟩ := List.any_eq_true.mp k
  obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp u
  intro hr
  have c := hr.2 B hb (atNode (List.contains_iff_mem.mp v)) _ (inside hs (first_in _ _ _)) (atNode m)
  exact (bne_iff_ne.mp w) (same_key (Bool.and_eq_true_iff.mp h).1 c)

theorem left_out (h : rails a j = true) (hs : Present a j s) :
    PL.atLevel (rail a j s).left (level s.1 0) ∉ regular a j (scene a j) := by
  let d := rail a j s
  have f := ((Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (at_rail h hs)).1).1)).1)
  rw [← show d.u.point = PL.atLevel d.left (level s.1 0) from d.u_eq]
  exact not_regular h hs (by simp [nodes,d,Rail.first]) f

theorem right_out (h : rails a j = true) (hs : Present a j s) :
    PL.atLevel (rail a j s).right (level s.1 0) ∉ regular a j (scene a j) := by
  let d := rail a j s
  have f := ((Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (at_rail h hs)).1).1)).2)
  rw [← show d.v.point = PL.atLevel d.right (level s.1 0) from d.v_eq]
  exact not_regular h hs (by simp [nodes,d,Rail.first]) f

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
