/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnLocal

/-! The link criterion and the strip's regular locus coincide.
    One page at an end is regular up to its boundary, two pages
    form the ordinary sheet, and three pages form a seam. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Rays

variable {a : Input} {j : Nat} {x : XYZ} {p : Node} {e : Node × Node} {A : Cell}
  {L : List Cell} (ok : test (scene a j) = true) (h : rails a j = true)
  (u : joined a j = true) (v : stars a j = true)

include u in
theorem owner_present (m : A ∈ scene a j) : Present a j A.owner := by
  obtain ⟨s,hs,g⟩ := List.mem_flatMap.mp m
  have r := slot_iff.mp hs
  rwa [owned u r g]

include h u v in
theorem regular_iff (m : x ∈ support (scene a j)) (r : Incident (scene a j) x L) :
    x ∈ regular a j (scene a j) ↔ sharp a j L = true := by
  constructor
  · intro k
    refine List.all_eq_true.mpr fun A ha => List.all_eq_true.mpr fun B hb => ?_
    obtain ⟨ha,xa⟩ := (r A).mp ha
    obtain ⟨hb,xb⟩ := (r B).mp hb
    exact beq_iff_eq.mpr (same_key (Bool.and_eq_true_iff.mp h).1 (k.2 A ha xa B hb xb))
  · intro k
    refine ⟨m,fun A ha xa B hb xb => key_sound (stars_key v) (owner_present u ha) (owner_present u hb) ?_⟩
    exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp k _ ((r A).mpr ⟨ha,xa⟩))
      _ ((r B).mpr ⟨hb,xb⟩))

include ok h u v in
theorem at_node (hp : p ∈ pool (scene a j)) :
    let L := atVertex (scene a j) p
    let l := shape j (centerNode a j) p
    Incident (scene a j) p.point L ∧
    (arms p L).length = (if border p then 3 else 0) ∧
    Germ.Model (graphAt p L) l ∧ (p.point ∈ regular a j (scene a j) ↔ l = .regular) := by
  obtain ⟨A,ha,q⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hp)
  have m : p.point ∈ support (scene a j) := ⟨_,ha,atNode q⟩
  have r := point_incident ok hp
  obtain ⟨f,g,k⟩ := link_checked (star_at v hp)
  exact ⟨r,f,g,(regular_iff h u v m r).trans k⟩

include ok h u v in
theorem at_edge (he : e ∈ bars (scene a j)) (m : OpenBar e x) :
    let L := atBar (scene a j) e
    Incident (scene a j) x L ∧
    (L.length = 1 ∨ L.length = 2 ∨ L.length = 3) ∧
    (L.length = 1 ↔ border e.1 ∧ e.1.h = e.2.h) ∧
    (x ∈ regular a j (scene a j) ↔ L.length ≠ 3) := by
  have r := bar_incident ok he m
  obtain ⟨A,ha,p,q⟩ := bar_endpoints he
  have c : A ∈ atBar (scene a j) e := by simp [atBar,pair,ha,p,q]
  have b : x ∈ support (scene a j) := ⟨_,(r A).mp c⟩
  have z := bar_at v he
  simp only [barCheck,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at z
  refine ⟨r,or_assoc.mp z.1.1.2,?_,?_⟩
  · simpa using congrArg (· = true) z.1.2
  · rw [regular_iff h u v b r,z.2,bne_iff_ne]

include ok v in
theorem at_interior (ha : A ∈ scene a j) (m : Interior A x) :
    Incident (scene a j) x [A] ∧ x ∈ regular a j (scene a j) := by
  have r := inside_only ok (stars_named v) ha m
  refine ⟨r,regular_at ha ((r A).mp List.mem_cons_self).2 ?_⟩
  intro B hb xb
  obtain rfl := List.mem_singleton.mp ((r B).mpr ⟨hb,xb⟩)
  exact .refl _

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
