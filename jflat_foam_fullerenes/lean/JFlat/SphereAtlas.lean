/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.SheetColors
import JFlat.Polygons
import JFlat.Rechart

/-! A common mesh for the entire path, with a separate planar cut
available at each level. The finite charts describe disks on that
mesh. The ambient cylinder interface in GlobalPL is separate. -/
namespace JFlat.Disk.Spherical
variable {w : Web} {p : Path} {s : Soup} {c : Paint}

structure Atlas (w : Web) (p : Path) where
  globe : Globe
  sheets : Soup
  checked : Certificate w p globe sheets
  cycles : coherent sheets (positions globe) = true
  charts : ∀ l ∈ globe.floors, Nonempty (Chart globe.net l)

theorem atlas_of_words {ps : List Path} (a : allWords w ps = true)
    (b : ps.all (described w) = true) (d : ps.all (charted w) = true) (hp : p ∈ ps) :
    Nonempty (Atlas w p) := by
  obtain ⟨g,t,h⟩ := valid_sheets a hp
  have v := List.all_eq_true.mp b p hp
  rw [described,h.made] at v
  have u := List.all_eq_true.mp d p hp
  have e := h.made
  unfold construct at e
  cases r : render w p with
  | none => simp [r] at e
  | some k =>
    rw [charted,r] at u
    cases y : populate k p with
    | none => simp [r,y] at e
    | some t' =>
      simp [r,y] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨⟨k,t',h,v,fun l hl => chart_of_check (List.all_eq_true.mp u l hl)⟩⟩

namespace Atlas
variable (A : Atlas w p)
include A in
theorem active_edges : Active w p :=
  fun i hi => ⟨(A.checked.components.formal i hi).1,(A.checked.components.formal i hi).2.1⟩

include A in
theorem accepts_iff (hc : c ∈ (enumerate w).toList) :
    accepts p c = true ↔ ∃ f, Extends A.sheets c f :=
  (extension_iff A.active_edges).trans (from_data A.checked A.active_edges hc).symm

theorem restrict {f : Region A.sheets → Nat} (hc : c ∈ (enumerate w).toList)
    (h : Extends A.sheets c f) : Agrees w p c (f ∘ A.checked.components.place) := by
  have a := (A.accepts_iff hc).mpr ⟨f,h⟩
  refine ⟨?_,List.all_eq_true.mp (Bool.and_eq_true_iff.mp a).2⟩
  intro i
  have l := A.checked.components.lift i.val i.property
  have t := eq_of_beq (List.all_eq_true.mp h.1 _ l.2.1)
  change paint A.sheets c f (wall 0 i.val) = hue c i.val at t
  unfold paint at t
  rw [dite_eq_left l.1] at t
  exact t

/-- The bijection is the actual map on top sheets. -/
theorem pulls_back {f : Region A.sheets → Nat} (hc : c ∈ (enumerate w).toList) :
    Extends A.sheets c f ↔ Agrees w p c (f ∘ A.checked.components.place) := by
  refine ⟨A.restrict hc,fun h => ?_⟩
  obtain ⟨g,k⟩ := (from_data A.checked A.active_edges hc).mpr ⟨_,h⟩
  have e := extension_unique h (A.restrict hc k)
  have eq : f = g := by
    funext i
    have v := congrFun e (A.checked.components.read i)
    simpa only [Function.comp_apply,Matched.right] using v
  rwa [eq]

end Atlas
end JFlat.Disk.Spherical
