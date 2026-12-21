/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.HalfColors

/-! Boundary correction for the two-color cellular Euler number.
All owners in the incidence and dot counts are genuine sheets. -/
namespace JFlat.Disk.Spherical.Fixed
open Radial
variable {w : Web} {p : Path} {s : Soup} {A : Atlas w p}

def webEuler (w : Web) (f : Nat → Nat) (k : Nat) : Int :=
  (w.countP (fun v => keep f k (labels v)) : Int) -
    ((edges w).countP (fun i => f i != k) : Int)

theorem two_legs {f : Nat → Nat} (t : Exhaust.Tait w f) {v : Vertex} (hv : v ∈ w)
    {k : Nat} (hk : k < 3) :
    keep f k (labels v) = true ∧ (labels v).countP (fun i => f i != k) = 2 := by
  have h := (Exhaust.local_iff _ _).mp t v hv
  simp only [Exhaust.readAt,permutations3,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at h
  have q : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|h <;>
    try contradiction
  all_goals rcases q with rfl|rfl|rfl <;> simp [keep,labels,a,b,c]

theorem double_incidence {f : Nat → Nat} (t : Exhaust.Tait w f) {k : Nat} (hk : k < 3) :
    (w.flatMap labels).countP (fun i => f i != k) = w.length + w.length := by
  induction w with
  | nil => rfl
  | cons v l ih =>
    have count := (two_legs t List.mem_cons_self hk).2
    have rest := ih (fun i hi => t i (List.mem_cons_of_mem v hi))
    rw [List.flatMap_cons,List.countP_append,List.length_cons,count,rest]
    omega

theorem web_zero (d : (w.flatMap labels).Perm (edges w ++ edges w))
    {f : Nat → Nat} (t : Exhaust.Tait w f) {k : Nat} (hk : k < 3) :
    webEuler w f k = 0 := by
  have u := double_incidence t hk
  rw [d.countP_eq,List.countP_append] at u
  have r : w.countP (fun v => keep f k (labels v)) = w.length :=
    List.countP_eq_length.mpr fun _ hm => (two_legs t hm hk).1
  rw [webEuler,r]
  omega

theorem entries (h : active s = true) :
    (∀ l ∈ s.lines, ∀ i ∈ l, i ∈ s.faces) ∧
    (∀ l ∈ s.sites, ∀ i ∈ l, i ∈ s.faces) ∧ (∀ i ∈ s.marks, i ∈ s.faces) := by
  let init := Array.replicate (raw s).bound false
  have check (i) (hi : (s.faces.foldl (fun t j => t.setIfInBounds j true)
      init).getD i false = true) : i ∈ s.faces :=
    (Graph.flag s.faces init i hi).resolve_right (by simp [Array.getD,init])
  simp only [active,Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨fun l hl i hi => check _ (h.1.1.1 l hl i hi),
    fun l hl i hi => check _ (h.1.1.2 l hl i hi),fun i hi => check _ (h.1.2 i hi)⟩

theorem chi_congr (h : active s = true) {f g : Nat → Nat} (e : ∀ i ∈ s.faces, f i = g i)
    (k : Nat) : chi s f k = chi s g k := by
  obtain ⟨line,site,_⟩ := entries h
  have sets (l : List (List Nat)) (m : ∀ r ∈ l, ∀ i ∈ r, i ∈ s.faces) :
      l.countP (keep f k) = l.countP (keep g k) := by
    apply List.countP_congr
    intro r hr
    simp only [keep,List.any_eq_true]
    exact exists_congr fun i => and_congr_right fun hi => by rw [e i (m r hr i hi)]
  have fcs : s.faces.countP (fun i => f i != k) = s.faces.countP (fun i => g i != k) :=
    List.countP_congr fun i hi => by rw [e i hi]
  rw [chi,chi,sets _ site,sets _ line,fcs]

theorem Aligned.cell_independent (h : Aligned A) (o : Bool) (f : h.Parts o → Nat)
    (ds : List Nat) (c : Paint) :
    h.cellTerm o c ds f = h.cellTerm o #[] ds f := by
  have k : ∀ i ∈ A.sheets.faces, h.inks o c f i = h.inks o #[] f i := by
    intro i hi
    simp only [Aligned.inks,paint,dite_eq_left hi]
  have e := chi_congr A.checked.domain k
  have u : A.sheets.marks.map (h.inks o c f) = A.sheets.marks.map (h.inks o #[] f) :=
    List.map_congr_left fun i hi => k i ((entries A.checked.domain).2.2 i hi)
  simp only [Aligned.cellTerm,subdivision h.incidence,e,u]

end JFlat.Disk.Spherical.Fixed
