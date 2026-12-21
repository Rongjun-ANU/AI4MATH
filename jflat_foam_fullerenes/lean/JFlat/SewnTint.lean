/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnCensus
import JFlat.SewnGerm

/-! Transport the alternating count from the incident triangles
    to the boundary colors and the actual regular components. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Roots

variable {a : Input} {j : Nat} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
  (P : Strip a j V W) (F : Components P.regular → Nat)

theorem color_class {s t : Slot} (r : Related a j s t) : F (P.face s) = F (P.face t) := by
  apply congrArg F
  induction r with
  | rel _ _ h =>
    cases h with
    | thru e f k => exact P.connected e f k
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ p q => exact p.trans q

theorem color_key (v : stars a j = true) :
    ∃ f : Key → Nat, ∀ s, Present a j s → f (key a j s) = F (P.face s) := by
  classical
  let pred := fun x : Key => ∃ s, Present a j s ∧ key a j s = x
  let f := fun x : Key => if h : pred x then F (P.face h.choose) else 0
  refine ⟨f,fun s hs => ?_⟩
  have h : pred (key a j s) := ⟨_,hs,rfl⟩
  rw [show f (key a j s) = F (P.face h.choose) by simp [f,h]]
  exact color_class P F (key_sound (stars_key v) h.choose_spec.1 hs h.choose_spec.2)

theorem all_three {f : Key → Nat} (eq : ∀ s, Present a j s → f (key a j s) = F (P.face s))
    (ink : ∀ o, ∃ c, Exhaust.Tait (graph a j o) (hue c) ∧ P.reads o c F) : covers a j f := by
  intro u hu k
  obtain ⟨o,_,g⟩ := List.mem_flatMap.mp hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp g
  obtain ⟨c,hc,read⟩ := ink o
  have p (e : Nat) (m : e ∈ labels v) : f (key a j (o,e)) = hue c e := by
    have he : e ∈ edges (graph a j o) := (unordered_perm _).mem_iff.mpr
      (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,hv,m⟩))
    exact (eq (o,e) he).trans (read _ he)
  by_cases e : hue c v.1 = k
  · have ne : hue c v.2.1 ≠ k := by rw [← e]; exact (hc v hv).2.2.2.1.symm
    exact ⟨_,List.mem_map.mpr ⟨v.2.1,by simp [labels],rfl⟩,by rwa [p _ (by simp [labels])]⟩
  · exact ⟨_,List.mem_map.mpr ⟨v.1,by simp [labels],rfl⟩,by rwa [p _ (by simp [labels])]⟩

theorem tally_congr {f g : Slot → Nat} (u : joined a j = true)
    (eq : ∀ s, Present a j s → f s = g s) (k : Nat) :
    euler (scene a j) f k = euler (scene a j) g k := by
  have same (L : List Cell) (m : L ⊆ scene a j) : active f k L = active g k L := by
    apply Bool.eq_iff_iff.mpr
    simp only [active,List.any_eq_true]
    exact exists_congr fun A => and_congr_right fun h => by rw [eq _ (owner_present u (m h))]
  have vertices : (verticesOf (scene a j)).countP (active f k) =
      (verticesOf (scene a j)).countP (active g k) := by
    apply List.countP_congr
    intro L m
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
    rw [same (atVertex (scene a j) p) (fun _ g => (List.mem_filter.mp g).1)]
  have edges : (sidesOf (scene a j)).countP (active f k) =
      (sidesOf (scene a j)).countP (active g k) := by
    apply List.countP_congr
    intro L m
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
    rw [same (atBar (scene a j) p) (fun _ g => (List.mem_filter.mp g).1)]
  have faces : ((scene a j).countP fun A => f A.owner != k) =
      ((scene a j).countP fun A => g A.owner != k) :=
    List.countP_congr fun A m => by rw [eq _ (owner_present u m)]
  rw [euler,euler,vertices,edges,faces]

theorem local_kept (hj : j < 4) (l : (legs a j false).length = 4) (k : Nat) :
    kept (F ∘ P.face) k (localSlots a j) =
      (((Middle.tile j).pages.countP fun i => hue (P.pageColors F) i != k : Nat) : Int) := by
  unfold kept localSlots Strip.pageColors Strip.portColors
  generalize hxs : legs a j false = xs at *
  rw [List.countP_map]
  unfold pick
  rw [hxs]
  match xs with
  | [x,y,z,w] =>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;> rfl
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at l

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
