/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnTint

/-! The retained Euler number in either orientation of the attachment,
    calculated on the actual vertices, sides and triangles. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Roots Interface
open Strip

variable {a : Input} {j : Nat} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
  (P : Strip a j V W) (F : Components P.regular → Nat) (v : stars a j = true)
  (h : tally a j = true) (g : joined a j = true) (k : Nat)

theorem outer_kept {o : Bool} {c : Paint} (r : P.reads o c F) :
    kept (F ∘ P.face) k (outerSlots a) = (((outside a).countP fun e => hue c e != k : Nat) : Int) := by
  have eq (e : Nat) (m : e ∈ outside a) : F (P.face (false,e)) = hue c e := by
    have t : (e,e) ∈ routes a j := List.mem_append_right _ (List.mem_map.mpr ⟨e,m,rfl⟩)
    cases o
    · exact r _ (P.ends _ _ t).1
    · rw [P.connected _ _ t,r _ (P.ends _ _ t).2]
  rw [kept,outerSlots,List.countP_map]
  exact congrArg Nat.cast (List.countP_congr fun _ m => by simp only [Function.comp_apply,eq _ m])

theorem port_kept :
    kept (F ∘ P.face) k (portSlots a j) = retained (P.portColors F) k := by
  rw [kept,portSlots,List.countP_map,retained,portColors,List.countP_map]
  rfl

theorem retained_pages {j : Nat} {p : Paint} (hj : j < 4) (hk : k < 3) (ne : j ≠ 2)
    (m : Middle.valid j p = true) :
    ((Middle.tile j).pages.countP fun i => hue p i != k) = if j = 0 then 4 else 2 := by
  have t : [0,1,3].all (fun i => permutations3.all (fun u =>
      [0,1,2].all fun b => ((Middle.tile i).pages.countP
        fun r => hue (Middle.color i u) r != b) == (if i = 0 then 4 else 2))) = true := by
    decide +kernel
  obtain ⟨u,hu,rfl⟩ := Middle.classified hj m
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp t j
    (by simp; omega)) _ hu) k (by simp; omega))

include h v g in
theorem actual (hj : j < 4) (hk : k < 3) (valid : Middle.valid j (P.pageColors F) = true)
    (ink : ∀ b, ∃ c, Exhaust.Tait (graph a j b) (hue c) ∧ P.reads b c F)
    {o : Bool} {c : Paint} (r : P.reads o c F) :
    euler (scene a j) (F ∘ P.face) k =
      (Middle.tile j).chi (P.pageColors F) k + exterior a c k - retained (P.portColors F) k := by
  obtain ⟨f,eq⟩ := color_key P F v
  have u := all_three P F eq ink
  obtain ⟨l,m⟩ := slots_ok h
  have rep (L : List Slot) (sub : L ⊆ localSlots a j ++ outerSlots a ++ portSlots a j) :
      kept (f ∘ key a j) k L = kept (F ∘ P.face) k L := by
    unfold kept
    exact congrArg Nat.cast (List.countP_congr fun s hs => by
      simp only [Function.comp_apply,eq _ (m _ (sub hs))])
  have s : localSlots a j ⊆ localSlots a j ++ outerSlots a ++ portSlots a j :=
    fun _ x => List.mem_append_left _ (List.mem_append_left _ x)
  have t : outerSlots a ⊆ localSlots a j ++ outerSlots a ++ portSlots a j :=
    fun _ x => List.mem_append_left _ (List.mem_append_right _ x)
  have p : portSlots a j ⊆ localSlots a j ++ outerSlots a ++ portSlots a j :=
    fun _ x => List.mem_append_right _ x
  have top : (((localTags a j).countP (survives f k)) : Int) =
      (((Middle.tile j).pages.countP fun i => hue (P.pageColors F) i != k : Nat) : Int) := by
    rw [localTags]
    split
    · rw [List.countP_map]
      exact (rep _ s).trans (local_kept P F hj l k)
    · rename_i ne
      rw [retained_pages k hj hk ne valid,List.countP_replicate]
      rfl
  rw [← tally_congr (f:=f ∘ key a j) (g:=F ∘ P.face) g eq k,census u h k]
  rw [top,rep _ t,rep _ p,outer_kept P F k r,port_kept]
  rfl

variable (H : Model a) (o : Bool) (D : Body (diagram (a:=a) (j:=j) V W o))
  (R : Ready a j)
  (src : Exhaust.Exact (graph a j o) (enumerate (graph a j o)).toList)
  (dst : Exhaust.Exact (graph a j (!o)) (enumerate (graph a j (!o))).toList)

include H v h g R src dst in
theorem counted (tr : D.Traced) {d : Paint} (U : P.Color o D d) (hk : k < 3) :
    let b := P.restrict o D U
    let F := P.strip o D U.val
    (P.attach o D tr).count d U k = D.count b.1.val b.2 k +
      euler (scene a j) (F ∘ P.face) k - webEuler (graph a j o) (hue b.1.val) k := by
  let f := P.strip o D U.val
  let b := (P.restrict o D U).1.val
  have lo : P.reads o b f := U.property.2.2.choose_spec.2
  have hi : P.reads (!o) d f := U.property.2.1
  have t : Exhaust.Tait (graph a j o) (hue b) := src.sound b (P.restrict o D U).1.property
  have t' := dst.sound _ U.property.1
  have ink (q : Bool) : ∃ c, Exhaust.Tait (graph a j q) (hue c) ∧ P.reads q c f := by
    by_cases e : q = o
    · subst q
      exact ⟨_,t,lo⟩
    have eq : q = !o := by cases q <;> cases o <;> simp_all
    rw [eq]
    exact ⟨_,t',hi⟩
  have pt : P.portColors f = Middle.trace j (P.pageColors f) := by
    cases o
    · rw [(P.localColor H false D R src dst U).2.2.1]
      exact List.map_congr_left fun _ m => lo _ (P.leg_mem false m)
    · rw [(P.localColor H true D R src dst U).2.2.2]
      exact List.map_congr_left fun _ m => hi _ (P.leg_mem false m)
  have val := actual P f v h g k R.side hk (P.localColor H o D R src dst U).2.1 ink lo
  rw [pt] at val
  dsimp only
  rw [val]
  exact P.cells H o D R src dst tr U hk

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
