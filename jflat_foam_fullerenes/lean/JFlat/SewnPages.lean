/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnLayout

/-! Read every middle page on a component of the physical strip.
    The two short pages are determined separately by the endpoint
    Tait conditions. The order matches the tetrahedral and trivalent
    incidence lists in Middle.tile. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
noncomputable section
open Roots Interface

variable {a : Input} {j : Nat} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}

def pageList (j : Nat) (l : List Nat) (b t : Nat) : Paint :=
  match j with
  | 0 => #[l[0]!,l[1]!,l[2]!,l[3]!,t,b]
  | 1 => #[l[0]!,l[2]!,b]
  | 2 => #[l[0]!]
  | _ => #[l[0]!,l[1]!,t]

def shortColor (i : Nat) (l : List Nat) := 3 - l[i]! - l[i+1]!

set_option maxHeartbeats 1200000 in
theorem reconstruction : [0,1,2,3].all (fun j => permutations3.all (fun u =>
    let p := Middle.color j u
    let l := Middle.trace j p
    pageList j l (shortColor j l) (shortColor ((j+1)%4) l) == p)) = true := by decide +kernel

theorem reconstruct {p : Paint} (hj : j < 4) (h : Middle.valid j p = true) :
    let l := Middle.trace j p
    pageList j l (shortColor j l) (shortColor ((j+1)%4) l) = p := by
  obtain ⟨u,hu,rfl⟩ := Middle.classified hj h
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp reconstruction j
    (by simp; omega)) u hu)

namespace Strip
variable (P : Strip a j V W)

include P in
theorem leg_mem (o : Bool) {e : Nat} (he : e ∈ legs a j o) : e ∈ edges (graph a j o) := by
  cases o
  · rw [← List.map_fst_zip P.widths.le] at he
    obtain ⟨⟨x,y⟩,u,rfl⟩ := List.mem_map.mp he
    exact (P.ends x y (List.mem_append_left _ u)).1
  · rw [← List.map_snd_zip P.widths.ge] at he
    obtain ⟨⟨x,y⟩,u,rfl⟩ := List.mem_map.mp he
    exact (P.ends x y (List.mem_append_left _ u)).2

def portColors (F : Components P.regular → Nat) :=
  (legs a j false).map fun e => F (P.face (false,e))

def pageColors (F : Components P.regular → Nat) :=
  pageList j (P.portColors F) (F (P.face (false,a.mark))) (F (P.face (true,a.mark)))

variable {F : Components P.regular → Nat} (H : Model a)

include H in
theorem mark {o : Bool} {c : Paint} (l : P.reads o c F)
    (h : Exhaust.Tait (graph a j o) (hue c)) (hc : corner j o < 2) :
    F (P.face (o,a.mark)) = shortColor (corner j o) (signature a j o c).1 := by
  obtain ⟨k,v⟩ := H.short hc h
  rw [l _ v]
  unfold shortColor
  change hue c a.mark + (signature a j o c).1[corner j o]! +
    (signature a j o c).1[corner j o+1]! = 3 at k
  omega

include H in
theorem pages (hj : j < 4) {b t p : Paint}
    (lo : P.reads false b F) (hi : P.reads true t F)
    (lb : Exhaust.Tait (graph a j false) (hue b))
    (lt : Exhaust.Tait (graph a j true) (hue t))
    (v : Middle.valid j p = true) (k : Middle.trace j p = (signature a j false b).1) :
    P.pageColors F = p := by
  have l : P.portColors F = Middle.trace j p := by
    rw [k]
    exact List.map_congr_left (fun e he => lo _ (P.leg_mem false he))
  have r : Middle.trace j p = (signature a j true t).1 := by rw [k,P.equal lo hi]
  have s (u : j < 2) : F (P.face (false,a.mark)) = shortColor j (Middle.trace j p) := by
    rw [k]
    exact P.mark H lo lb u
  have t' (u : (j+1)%4 < 2) :
      F (P.face (true,a.mark)) = shortColor ((j+1)%4) (Middle.trace j p) := by
    rw [r]
    exact P.mark H hi lt u
  rw [pageColors,l]
  refine Eq.trans ?_ (reconstruct hj v)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · rw [s (by decide),t' (by decide)]
  · rw [s (by decide)]
    rfl
  · rfl
  · rw [t' (by decide)]
    rfl

variable (o : Bool) (D : Body (diagram (a:=a) (j:=j) V W o))
  (R : Ready a j)
  (src : Exhaust.Exact (graph a j o) (enumerate (graph a j o)).toList)
  (dst : Exhaust.Exact (graph a j (!o)) (enumerate (graph a j (!o))).toList)

include H R src dst in
theorem localColor {d : Paint} (U : P.Color o D d) :
    let p := P.pageColors (P.strip o D U.val)
    p = fill (a:=a) (j:=j) o d ∧ Middle.valid j p = true ∧
    Middle.trace j p = (signature a j o (P.restrict o D U).1.val).1 ∧
    Middle.trace j p = (signature a j (!o) d).1 := by
  obtain ⟨i,hi,eq⟩ := tag_exists (⟨d,U.property.1⟩ : Stack.Label (graph a j (!o)))
  change tag a j (!o) i = d at eq
  subst d
  obtain ⟨e,he,rfl,k⟩ := P.hit o D R hi U
  obtain ⟨v,q,_⟩ := R.tile he o
  obtain ⟨tail,l⟩ := R.both he
  have w := congrArg Prod.fst (l (!o))
  have c := congrArg Prod.fst (l o)
  rw [k] at c
  let p := fill (a:=a) (j:=j) o (tag a j (!o) (position (!o) e))
  have b : Middle.trace j p = (signature a j o (P.restrict o D U).1.val).1 := q.trans c.symm
  have t : Middle.trace j p = (signature a j (!o) (tag a j (!o) (position (!o) e))).1 := q.trans w.symm
  have lo : P.reads o (P.restrict o D U).1.val (P.strip o D U.val) := U.property.2.2.choose_spec.2
  have hi' := U.property.2.1
  have m := src.sound _ (P.restrict o D U).1.property
  have n := dst.sound _ U.property.1
  have g : P.pageColors (P.strip o D U.val) = p := by
    cases o
    · exact P.pages H R.side lo hi' m n v b
    · exact P.pages H R.side hi' lo n m v t
  dsimp only
  rw [g]
  exact ⟨rfl,v,b,t⟩

include H R src dst in
theorem seams {d : Paint} (U : P.Color o D d) :
    Exhaust.Tait (Middle.tile j).ridges (hue (P.pageColors (P.strip o D U.val))) :=
  Middle.seam (P.localColor H o D R src dst U).2.1

end Strip
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
