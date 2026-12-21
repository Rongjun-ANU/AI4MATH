import SnarkRank.Examples
/-! Theorem 1.5, first family. Gemini 4 Neon, GPT 6.3 Astra and Igniz.
An edge of R_m is numbered 27i+j. Slots 0..24 are internal, and slots
25,26 meet vertices 0,1 of the next copy. -/
namespace SnarkRank.Ring
open Bl Colour
set_option maxHeartbeats 2500000

def prev (i : Fin m) : Fin m :=
  if h : i.val = 0 then ⟨m-1,by omega⟩ else ⟨i.val-1,by omega⟩

def slot (i : Fin m) (j : Fin 29) : Fin (27*m) :=
  if h : j.val < 25 then ⟨27*i.val + j.val,by omega⟩ else
  if h : j.val < 27 then ⟨27*(prev i).val + j.val,by omega⟩ else
  ⟨27*i.val + (j.val-2),by omega⟩

def stars (m : Nat) : List (Star (27*m)) :=
  (List.finRange m).flatMap fun i => (localStars false).map (relabel (slot i))

theorem contains (i : Fin m) (a) (ha : a ∈ localStars false) :
    relabel (slot i) a ∈ stars m :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨a,ha,rfl⟩⟩

theorem rankBound (hm : 2 ≤ m) : (ambient (stars m)).Admits 5 :=
  first_bound _ (contains (⟨0,by omega⟩ : Fin m))

/-- The port colours are completely unrestricted (including deletions).
Even in this relaxation at least one interior edge must be missing. -/
theorem obstruction (f : Fin 29 → Hue) (ok : Paints (localStars false) f) :
    ∃ j : Fin 29, j.val < 25 ∧ f j = 3 := by
  apply Classical.byContradiction
  intro h
  have allGood : ∀ j : Fin 29, j.val < 25 → f j ≠ 3 :=
    fun j le eq => h ⟨j,le,eq⟩
  let g : Fin 29 → Hue := fun j =>
    if j.val = 25 then 3 ^^^ f 1 ^^^ f 10 else
    if j.val = 26 then 3 ^^^ f 2 ^^^ f 4 else
    if j.val = 27 then 3 ^^^ f 18 ^^^ f 22 else
    if j.val = 28 then 3 ^^^ f 13 ^^^ f 19 else f j
  have fill : ∀ a b c : Hue, proper a b c → a ≠ 3 → b ≠ 3 →
      proper a b (3 ^^^ a ^^^ b) ∧ 3 ^^^ a ^^^ b ≠ 3 := by
    unfold proper OK
    decide +kernel
  have port {i j k : Fin 29} (hi : i.val < 25) (hj : j.val < 25)
      (hs : (i,j,k) ∈ localStars false) :=
    fill _ _ _ (ok _ hs) (allGood i hi) (allGood j hj)
  have a := port (i:=1) (j:=10) (k:=25) (by decide) (by decide) (by decide)
  have b := port (i:=2) (j:=4) (k:=26) (by decide) (by decide) (by decide)
  have c := port (i:=18) (j:=22) (k:=27) (by decide) (by decide) (by decide)
  have d := port (i:=13) (j:=19) (k:=28) (by decide) (by decide) (by decide)
  have paint : Paints (localStars false) g := by
    intro z hz
    have t := ok z hz
    simp only [localStars,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact t | exact a.1 | exact b.1 | exact c.1 | exact d.1
  have nz : ∀ j, g j ≠ 3 := by
    intro j
    unfold g
    split
    · exact a.2
    split
    · exact b.2
    split
    · exact c.2
    split
    · exact d.2
    exact allGood j (by omega)
  exact colourable_no_rank ⟨g,[],paint,fun i e => (nz i e).elim,by decide⟩ 5
    (first_bound id (fun a ha => ha))

theorem mustHit {m} {f : Fin (27*m) → Hue} (ok : Paints (stars m) f) (i : Fin m) :
    ∃ j : Fin 29, j.val < 25 ∧ f (slot i j) = 3 := by
  apply obstruction (fun j => f (slot i j))
  intro a ha
  exact ok _ (contains i a ha)

theorem resistanceLower {m t} (h : Delete (stars m) t) : m ≤ t := by
  obtain ⟨f,bad,ok,covers,bound⟩ := h
  let j := fun i : Fin m => Classical.choose (mustHit ok i)
  have spec (i : Fin m) : (j i).val < 25 ∧ f (slot i (j i)) = 3 :=
    Classical.choose_spec (mustHit ok i)
  let selected := (List.finRange m).map fun i => slot i (j i)
  have nd : selected.Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange m).imp
    intro a b ne eq
    apply ne
    have ee := congrArg Fin.val eq
    have ha := (spec a).1
    have hb := (spec b).1
    simp only [slot,dite_eq_left ha,dite_eq_left hb] at ee
    apply Fin.ext
    omega
  have inc : selected ⊆ bad := by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact covers _ (spec i).2
  have ge := nd.length_le_of_subset inc
  simp [selected] at ge
  omega

theorem notColourable (hm : 2 ≤ m) : ¬Delete (stars m) 0 := by
  intro h
  have := resistanceLower h
  omega

theorem oddnessLower {m} (C : Cover (27*m)) (h : C.valid (stars m)) : m ≤ C.oddCount :=
  resistanceLower (C.delete h)

theorem separation {m r o} (hm : 2 ≤ m) (hr : Resistance (stars m) r)
    (ho : Oddness (stars m) o) :
    m ≤ r ∧ r ≤ o ∧ (ambient (stars m)).Admits 5 :=
  ⟨resistanceLower hr.1,res_le_odd hr ho,rankBound hm⟩
end SnarkRank.Ring
