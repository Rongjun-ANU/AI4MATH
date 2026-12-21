import SnarkRank.Supplement
/-! The two low-oddness families. Theorem 1.5 is assembled in SnarkRank.lean.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Families
open Bl Colour Ring
set_option synthInstance.maxSize 512
set_option maxHeartbeats 5000000

/-- true selects Goldberg. The last three slots are incoming links. -/
def width (g : Bool) := if g then 12 else 6

def cell : (g twist : Bool) → List (Star (width g + 3))
  | true, swap => [(0,11,14),(0,4,6),(1,2,if swap then 12 else 13),(1,3,10),
                    (2,4,5),(3,6,7),(7,8,if swap then 13 else 12),(5,8,9)]
  | false, swap => [(0,1,2),(0,3,6),(1,4,if swap then 8 else 7),(2,5,if swap then 7 else 8)]

def loc (g : Bool) (i : Fin k) (j : Fin (width g + 3)) : Fin (width g * k) :=
  if h : j.val < width g then ⟨width g * i.val + j.val,by cases g <;> simp [width] at * <;> omega⟩
  else ⟨width g * (prev i).val + (j.val - 3),by
    have := (prev i).isLt
    have := j.isLt
    cases g <;> simp [width] at * <;> omega⟩

def renameStar (f : Fin n → Fin m) (s : Star n) : Star m := (f s.1,f s.2.1,f s.2.2)

def cells (g sw : Bool) (k : Nat) : List (Star (width g * k)) :=
  (List.finRange k).flatMap fun i =>
    (cell g (sw && i.val == 0)).map (renameStar (loc g i))

abbrev flower := cells false true
abbrev gold := cells true false

def edgeSet (s : Star m) : Nat := (1 <<< s.1.val) ||| (1 <<< s.2.1.val) ||| (1 <<< s.2.2.val)

theorem conventions :
    (flower 3).reverse.map edgeSet =
      Census.J3.stars.map edgeSet ∧
    (gold 3).reverse.map edgeSet =
      Census.G3.stars.map edgeSet ∧
    (cells true true 3).reverse.map edgeSet =
      Census.TG3.stars.map edgeSet := by decide +kernel

theorem injective (g : Bool) (hk : 2 ≤ k) (i : Fin k) {j t}
    (eq : loc g i j = loc g i t) : j = t := by
  have e := congrArg Fin.val eq
  have a := j.isLt
  have b := t.isLt
  have ne : (prev i).val ≠ i.val := by unfold prev; split <;> simp <;> omega
  apply Fin.ext
  unfold loc at e
  cases g <;> simp only [width, Bool.false_eq_true, ite_true, ite_false] at e a b <;>
    split at e <;> split at e <;> simp only at e <;> omega

private theorem localCount (g sw : Bool) (j : Fin (width g + 3)) :
    ((cell g sw).flatMap ports).count j = if j.val < width g - 3 then 2 else 1 := by
  decide +revert

def indexOf (g : Bool) (e : Fin (width g*k)) : Fin k :=
  ⟨e.val/width g,by have := e.isLt; cases g <;> simp [width] at * <;> omega⟩

def other (g : Bool) (e : Fin (width g*k)) :=
  if e.val%width g < width g-3 then indexOf g e else next (indexOf g e)

private theorem next_prev (i : Fin k) : next (prev i) = i := by
  apply Fin.ext
  unfold prev
  split <;> unfold next <;> simp <;> (try split) <;> simp_all only <;> omega

private theorem prev_next (i : Fin k) : prev (next i) = i := by
  apply Fin.ext
  unfold prev next
  split <;> simp <;> omega

private theorem localHits (g sw : Bool) (hk : 2 ≤ k) (e : Fin (width g*k)) (i : Fin k) :
    (((cell g sw).flatMap ports).map (loc g i)).count e =
      (if i = indexOf g e then 1 else 0) + (if i = other g e then 1 else 0) := by
  let b := indexOf g e
  have value (j : Fin (width g+3)) (eq : loc g i j = e) :
      (((cell g sw).flatMap ports).map (loc g i)).count e =
        if j.val < width g - 3 then 2 else 1 := by
    rw [← eq,mappedCount _ (fun _ _ => injective g hk i),localCount]
  have modlt : e.val % width g < width g := Nat.mod_lt _ (by unfold width; split <;> decide)
  have decomp : width g*b.val + e.val%width g = e.val := Nat.div_add_mod _ _
  have ne : b ≠ next b := by
    unfold next; split <;> intro h <;> have := congrArg Fin.val h <;> simp at this <;> omega
  by_cases hi : i = b
  · subst i
    rw [value ⟨e.val%width g,by omega⟩ (by apply Fin.ext; simp only [loc,dite_eq_left modlt]; exact decomp)]
    change (if e.val%width g < width g - 3 then 2 else 1) = (if b = b then 1 else 0) +
      (if b = (if e.val%width g < width g - 3 then b else next b) then 1 else 0)
    split <;> simp
  · by_cases t : i = other g e
    · unfold other at t
      split at t
      · contradiction
      · rename_i big
        have pi : prev i = b := by rw [t,prev_next]
        have high : ¬e.val%width g + 3 < width g := by omega
        rw [value ⟨e.val%width g+3,by omega⟩ (by
          apply Fin.ext
          simp only [loc,dite_eq_right high,pi,Nat.add_sub_cancel]
          exact decomp)]
        rw [ite_eq_right hi,ite_eq_left (show i = other g e by unfold other; rw [ite_eq_right big]; exact t)]
        rw [ite_eq_right (show ¬ ((⟨e.val%width g+3,by omega⟩ : Fin (width g + 3)).val) < width g - 3 by simp only; omega)]
    · rw [ite_eq_right hi,ite_eq_right t]
      apply List.count_eq_zero.mpr
      intro h
      obtain ⟨j,_,p⟩ := List.mem_map.mp h
      have eq := congrArg Fin.val p
      have bd := j.isLt
      unfold loc at eq
      split at eq
      · rename_i jl
        apply hi
        apply Fin.ext
        change i.val = e.val / width g
        cases g <;> simp [width] at eq bd jl ⊢ <;> omega
      · rename_i jh
        apply t
        have h1 : indexOf g e = prev i := by
          apply Fin.ext
          change e.val / width g = (prev i).val
          cases g <;> simp [width] at eq bd jh ⊢ <;> omega
        have h2 : ¬e.val % width g < width g - 3 := by
          cases g <;> simp [width] at eq bd jh ⊢ <;> omega
        rw [other,ite_eq_right h2,h1,next_prev]

theorem cubicCells (g sw : Bool) (hk : 2 ≤ k) : Cubic (cells g sw k) := by
  constructor
  · intro s hs
    obtain ⟨i,_,hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    have nd : ∀ (g t : Bool), ∀ x ∈ cell g t, (ports x).Nodup := by decide
    change ((ports a).map (loc g i)).Nodup
    exact List.pairwise_map.mpr ((nd _ _ _ ha).imp fun h e => h (injective g hk i e))
  · intro e
    have eq : (cells g sw k).flatMap ports = (List.finRange k).flatMap (fun i =>
        ((cell g (sw && i.val == 0)).flatMap ports).map (loc g i)) := by
      simp only [cells,List.flatMap_assoc,List.flatMap_map,List.map_flatMap]
      rfl
    rw [eq,List.count_flatMap]
    simp only [Function.comp_def,localHits g _ hk]
    rw [split_sum (fun i => if i = indexOf g e then 1 else 0)
      (fun i => if i = other g e then 1 else 0)]
    simp [delta _ _ (List.nodup_finRange _)]

/-- Separate the resistance deduction from the cover constructions. -/
theorem second_separation (k : Nat) (large : 5 ≤ k) (odd : k%2 = 1)
    (js : ¬ Delete (flower k) 0) (gs : ¬ Delete (gold k) 0)
    (jo : Oddness (flower k) 2) (go : Oddness (gold k) 2) :
    Resistance (flower k) 2 ∧ Resistance (gold k) 2 ∧
    HomologicalSnark.FlowerCells.HasRank k (2*k) ∧
    ∃ r, (Gold.graph k).HasRank r ∧ k ≤ r ∧ r ≤ 4*k :=
  ⟨resistanceTwo (cubicCells false true (by omega)) js jo,
   resistanceTwo (cubicCells true false (by omega)) gs go,
   HomologicalSnark.FlowerCells.flower_rank k large odd,Gold.growth (by omega) odd⟩
end SnarkRank.Families
