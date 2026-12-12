import HomologicalSnark.SevenFaceData

/-! A seven-face obstruction by packing cycles into the 54 edge sides of Blanusa 1.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.SevenFaces
open Presentation

abbrev Mask := BitVec 27

def weight (x : Mask) := ((List.finRange 27).filter (fun i => x.getLsbD i.val)).length

private def value (i : Fin 20) : Mask := certificateOne.factors[i.val]'i.isLt

private def witnessValue (p : Fin 20 × Fin 20 × Fin 20) := value p.1 ^^^ value p.2.1 ^^^ value p.2.2

private def badOne (t : Mask) := (SevenFaceData.witnesses[t.toNat % 128]?.getD []).any
  (fun p => witnessValue p == t)

private theorem bad_sound {t : Mask} (h : badOne t = true) : blanusaOne.Forbidden t := by
  obtain ⟨p,_,e⟩ := List.any_eq_true.mp h
  have f (i : Fin 20) : blanusaOne.Factor (value i) :=
    (blanusaOne_factors _).mp (List.getElem_mem _)
  exact ⟨_,_,_,f p.1,f p.2.1,f p.2.2,eq_of_beq e⟩

private def compatible (bad : Mask → Bool) (t : Mask) (chosen : List Mask) :=
  chosen.all fun y => t != y && !bad (t ^^^ y) &&
    chosen.all (fun z => y == z || (t &&& y &&& z) == 0)

/-- When k slots remain, the lightest available choice has weight at most budget/k.
The accumulated face list tests forbidden pair sums and the two-side capacity of every edge. -/
private def search (bad : Mask → Bool) (pool : List (Mask × Nat)) : Nat → Nat → Nat → List Mask → Bool
  | 0, _, _, _ => true
  | k+1, budget, floor, chosen =>
    (pool.takeWhile (fun tw => (k+1)*tw.2 ≤ budget)).any fun (t,w) =>
      floor ≤ w && compatible bad t chosen && search bad pool k (budget-w) w (t::chosen)

private def weightsAt (w : Nat) := SevenFaceData.candidates[w]?.getD []
private def candidates := (List.range 28).flatMap (fun w => (weightsAt w).map (fun t => (t,w)))

private theorem grouped_order : candidates.Pairwise (fun a b => a.2 ≤ b.2) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro w _
    exact List.pairwise_map.mpr (List.pairwise_of_forall (fun _ _ => Nat.le_refl w))
  · apply List.pairwise_le_range.imp
    intro a b le x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact le

private theorem mem_light {ps : List (Mask × Nat)} {t : Mask × Nat} {k budget : Nat}
    (ord : ps.Pairwise (fun a b => a.2 ≤ b.2)) (mem : t ∈ ps) (h : k*t.2 ≤ budget) :
    t ∈ ps.takeWhile (fun p => decide (k*p.2 ≤ budget)) := by
  induction ps with
  | nil => simp at mem
  | cons p ps ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · simp [List.takeWhile,h]
    · have cheap := Nat.le_trans (Nat.mul_le_mul_left k ((List.pairwise_cons.mp ord).1 t tail)) h
      simp [List.takeWhile,cheap,ih (List.pairwise_cons.mp ord).2 tail]

private def Good (bad : Mask → Bool) (xs : List Mask) : Prop :=
  (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → bad (a ^^^ b) = false) ∧
  ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, a ≠ b → a ≠ c → b ≠ c → a &&& b &&& c = 0

private theorem weight_lower {x : Mask} {xs : List Mask} (h : ∀ y ∈ xs, weight x ≤ weight y) :
    xs.length * weight x ≤ (xs.map weight).sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have le := h y (by simp)
    have rest := ih (fun z hz => h z (by simp [hz]))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]; omega

private theorem search_complete {bad : Mask → Bool} {ps : List (Mask × Nat)} {full : List Mask}
    (good : Good bad full) (listed : ∀ t ∈ full, (t,weight t) ∈ ps)
    (ord : ps.Pairwise (fun a b => a.2 ≤ b.2))
    (xs : List Mask) (chosen : List Mask) (budget floor : Nat)
    (sub : xs ⊆ full) (prev : chosen ⊆ full) (nd : xs.Nodup)
    (fresh : ∀ t ∈ xs, t ∉ chosen)
    (order : xs.Pairwise (fun a b => weight a ≤ weight b))
    (room : (xs.map weight).sum ≤ budget) (above : ∀ t ∈ xs, floor ≤ weight t) :
    search bad ps xs.length budget floor chosen = true := by
  induction xs generalizing chosen budget floor with
  | nil => rfl
  | cons x xs ih =>
    have hx := sub (by simp : x ∈ x::xs)
    have hxs : xs ⊆ full := fun _ ht => sub (List.mem_cons_of_mem _ ht)
    obtain ⟨least,tailOrder⟩ := List.pairwise_cons.mp order
    have lower := weight_lower least
    have budget' : weight x + (xs.map weight).sum ≤ budget := room
    have fits : (xs.length+1)*weight x ≤ budget := by rw [Nat.succ_mul]; omega
    have newprev : x::chosen ⊆ full := List.cons_subset.mpr ⟨hx,prev⟩
    apply List.any_eq_true.mpr
    refine ⟨(x,weight x),mem_light ord (listed x hx) fits,?_⟩
    simp only [decide_eq_true (above x (by simp)),Bool.true_and,Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro y hy
      have xy : x ≠ y := fun eq => fresh x (by simp) (eq ▸ hy)
      simp only [bne_iff_ne,Bool.and_eq_true,Bool.not_eq_true']
      refine ⟨⟨xy,good.1 x hx y (prev hy) xy⟩,List.all_eq_true.mpr ?_⟩
      intro z hz
      by_cases yz : y = z
      · simp [yz]
      · have xz : x ≠ z := fun eq => fresh x (by simp) (eq ▸ hz)
        simp [good.2 x hx y (prev hy) z (prev hz) xy xz yz]
    · apply ih _ _ _ hxs newprev (List.nodup_cons.mp nd).2 _ tailOrder (by omega) least
      intro t ht hmem
      rcases List.mem_cons.mp hmem with rfl|h
      · exact (List.nodup_cons.mp nd).1 ht
      · exact fresh t (List.mem_cons_of_mem _ ht) h

set_option maxHeartbeats 16000000
set_option maxRecDepth 32000

private theorem coverage : (enumerateCycles blanusaOne.stars).all (fun t =>
    t == 0 || badOne t || (weightsAt (weight t)).contains t) = true := by decide +kernel

private theorem exhausted :
    search badOne candidates 7 54 0 [] = false := by decide +kernel

/-- Every seven distinct nonzero cycles within the face-side budget and with no edge in
three faces contain a forbidden singleton or a forbidden pair sum. -/
theorem first_seven_faces (xs : List Mask) (seven : xs.length = 7) (nd : xs.Nodup)
    (cy : ∀ t ∈ xs, blanusaOne.IsCycle t ∧ t ≠ 0)
    (room : (xs.map weight).sum ≤ 54)
    (sides : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, a ≠ b → a ≠ c → b ≠ c → a &&& b &&& c = 0) :
    (∃ a ∈ xs, blanusaOne.Forbidden a) ∨
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ blanusaOne.Forbidden (a ^^^ b) := by
  classical
  apply Classical.byContradiction
  intro no
  have single (a) (ha : a ∈ xs) : badOne a = false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => no (.inl ⟨a,ha,bad_sound h⟩)
  have good : Good badOne xs := by
    refine ⟨fun a ha b hb ab => Bool.eq_false_iff.mpr (fun h => ?_),sides⟩
    exact no (.inr ⟨a,ha,b,hb,ab,bad_sound h⟩)
  have listed (a) (ha : a ∈ xs) : (a,weight a) ∈ candidates := by
    obtain ⟨cycle,nz⟩ := cy _ ha
    have hit := List.all_eq_true.mp coverage a (cycle_mem_enumeration certificateOne_valid.1 cycle)
    have mem : a ∈ weightsAt (weight a) := by
      simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hit
      exact hit.resolve_left (fun h => h.elim nz (fun e => by rw [single _ ha] at e; contradiction))
    have small : weight a < 28 := by
      have le := List.length_filter_le (fun i : Fin 27 => a.getLsbD i.val) (List.finRange 27)
      simp only [List.length_finRange] at le
      change ((List.finRange 27).filter _).length < 28
      omega
    exact List.mem_flatMap.mpr ⟨weight a,List.mem_range.mpr small,List.mem_map.mpr ⟨a,mem,rfl⟩⟩
  let le (a b : Mask) := decide (weight a ≤ weight b)
  let ys := xs.mergeSort le
  have perm : ys.Perm xs := List.mergeSort_perm _ _
  have order : ys.Pairwise (fun a b => weight a ≤ weight b) := by
    have h := List.pairwise_mergeSort (le := le) (fun a b c => by simp [le]; omega)
      (fun a b => by simp [le]; omega) xs
    simpa [le,ys] using h
  have outcome := search_complete good listed grouped_order ys [] 54 0 perm.subset (by simp) (perm.nodup_iff.mpr nd)
    (by simp) order (by rwa [(perm.map weight).sum_nat]) (by simp)
  rw [perm.length_eq, seven, exhausted] at outcome
  contradiction

end HomologicalSnark.SevenFaces
