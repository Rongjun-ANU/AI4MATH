import SnarkRank.RingCover
import SnarkRank.RingGeometry
/-! The ring star list has exactly 18m vertices and each edge occurs
twice. Its labelled connections agree with the local even-set test.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Ring
open Bl Colour
set_option maxHeartbeats 3000000

theorem order (m : Nat) : (stars m).length = 18*m := by
  have tsum (xs : List (Fin m)) : (xs.map fun _ => 18).sum = 18*xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  simp [stars,List.length_flatMap,localStars,tsum]

theorem compat (x : Pole) : RingGeom.evenPole x = valid false false x := by
  simp [RingGeom.evenPole,RingGeom.star,valid,block,anchor,star,M,lastB,Bool.and_assoc]

theorem slotInj (hm : 2 ≤ m) (i : Fin m) {a b} (h : slot i a = slot i b) : a = b := by
  have e := congrArg Fin.val h
  apply Fin.ext
  unfold slot prev at e
  split at e <;> split at e <;> (repeat' first | split at e)
  all_goals simp only at e
  all_goals omega

theorem mappedCount {m n} (f : Fin m → Fin n)
    (inj : ∀ a b, f a = f b → a = b) (xs : List (Fin m)) (a : Fin m) :
    (xs.map f).count (f a) = xs.count a := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have eq : (f b == f a) = (b == a) := by
      by_cases h : b = a
      · simp [h]
      · rw [beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr (show f b ≠ f a from fun e => h (inj b a e))]
    simp only [List.map_cons,List.count_cons,eq,ih]

def next (i : Fin m) : Fin m :=
  if h : i.val+1 < m then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

private def hits (i : Fin m) (e : Fin (27*m)) :=
  ((((localStars false).flatMap ports).map (slot i)).count e)

private theorem total (x : Fin 29) :
    ((localStars false).flatMap ports).count x = if x.val < 25 then 2 else 1 := by
  decide +revert

private theorem hits_eq (hm : 2 ≤ m) (i : Fin m) (e : Fin (27*m)) :
    hits i e =
    let b : Fin m := ⟨e.val/27,by omega⟩
    (if i = b then 1 else 0) + (if i = (if e.val%27 < 25 then b else next b) then 1 else 0) := by
  let b : Fin m := ⟨e.val/27,by omega⟩
  have countAt (j : Fin 29) (eq : slot i j = e) :
      hits i e = if j.val < 25 then 2 else 1 := by
    rw [← eq,hits,mappedCount _ (fun _ _ => slotInj hm i),total]
  change hits i e = (if i = b then 1 else 0) + _
  by_cases hi : i = b
  · subst i
    by_cases small : e.val%27 < 25
    · rw [countAt ⟨e.val%27,by omega⟩ (by
        apply Fin.ext; simp only [slot,dite_eq_left small,b]; omega)]
      simp [b,small]
    · have nb : b ≠ next b := by
        unfold next; split <;> intro h <;> have := congrArg Fin.val h <;> simp at this <;> omega
      have eq := countAt ⟨e.val%27+2,by omega⟩ (by
        apply Fin.ext
        simp only [slot,dite_eq_right (show ¬ e.val%27+2 < 25 by omega),
          dite_eq_right (show ¬ e.val%27+2 < 27 by omega),b]
        omega)
      rw [eq]
      change (if e.val%27+2 < 25 then 2 else 1) = _ + (if b = (if e.val%27 < 25 then b else next b) then 1 else 0)
      simp [small,nb,show ¬ e.val%27+2 < 25 by omega]
  · by_cases port : e.val%27 ≥ 25 ∧ i = next b
    · have big : ¬ e.val%27 < 25 := by omega
      have pi : prev i = b := by
        rw [port.2]
        apply Fin.ext
        unfold next prev
        split <;> simp <;> omega
      have eq := countAt ⟨e.val%27,by omega⟩ (by
        apply Fin.ext
        simp only [slot,dite_eq_right big,dite_eq_left (show e.val%27 < 27 by omega),pi,b]
        omega)
      rw [eq]
      simp only [big,ite_false,hi]
      change 1 = 0 + (if i = next b then 1 else 0)
      simp [port.2]
    · have zero : hits i e = 0 := by
        apply List.count_eq_zero.mpr
        intro he
        obtain ⟨j,_,eq⟩ := List.mem_map.mp he
        have q := congrArg Fin.val eq
        unfold slot at q
        split at q
        · simp only at q; apply hi; apply Fin.ext; simp [b]; omega
        · split at q
          · simp only at q
            apply port
            have hx : prev i = b := by apply Fin.ext; simp [b]; omega
            refine ⟨by omega,?_⟩
            rw [← hx]
            apply Fin.ext
            unfold next prev
            split <;> simp <;> (try split) <;> simp_all only <;> omega
          · simp only at q; apply hi; apply Fin.ext; simp [b]; omega
      rw [zero]
      change 0 = (if i = b then 1 else 0) + (if i = (if e.val%27 < 25 then b else next b) then 1 else 0)
      by_cases small : e.val%27 < 25
      · simp [small,hi]
      · simp [small,hi,show i ≠ next b from fun h => port ⟨by omega,h⟩]

theorem delta (a : Fin m) (xs : List (Fin m)) (nd : xs.Nodup) :
    (xs.map fun i => if i = a then 1 else 0).sum = if a ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    by_cases eq : a = b
    · subst b; simp [ih n,ne]
    · simp [ih n,eq,Ne.symm eq]

theorem split_sum {α} (f g : α → Nat) (xs : List α) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem cubic (hm : 2 ≤ m) : Cubic (stars m) := by
  constructor
  · intro s hs
    obtain ⟨i,_,hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    have t : ∀ x ∈ localStars false, (ports x).Nodup := by decide
    change ((ports a).map (slot i)).Nodup
    exact List.pairwise_map.mpr ((t a ha).imp fun ne e => ne (slotInj hm i e))
  · intro e
    have eq : (stars m).flatMap ports = (List.finRange m).flatMap (fun i =>
        ((localStars false).flatMap ports).map (slot i)) := by
      simp only [stars,List.flatMap_assoc,List.flatMap_map,List.map_flatMap]
      rfl
    rw [eq,List.count_flatMap]
    change ((List.finRange m).map fun i => hits i e).sum = 2
    simp only [hits_eq hm]
    rw [split_sum (fun i : Fin m => if i = (⟨e.val/27,by omega⟩ : Fin m) then 1 else 0)
      (fun i => if i = (if e.val%27 < 25 then ⟨e.val/27,by omega⟩ else next ⟨e.val/27,by omega⟩) then 1 else 0)]
    simp [delta _ _ (List.nodup_finRange _)]
end SnarkRank.Ring
