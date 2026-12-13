import HomologicalSnark.FlowerCells

/-!
Flower snarks. Cyclic edge-connectivity and girth with the twisted final seam.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026.
-/

namespace FlowerGeom
open HomologicalSnark.FlowerCells

/-! The high-to-low bits of every Link are b, c and d. Each petal
contributes its three spokes and the three links to the next petal.
Cycle uses the c,d interchange at the seam. -/

def cellWeight (x : Cell) := weight x.link + weight x.spoke
def edgeCount (w : List Cell) := (w.map cellWeight).sum

private def toll (p q : Link) : Nat :=
  if p = 0 then (if q = 0 then 0 else 4) else (if q = 0 then 2 else 1)

private theorem localToll : ∀ p q s : Link, cycleAt p ⟨q,s⟩ →
    toll p q ≤ cellWeight ⟨q,s⟩ ∧ (p = 0 → q = 0 → cellWeight ⟨q,s⟩ = 0) := by
  unfold cycleAt
  decide

/-- Crossing from the empty link to a nonempty link costs at least
four edges. The return costs at least two. A trail that never sees an
empty link uses at least one edge per petal. -/
private theorem trailBound {w : List Cell} {p q : Link} (h : Trail cycleAt p w q) :
    if p = 0 then
      (if q = 0 then edgeCount w = 0 ∨ 6 ≤ edgeCount w else 4 ≤ edgeCount w)
    else (if q = 0 then 2 ≤ edgeCount w else min w.length 6 ≤ edgeCount w) := by
  induction w generalizing p with
  | nil =>
    change p = q at h
    subst p
    by_cases hq : q = 0 <;> simp [hq,edgeCount]
  | cons x w ih =>
    have hs : toll p x.link ≤ cellWeight x ∧ (p = 0 → x.link = 0 → cellWeight x = 0) :=
      localToll p x.link x.spoke h.1
    specialize ih h.2
    change (if p = 0 then
      (if q = 0 then cellWeight x + edgeCount w = 0 ∨ 6 ≤ cellWeight x + edgeCount w
        else 4 ≤ cellWeight x + edgeCount w)
      else (if q = 0 then 2 ≤ cellWeight x + edgeCount w
        else min (w.length+1) 6 ≤ cellWeight x + edgeCount w))
    by_cases hp : p = 0 <;> by_cases hx : x.link = 0 <;> by_cases hq : q = 0 <;>
      simp only [toll, hp, hx, hq, ite_true, ite_false, true_implies, false_implies,
        and_true] at hs ih ⊢ <;> omega

theorem girthLower (w : List Cell) (h : Cycle w) (pos : 0 < edgeCount w) :
    min w.length 6 ≤ edgeCount w := by
  obtain ⟨p,hp⟩ := h
  have z : ∀ a, seam a = 0 ↔ a = 0 := by decide
  have b := trailBound hp
  by_cases he : p = 0 <;> simp only [z, he, ite_true, ite_false] at b <;> omega

/-- The five-link b strand closes without a twist. -/
theorem pentagon :
    ∃ w : List Cell, w.length = 5 ∧ Cycle w ∧ edgeCount w = 5 := by
  exact ⟨List.replicate 5 ⟨4,0⟩, rfl, ⟨4, by exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩⟩, rfl⟩

/-- Two neighbouring petals, joined along the c and d strands, give a hexagon. -/
theorem hexagon (k : Nat) (hk : 6 ≤ k) :
    ∃ w : List Cell, w.length = k ∧ Cycle w ∧ edgeCount w = 6 := by
  have empty (n : Nat) : Trail cycleAt 0 (List.replicate n ⟨0,0⟩) 0 ∧
      edgeCount (List.replicate n ⟨0,0⟩) = 0 := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [List.replicate_succ]
      exact ⟨⟨⟨rfl,rfl⟩,ih.1⟩,congrArg (0 + ·) ih.2⟩
  refine ⟨⟨3,3⟩ :: ⟨0,3⟩ :: List.replicate (k-2) ⟨0,0⟩, ?_,
    ⟨0,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,(empty _).1⟩⟩,?_⟩
  · simp only [List.length_cons, List.length_replicate]
    omega
  · exact congrArg (fun t => 4 + (2 + t)) (empty _).2

/-- Minimum edge count among nonempty even-degree edge sets. This is
five at k = 5 and six for every k ≥ 6, in particular for odd k ≥ 7. -/
theorem girth (k : Nat) (hk : 5 ≤ k) :
    (∀ w : List Cell, w.length = k → Cycle w → 0 < edgeCount w → min k 6 ≤ edgeCount w) ∧
    ∃ w : List Cell, w.length = k ∧ Cycle w ∧ edgeCount w = min k 6 := by
  constructor
  · rintro w rfl hc hp
    exact girthLower w hc hp
  · by_cases h5 : k = 5
    · subst k; exact pentagon
    · rw [Nat.min_eq_right (by omega : 6 ≤ k)]
      exact hexagon k (by omega)

/-! For cuts, one bit gives the side of the centre and the three bits of
outer give the sides of b, c and d. Each step charges the incoming links
and the spokes. The first step sees the last outer mask through seam. -/

structure Shore where
  centre : Bool
  outer : Link

def potential (flip : Bool) (p : Link) : Nat :=
  if flip then 3 - weight p else weight p

def size (flip : Bool) (x : Shore) : Nat :=
  potential flip x.outer + (x.centre ^^ flip).toNat

def crossing (p : Link) (x : Shore) : Nat :=
  weight (p ^^^ x.outer) + potential x.centre x.outer

def last (p : Link) : List Shore → Link
  | [] => p
  | x :: xs => last x.outer xs

def boundaryFrom (p : Link) : List Shore → Nat
  | [] => 0
  | x :: xs => crossing p x + boundaryFrom x.outer xs

def boundary (w : List Shore) := boundaryFrom (seam (last 0 w)) w

private def lower (j : Nat) := if j = 0 then 0 else if j = 1 then 3 else 4

private theorem localCut : ∀ (flip centre : Bool) (p q : Link),
    potential flip p ≤ crossing p ⟨centre,q⟩ + potential flip q ∧
    lower (size flip ⟨centre,q⟩) ≤ potential flip p + crossing p ⟨centre,q⟩ + potential flip q ∧
    (crossing p ⟨centre,q⟩ = 0 → potential centre q = 0) := by decide +kernel

private theorem suffix (u v : List Shore) (p : Link) :
    last p (u ++ v) = last (last p u) v ∧
    boundaryFrom p (u ++ v) = boundaryFrom p u + boundaryFrom (last p u) v := by
  induction u generalizing p with
  | nil => simp [last, boundaryFrom]
  | cons x u ih => simp [last, boundaryFrom, (ih x.outer).1, (ih x.outer).2, Nat.add_assoc]

private theorem lastIndependent (w : List Shore) (hw : 0 < w.length) (p q : Link) :
    last p w = last q w := by
  cases w with
  | nil => simp at hw
  | cons => rfl

/-- Some step costs zero. Split immediately after that monochromatic petal. -/
private theorem splitCheap (p : Link) (w : List Shore) (cheap : boundaryFrom p w < w.length) :
    ∃ (u v : List Shore) (flip : Bool), w = u ++ v ∧ potential flip (last p u) = 0 := by
  induction w generalizing p with
  | nil => simp at cheap
  | cons x w ih =>
    rw [List.length_cons,boundaryFrom] at cheap
    by_cases hz : crossing p x = 0
    · exact ⟨[x],w,x.centre,rfl,(localCut false x.centre p x.outer).2.2 hz⟩
    obtain ⟨u,v,f,rfl,hu⟩ := ih x.outer (by omega)
    exact ⟨x::u,v,f,rfl,hu⟩

/-- Spent crossings plus the selected outer vertices bounds the cut
needed for the vertices seen so far. A second selected vertex raises
the lower bound from three to four. -/
private theorem advance (f : Bool) (p : Link) (x : Shore) (t j : Nat)
    (hp : potential f p ≤ j) (ht : lower j ≤ t + potential f p) :
    lower (j + size f x) ≤ t + crossing p x + potential f x.outer := by
  have h : potential f p ≤ crossing p x + potential f x.outer ∧
      lower (size f x) ≤ potential f p + crossing p x + potential f x.outer :=
    ⟨(localCut f x.centre p x.outer).1,(localCut f x.centre p x.outer).2.1⟩
  by_cases hj : j = 0
  · rw [hj, Nat.zero_add]; omega
  by_cases hx : size f x = 0
  · rw [hx, Nat.add_zero]; omega
  have hx3 : 3 ≤ lower (size f x) := by
    unfold lower
    rw [ite_eq_right hx]
    split <;> decide
  have hj4 : lower (j + size f x) = 4 := by
    unfold lower
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hj4]
  by_cases hj1 : j = 1
  · have hj3 : lower j = 3 := by simp [hj1,lower]
    omega
  · have hj4 : lower j = 4 := by simp [lower,hj,hj1]
    omega

private theorem carry (f : Bool) (p : Link) (w : List Shore) (t j : Nat)
    (hp : potential f p ≤ j) (ht : lower j ≤ t + potential f p) :
    potential f (last p w) ≤ j + (w.map (size f)).sum ∧
    lower (j + (w.map (size f)).sum) ≤ t + boundaryFrom p w + potential f (last p w) := by
  induction w generalizing p t j with
  | nil => simpa [last,boundaryFrom] using And.intro hp ht
  | cons x w ih =>
    have next : potential f x.outer ≤ j + size f x := by unfold size; omega
    have res := ih x.outer (t + crossing p x) (j + size f x) next (advance f p x t j hp ht)
    simpa only [last, boundaryFrom, List.map_cons, List.sum_cons, Nat.add_assoc] using res

/-- Every cut of at most three edges isolates at most one vertex on
one shore. Since both shores of a cyclic cut contain cycles, this
implies cyclic 4-edge-connectivity. -/
theorem cyclicFour (w : List Shore) (hw : 5 ≤ w.length) (hc : boundary w ≤ 3) :
    (w.map (size false)).sum ≤ 1 ∨ (w.map (size true)).sum ≤ 1 := by
  let a := seam (last 0 w)
  change boundaryFrom a w ≤ 3 at hc
  have closing (f : Bool) : potential f (last a w) = potential f a := by
    rw [lastIndependent w (by omega) a 0]
    simp [a,potential,seam_weight]
  obtain ⟨u,v,f,eq,hz⟩ := splitCheap a w (by omega)
  have e := closing f
  rw [eq,(suffix u v a).1] at e
  rw [eq,(suffix u v a).2] at hc
  have first := carry f (last a u) v 0 0 (by omega) (by simp [lower])
  simp only [e,Nat.zero_add] at first
  have rest := (carry f a u _ _ first.1 first.2).2
  rw [hz] at rest
  have small : (w.map (size f)).sum ≤ 1 := by
    rw [eq,List.map_append,List.sum_append]
    unfold lower at rest
    split at rest
    · omega
    · split at rest <;> omega
  cases f
  · exact .inl small
  · exact .inr small

end FlowerGeom
