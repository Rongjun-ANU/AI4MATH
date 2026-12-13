import HomologicalSnark.FlowerCells
import HomologicalSnark.FlowerWalks

/-! Link coordinates, closed two-factors and pointwise binary addition on Flower graphs.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerCells
open FlowerTransfer (twist)

theorem seam_encode : ∀ u, seam (encode u) = encode (twist u) := by decide
theorem seam_xor : ∀ p q, seam (p ^^^ q) = seam p ^^^ seam q := by decide
theorem encode_zero : encode 0 = 0 := by decide

def lastWord (p : Link) : List Letter → Link
  | [] => p
  | u :: w => lastWord (encode u) w

private theorem last_independent {w : List Letter} (ne : w ≠ []) (p q : Link) :
    lastWord p w = lastWord q w := by cases w <;> simp_all [lastWord]

theorem last_realize (w : List Letter) (p : Link) : lastLink p (realize p w) = lastWord p w := by
  induction w generalizing p with
  | nil => rfl
  | cons u w ih => exact ih _

def fromWord (w : List Letter) := realize (seam (lastWord 0 w)) w

theorem realize_word (w : List Letter) (p : Link) : linkWord (realize p w) = w := by
  induction w generalizing p with
  | nil => rfl
  | cons u w ih =>
    change decode (encode u) :: linkWord (realize (encode u) w) = u :: w
    rw [decode_encode, ih]

private theorem realize_cycle (w : List Letter) (p : Link) (hp : parity p = false) :
    Trail cycleAt p (realize p w) (lastWord p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons u w ih =>
    exact ⟨(cycle_rule _ _ _).mpr ⟨rfl,hp.trans (parity_encode u).symm⟩, ih _ (parity_encode _)⟩

private theorem last_even (w : List Letter) (p : Link) (hp : parity p = false) :
    parity (lastWord p w) = false := by
  induction w generalizing p with
  | nil => exact hp
  | cons u w ih => exact ih _ (parity_encode _)

theorem fromWord_cycle_even (w : List Letter) :
    Cycle (fromWord w) ∧ totalParity (fromWord w) = false := by
  let p := seam (lastWord 0 w)
  have even : parity p = false := (seam_parity _).trans (last_even w 0 rfl)
  have t := realize_cycle w p even
  refine ⟨⟨p, ?_⟩, ?_⟩
  · cases w with
    | nil => rfl
    | cons u w =>
      change Trail cycleAt p (realize p (u :: w)) (seam (seam _))
      rw [seam_involutive]
      exact t
  · change totalParity (realize p w) = false
    rw [cycle_parity t, even, Bool.and_false]

private theorem close_reconstruction {ss : List Cell} {p : Link} (ne : linkWord ss ≠ [])
    (rec : realize p (linkWord ss) = ss) (endEq : lastLink p ss = seam p) :
    fromWord (linkWord ss) = ss := by
  have q := last_realize (linkWord ss) p
  rw [rec, endEq, last_independent ne p 0] at q
  unfold fromWord
  rw [← q, seam_involutive, rec]

theorem even_coordinates {ss : List Cell} (cycle : Cycle ss) (odd : ss.length % 2 = 1)
    (even : totalParity ss = false) : fromWord (linkWord ss) = ss := by
  obtain ⟨p,t⟩ := cycle
  apply close_reconstruction _ (even_reconstruct t (even_start t odd even)) (trail_end t)
  intro h
  have len : ss.length = 0 := by simpa only [linkWord, List.length_map, List.length_nil] using congrArg List.length h
  omega

def ProperWord (w : List Letter) : Prop := ∃ p, p ≠ 0 ∧ ColourTrail p w (twist p)

theorem factor_word {ss : List Cell} (hf : Factor ss) (odd : ss.length % 2 = 1) :
    ProperWord (linkWord ss) ∧ fromWord (linkWord ss) = ss := by
  obtain ⟨p,t⟩ := hf
  have wt := factor_start t odd
  obtain ⟨ct,rec⟩ := factor_colours t wt
  have enc := weight2_code _ wt
  have eq : decode (seam p) = twist (decode p) := by
    calc decode (seam p) = decode (seam (encode (decode p))) := by rw [enc.1]
         _ = _ := by rw [seam_encode, decode_encode]
  refine ⟨⟨decode p,enc.2,eq ▸ ct⟩, close_reconstruction ?_ rec (trail_end t)⟩
  intro h
  have len : ss.length = 0 := by simpa only [linkWord, List.length_map, List.length_nil] using congrArg List.length h
  omega

theorem word_factor {w : List Letter} (good : ProperWord w) (ne : w ≠ []) : Factor (fromWord w) := by
  obtain ⟨p,nz,ct⟩ := good
  have t := colours_factor nz ct
  have q := trail_end t
  rw [last_realize, last_independent ne (encode p) 0, ← seam_encode] at q
  refine ⟨encode p, ?_⟩
  change Trail factorAt (encode p) (realize (seam (lastWord 0 w)) w) (seam (encode p))
  rw [q, seam_involutive, seam_encode]
  exact t

/-- All three lists and their sum have the same edge coordinates and length. -/
inductive Sum3 (f : α → α → α → α) : List α → List α → List α → List α → Prop
  | nil : Sum3 f [] [] [] []
  | cons {a b c x y z w} : Sum3 f x y z w → Sum3 f (a::x) (b::y) (c::z) (f a b c::w)

def xor3 (a b c : BitVec m) := a ^^^ b ^^^ c
def cellSum (a b c : Cell) : Cell := ⟨xor3 a.link b.link c.link, xor3 a.spoke b.spoke c.spoke⟩

theorem sum3_unique {f : α → α → α → α} {x y z u v} (h : Sum3 f x y z u)
    (k : Sum3 f x y z v) : u = v := by
  induction h generalizing v with
  | nil => cases k; rfl
  | cons h ih => cases k with | cons k => exact congrArg (_ :: ·) (ih k)

theorem sum3_lengths {f : α → α → α → α} {x y z w} (h : Sum3 f x y z w) :
    x.length = w.length ∧ y.length = w.length ∧ z.length = w.length := by
  induction h with
  | nil => simp
  | cons h ih => simp [ih.1,ih.2.1,ih.2.2]

private theorem encode_three (a b c : Letter) : encode (xor3 a b c) = xor3 (encode a) (encode b) (encode c) := by
  simp only [xor3, encode_xor]

private theorem spoke_three : ∀ a b c p q r : Link,
    xor3 (p ^^^ a) (q ^^^ b) (r ^^^ c) = xor3 p q r ^^^ xor3 a b c := by
  intro a b c p q r
  unfold xor3
  ac_rfl

private theorem sum_realize {x y z w} (h : Sum3 xor3 x y z w) (p q r : Link) :
    Sum3 cellSum (realize p x) (realize q y) (realize r z) (realize (xor3 p q r) w) := by
  induction h generalizing p q r with
  | nil => exact .nil
  | @cons a b c x y z w h ih =>
    simp only [realize, encode_three]
    have head : cellSum ⟨encode a,p ^^^ encode a⟩ ⟨encode b,q ^^^ encode b⟩ ⟨encode c,r ^^^ encode c⟩ =
        ⟨xor3 (encode a) (encode b) (encode c),xor3 p q r ^^^ xor3 (encode a) (encode b) (encode c)⟩ :=
      by simp only [cellSum,spoke_three]
    rw [← head]
    exact .cons (ih _ _ _)

private theorem sum_last {x y z w} (h : Sum3 xor3 x y z w) (p q r : Link) :
    lastWord (xor3 p q r) w = xor3 (lastWord p x) (lastWord q y) (lastWord r z) := by
  induction h generalizing p q r with
  | nil => rfl
  | cons h ih => simp only [lastWord,encode_three]; exact ih _ _ _

theorem sum_fromWord {x y z w} (h : Sum3 xor3 x y z w) :
    Sum3 cellSum (fromWord x) (fromWord y) (fromWord z) (fromWord w) := by
  have last := sum_last h 0 0 0
  change lastWord 0 w = _ at last
  unfold fromWord
  rw [last, xor3, seam_xor, seam_xor]
  exact sum_realize h _ _ _

def Nonzero (ss : List Cell) := ∃ s ∈ ss, s.link ≠ 0 ∨ s.spoke ≠ 0
def Forbidden (ss : List Cell) := ∃ x y z, Factor x ∧ Factor y ∧ Factor z ∧ Sum3 cellSum x y z ss

private theorem zero_word_last {w : List Letter} (h : ∀ u ∈ w, u = 0) : lastWord 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    have h0 := h u (by simp)
    subst u
    exact ih (fun x hx => h x (by simp [hx]))

private theorem zero_cells {w : List Letter} (h : ∀ u ∈ w, u = 0) :
    ∀ s ∈ realize 0 w, s.link = 0 ∧ s.spoke = 0 := by
  induction w with
  | nil => simp [realize]
  | cons u w ih =>
    have h0 := h u (by simp)
    subst u
    simp only [realize, encode_zero, List.forall_mem_cons]
    exact ⟨⟨by decide,by decide⟩, ih (fun x hx => h x (by simp [hx]))⟩

theorem word_nonzero_iff (w : List Letter) : Nonzero (fromWord w) ↔ ∃ u ∈ w, u ≠ 0 := by
  constructor
  · intro nz
    apply Classical.byContradiction
    intro h
    have zeros : ∀ u ∈ w, u = 0 := fun u hu => Classical.byContradiction fun ne => h ⟨u,hu,ne⟩
    obtain ⟨s,hs,nn⟩ := nz
    rw [fromWord, zero_word_last zeros] at hs
    have H := zero_cells zeros s hs
    exact nn.elim (fun ne => ne H.1) (fun ne => ne H.2)
  · rintro ⟨u,hu,nz⟩
    have hit : u ∈ linkWord (fromWord w) := by simpa only [fromWord,realize_word] using hu
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp hit
    refine ⟨s,hs,Or.inl ?_⟩
    intro hz
    apply nz
    rw [←eq,hz]
    rfl

end HomologicalSnark.FlowerCells
