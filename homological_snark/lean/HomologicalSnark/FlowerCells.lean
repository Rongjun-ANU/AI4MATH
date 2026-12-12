import Std

/-! The six incidence coordinates of a Flower petal. The link bits, from high to low,
are the b, c and d strands. The seam interchanges c and d.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerCells

abbrev Link := BitVec 3
abbrev Letter := BitVec 2

structure Cell where
  link : Link
  spoke : Link
  deriving DecidableEq

def weight (p : Link) := (p.getLsbD 0).toNat + (p.getLsbD 1).toNat + (p.getLsbD 2).toNat
def parity (p : Link) := p.getLsbD 0 ^^ p.getLsbD 1 ^^ p.getLsbD 2
def seam (x : Link) := (x &&& 4) ||| ((x &&& 1) <<< 1) ||| ((x &&& 2) >>> 1)

def encode (u : Letter) : Link := if u = 0 then 0 else if u = 1 then 3 else if u = 2 then 5 else 6
def decode (p : Link) : Letter := if p = 3 then 1 else if p = 5 then 2 else if p = 6 then 3 else 0

theorem decode_encode : ∀ u, decode (encode u) = u := by decide
theorem even_encode : ∀ x, parity x = false → encode (decode x) = x := by decide
theorem parity_encode : ∀ u, parity (encode u) = false := by decide
theorem encode_xor : ∀ u v, encode (u ^^^ v) = encode u ^^^ encode v := by decide
theorem seam_involutive : ∀ l, seam (seam l) = l := by decide
theorem seam_weight : ∀ l, weight (seam l) = weight l := by decide
theorem seam_parity : ∀ l, parity (seam l) = parity l := by decide

/-- At the centre check its three spokes. At each of its three outer vertices
check the incoming link, outgoing link and spoke on that strand. -/
def cycleAt (p : Link) (s : Cell) : Prop := parity s.spoke = false ∧ p ^^^ s.link ^^^ s.spoke = 0
def factorAt (p : Link) (s : Cell) : Prop :=
  weight s.spoke = 2 ∧ ∀ i : Fin 3, (p.getLsbD i.val).toNat + (s.link.getLsbD i.val).toNat +
    (s.spoke.getLsbD i.val).toNat = 2

theorem cycle_rule : ∀ p q s : Link, cycleAt p ⟨q,s⟩ ↔ s = p ^^^ q ∧ parity p = parity q := by
  unfold cycleAt; decide
theorem factor_balance : ∀ p q s : Link, factorAt p ⟨q,s⟩ → weight p + weight q = 4 := by
  unfold factorAt; decide
theorem factor_at_two : ∀ p q s : Link, weight p = 2 → weight q = 2 →
    (factorAt p ⟨q,s⟩ ↔ p ≠ q ∧ s = p ^^^ q) := by unfold factorAt; decide
theorem weight2_code : ∀ p : Link, weight p = 2 → encode (decode p) = p ∧ decode p ≠ 0 := by decide
theorem code_weight : ∀ u : Letter, u ≠ 0 → weight (encode u) = 2 := by decide

/-- The parameter at each end is the link seen from that side of the seam. -/
def Trail (localRule : Link → Cell → Prop) (p : Link) : List Cell → Link → Prop
  | [], q => p = q
  | s :: ss, q => localRule p s ∧ Trail localRule s.link ss q

def Cycle (ss : List Cell) := ∃ p, Trail cycleAt p ss (seam p)
def Factor (ss : List Cell) := ∃ p, Trail factorAt p ss (seam p)
def totalParity : List Cell → Bool
  | [] => false
  | s :: ss => parity s.link ^^ parity s.spoke ^^ totalParity ss

def linkWord (ss : List Cell) := ss.map fun s => decode s.link

/-- The links uniquely determine every spoke of a cycle. -/
def realize (p : Link) : List Letter → List Cell
  | [] => []
  | u :: w => let q := encode u; ⟨q,p ^^^ q⟩ :: realize q w

def lastLink (p : Link) : List Cell → Link
  | [] => p
  | s :: ss => lastLink s.link ss

theorem trail_end {rule : Link → Cell → Prop} {p q} {ss : List Cell} (h : Trail rule p ss q) :
    lastLink p ss = q := by
  induction ss generalizing p with
  | nil => exact h
  | cons s ss ih => exact ih h.2

theorem cycle_parity {ss : List Cell} {p q : Link} (h : Trail cycleAt p ss q) :
    totalParity ss = (decide (ss.length % 2 = 1) && parity p) := by
  induction ss generalizing p with
  | nil => simp [totalParity]
  | cons s ss ih =>
    have same := ((cycle_rule p s.link s.spoke).mp h.1).2
    have centre := h.1.1
    rw [totalParity, centre, ← same, ih h.2, ← same, List.length_cons]
    have r : ss.length % 2 = 0 ∨ ss.length % 2 = 1 := by omega
    rcases r with r | r
    · have hn : (ss.length+1)%2 = 1 := by omega
      simp [r, hn]
    · have hn : (ss.length+1)%2 ≠ 1 := by omega
      simp [r, hn]

theorem even_reconstruct {ss : List Cell} {p q : Link} (h : Trail cycleAt p ss q)
    (even : parity p = false) : realize p (linkWord ss) = ss := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨sp,eq⟩ := (cycle_rule p s.link s.spoke).mp h.1
    have e : parity s.link = false := eq ▸ even
    cases s with | mk l t =>
      simp only [linkWord, List.map_cons, realize, even_encode l e]
      rw [show realize l (List.map (fun s : Cell => decode s.link) ss) = ss from ih h.2 e]
      simp_all

theorem even_start {ss : List Cell} {p} (h : Trail cycleAt p ss (seam p))
    (odd : ss.length % 2 = 1) (even : totalParity ss = false) : parity p = false := by
  rw [cycle_parity h, decide_eq_true odd, Bool.true_and] at even
  exact even

private theorem balanced_end {ss : List Cell} {p q : Link} (h : Trail factorAt p ss q) :
    if ss.length % 2 = 0 then weight p = weight q else weight p + weight q = 4 := by
  induction ss generalizing p with
  | nil => exact congrArg weight h
  | cons s ss ih =>
    have step := factor_balance p s.link s.spoke h.1
    have rest := ih h.2
    by_cases ev : ss.length % 2 = 0
    · have hn : (ss.length+1)%2 ≠ 0 := by omega
      simp only [List.length_cons, ite_eq_right hn]
      rw [ite_eq_left ev] at rest
      omega
    · have hn : (ss.length+1)%2 = 0 := by omega
      simp only [List.length_cons, ite_eq_left hn]
      rw [ite_eq_right ev] at rest
      omega

theorem factor_start {ss : List Cell} {p} (h : Trail factorAt p ss (seam p))
    (odd : ss.length % 2 = 1) : weight p = 2 := by
  have r := balanced_end h
  have ne : ss.length % 2 ≠ 0 := by omega
  rw [ite_eq_right ne, seam_weight] at r
  omega

/-- A word of nonzero colours, with distinct adjacent colours and specified endpoints. -/
def ColourTrail (p : Letter) : List Letter → Letter → Prop
  | [], q => p = q
  | u :: w, q => u ≠ 0 ∧ p ≠ u ∧ ColourTrail u w q

theorem factor_colours {ss : List Cell} {p q : Link} (h : Trail factorAt p ss q)
    (wt : weight p = 2) :
    ColourTrail (decode p) (linkWord ss) (decode q) ∧ realize p (linkWord ss) = ss := by
  induction ss generalizing p with
  | nil => exact ⟨congrArg decode h, rfl⟩
  | cons s ss ih =>
    have balance := factor_balance p s.link s.spoke h.1
    have wq : weight s.link = 2 := by omega
    obtain ⟨diff,spoke⟩ := (factor_at_two p s.link s.spoke wt wq).mp h.1
    obtain ⟨colors,rec⟩ := ih h.2 wq
    obtain ⟨enc,nz⟩ := weight2_code _ wq
    have neq : decode p ≠ decode s.link := by
      intro eq
      exact diff ((weight2_code _ wt).1.symm.trans ((congrArg encode eq).trans enc))
    refine ⟨⟨nz,neq,colors⟩, ?_⟩
    cases s with | mk l t =>
      simp only [linkWord, List.map_cons, realize, enc]
      rw [show realize l (List.map (fun s : Cell => decode s.link) ss) = ss from rec]
      simp_all

theorem colours_factor {p q : Letter} {w : List Letter} (nz : p ≠ 0) (h : ColourTrail p w q) :
    Trail factorAt (encode p) (realize (encode p) w) (encode q) := by
  induction w generalizing p with
  | nil => exact congrArg encode h
  | cons u w ih =>
    obtain ⟨nu,diff,tail⟩ := h
    refine ⟨(factor_at_two _ _ _ (code_weight p nz) (code_weight u nu)).mpr ⟨?_,rfl⟩, ih nu tail⟩
    exact fun eq => diff (by simpa only [decode_encode] using congrArg decode eq)

end HomologicalSnark.FlowerCells
