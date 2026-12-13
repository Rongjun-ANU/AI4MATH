import SnarkRank.Core

/-! The two labelled Petersen anchors, the link block, and the four-poles.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026.
Petersen edges are interleaved in the order in Section 3.1. -/
namespace SnarkRank.Bl
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

abbrev Port := BitVec 2
abbrev Cell := BitVec 12
abbrev Pole := BitVec 29

/-- At a vertex, even parity describes the binary cycle space.
When full is true, exclude degree zero. -/
def star (full a b c : Bool) : Bool :=
  !(a ^^ b ^^ c) && (!full || a || b || c)

/-- Bits 0..9 are the link-block edges. Bits 10,11 are its outgoing pair. -/
def block (full : Bool) (p : Port) (x : Cell) : Bool :=
  star full x[2] x[4] x[10] &&
  star full x[2] x[5] x[7] &&
  star full x[5] x[9] p[0] &&
  star full x[0] x[6] p[1] &&
  star full x[1] x[8] x[11] &&
  star full x[0] x[3] x[4] &&
  star full x[1] x[6] x[7] &&
  star full x[3] x[8] x[9]

/-- Bits 0..12 are the anchor, 13..22 the last link block, 23,24 the
R pair, 25,26 the L pair and 27,28 the M pair. 'second' selects (2,3)
instead of (7,9) as the second removed edge. -/
def anchor (second full : Bool) (x : Pole) : Bool :=
  star full x[1] x[10] x[25] &&
  star full x[2] x[4] x[26] &&
  star full x[2] x[6] (if second then x[23] else x[5]) &&
  star full x[7] x[9] (if second then x[24] else x[5]) &&
  star full x[7] x[10] x[12] &&
  star full x[0] x[1] x[8] &&
  star full x[3] x[4] x[11] &&
  star full x[0] x[6] (if second then x[5] else x[23]) &&
  star full x[3] x[8] x[9] &&
  star full x[11] x[12] (if second then x[5] else x[24])

def L (x : Pole) : Port := x.extractLsb' 25 2
def M (x : Pole) : Port := x.extractLsb' 27 2
def lastB (x : Pole) : Cell := x.extractLsb' 13 12
def out (x : Cell) : Port := x.extractLsb' 10 2
def valid (s full : Bool) (x : Pole) : Bool := anchor s full x && block full (M x) (lastB x)
def localModel (s : Bool) : Model Pole :=
  ⟨(· ^^^ ·), fun x => valid s false x, fun x => valid s true x⟩

theorem L_xor (x y) : L (x ^^^ y) = L x ^^^ L y := by exact BitVec.extractLsb'_xor
theorem M_xor (x y) : M (x ^^^ y) = M x ^^^ M y := by exact BitVec.extractLsb'_xor
theorem out_xor (x y) : out (x ^^^ y) = out x ^^^ out y := by exact BitVec.extractLsb'_xor
theorem last_xor (x y) : lastB (x ^^^ y) = lastB x ^^^ lastB y := by exact BitVec.extractLsb'_xor

private theorem weakStar {a b c} (h : star true a b c) : star false a b c := by
  simp [star] at *
  exact h.1

private theorem sumStar {a b c d e f} (h : star false a b c) (k : star false d e f) :
    star false (a ^^ d) (b ^^ e) (c ^^ f) := by
  decide +revert

theorem blockWeak (p x) (h : block true p x) : block false p x := by
  simp only [block,Bool.and_eq_true] at *
  exact ⟨⟨⟨⟨⟨⟨⟨weakStar h.1.1.1.1.1.1.1,weakStar h.1.1.1.1.1.1.2⟩,weakStar h.1.1.1.1.1.2⟩,weakStar h.1.1.1.1.2⟩,weakStar h.1.1.1.2⟩,weakStar h.1.1.2⟩,weakStar h.1.2⟩,weakStar h.2⟩

theorem blockClosed (p q x y) (h : block false p x) (k : block false q y) :
    block false (p ^^^ q) (x ^^^ y) := by
  simp only [block,Bool.and_eq_true,BitVec.getElem_xor] at *
  exact ⟨⟨⟨⟨⟨⟨⟨sumStar h.1.1.1.1.1.1.1 k.1.1.1.1.1.1.1,sumStar h.1.1.1.1.1.1.2 k.1.1.1.1.1.1.2⟩,sumStar h.1.1.1.1.1.2 k.1.1.1.1.1.2⟩,sumStar h.1.1.1.1.2 k.1.1.1.1.2⟩,sumStar h.1.1.1.2 k.1.1.1.2⟩,sumStar h.1.1.2 k.1.1.2⟩,sumStar h.1.2 k.1.2⟩,sumStar h.2 k.2⟩

theorem regular (s) : (localModel s).Regular := by
  constructor
  · change ∀ x, valid s true x → valid s false x
    intro x h
    simp only [valid,Bool.and_eq_true] at *
    refine ⟨?_,blockWeak _ _ h.2⟩
    have hx := h.1
    simp only [anchor,Bool.and_eq_true] at hx ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨weakStar hx.1.1.1.1.1.1.1.1.1,weakStar hx.1.1.1.1.1.1.1.1.2⟩,weakStar hx.1.1.1.1.1.1.1.2⟩,weakStar hx.1.1.1.1.1.1.2⟩,weakStar hx.1.1.1.1.1.2⟩,weakStar hx.1.1.1.1.2⟩,weakStar hx.1.1.1.2⟩,weakStar hx.1.1.2⟩,weakStar hx.1.2⟩,weakStar hx.2⟩
  · change ∀ x y, valid s false x → valid s false y → valid s false (x ^^^ y)
    intro x y h k
    simp only [valid,Bool.and_eq_true,M_xor,last_xor] at *
    refine ⟨?_,blockClosed _ _ _ _ h.2 k.2⟩
    have hx := h.1
    have hy := k.1
    cases s <;> simp only [anchor,Bool.and_eq_true,BitVec.getElem_xor,
      Bool.false_eq_true,ite_false,ite_true] at hx hy ⊢ <;> exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨sumStar hx.1.1.1.1.1.1.1.1.1 hy.1.1.1.1.1.1.1.1.1,sumStar hx.1.1.1.1.1.1.1.1.2 hy.1.1.1.1.1.1.1.1.2⟩,sumStar hx.1.1.1.1.1.1.1.2 hy.1.1.1.1.1.1.1.2⟩,sumStar hx.1.1.1.1.1.1.2 hy.1.1.1.1.1.1.2⟩,sumStar hx.1.1.1.1.1.2 hy.1.1.1.1.1.2⟩,sumStar hx.1.1.1.1.2 hy.1.1.1.1.2⟩,sumStar hx.1.1.1.2 hy.1.1.1.2⟩,sumStar hx.1.1.2 hy.1.1.2⟩,sumStar hx.1.2 hy.1.2⟩,sumStar hx.2 hy.2⟩

/-- rho=(0 2)(3 4)(5 7) exchanges the ordered pairs.
The induced permutation of internal edge indices is [8,6,5,3,9,2,1,7,0,4]. -/
def permBits (p : Port) (x : Cell) :=
  [x[8],x[6],x[5],x[3],x[9],x[2],x[1],x[7],x[0],x[4],p[0],p[1]]
def reflect (p : Port) (x : Cell) : Cell :=
  (BitVec.ofBoolListLE (permBits p x)).cast rfl

theorem reflectBit (p x i) :
    (reflect p x).getLsbD i = (permBits p x).getD i false := by
  change (BitVec.ofBoolListLE (permBits p x)).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE]

private theorem rot {b a c d} (h : star b a c d) : star b c a d := by decide +revert

theorem reflect_ok (b p x) (h : block b p x) :
    block b (out x) (reflect p x) ∧ out (reflect p x) = p := by
  have he : out (reflect p x) = p := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl|rfl <;> simp only [out,BitVec.getLsbD_extractLsb',reflectBit] <;> rfl
  refine ⟨?_,he⟩
  simp only [block,Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨a,c⟩,d⟩,e⟩,f⟩,g⟩,k⟩,l⟩ := h
  simp only [← BitVec.getLsbD_eq_getElem,reflectBit,out,BitVec.getLsbD_extractLsb']
  exact ⟨⟨⟨⟨⟨⟨⟨d,rot c⟩,a⟩,rot f⟩,rot e⟩,rot l⟩,rot k⟩,rot g⟩

theorem reflect_xor (p q x y) :
    reflect (p ^^^ q) (x ^^^ y) = reflect p x ^^^ reflect q y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor,reflectBit,reflectBit,reflectBit]
  simp only [permBits,BitVec.getElem_xor]
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  cases i with | zero => rfl | succ i =>
  omega
end SnarkRank.Bl
