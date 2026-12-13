import SnarkRank.Core
import SnarkRank.GoldWalk
/-! Section 4. Realize the walk in the labelled cycle space.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace Gold
open SnarkRank
set_option maxHeartbeats 1500000

def even (p c : Nat) : Prop :=
  p < 8 ∧ c < 4096 ∧
  bit c 0 ^^^ bit p 2 ^^^ bit c 11 = 0 ∧
  bit c 0 ^^^ bit c 4 ^^^ bit c 6 = 0 ∧
  bit c 1 ^^^ bit c 2 ^^^ bit p 1 = 0 ∧
  bit c 1 ^^^ bit c 3 ^^^ bit c 10 = 0 ∧
  bit c 2 ^^^ bit c 4 ^^^ bit c 5 = 0 ∧
  bit c 3 ^^^ bit c 6 ^^^ bit c 7 = 0 ∧
  bit c 7 ^^^ bit c 8 ^^^ bit p 0 = 0 ∧
  bit c 5 ^^^ bit c 8 ^^^ bit c 9 = 0

private theorem triple {a b c i j k : Nat} (h : bit a i + bit b j + bit c k = 2) :
    bit a i ^^^ bit b j ^^^ bit c k = 0 := by
  have bd (x y) : bit x y = 0 ∨ bit x y = 1 := by simp [bit]; omega
  rcases bd a i with e|e <;> rcases bd b j with f|f <;> rcases bd c k with g|g <;>
    rw [e,f,g] at h ⊢ <;> first | rfl | omega

theorem even_of_factor {p x} (h : cellOK p x) : even p x := by
  simp only [cellOK, decide_eq_true_eq] at h
  obtain ⟨a,b,h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  exact ⟨a,b,triple h0,triple h1,triple h2,triple h3,triple h4,triple h5,triple h6,triple h7⟩

private theorem triple_add {a b c d e f : Nat} (x : a ^^^ b ^^^ c = 0)
    (y : d ^^^ e ^^^ f = 0) : (a ^^^ d) ^^^ (b ^^^ e) ^^^ (c ^^^ f) = 0 := by
  rw [show (a ^^^ d) ^^^ (b ^^^ e) ^^^ (c ^^^ f) =
    (a ^^^ b ^^^ c) ^^^ (d ^^^ e ^^^ f) by ac_rfl,x,y]
  rfl

theorem even_add {p q x y} (h : even p x) (g : even q y) : even (p ^^^ q) (x ^^^ y) := by
  obtain ⟨a,b,h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  obtain ⟨u,v,g0,g1,g2,g3,g4,g5,g6,g7⟩ := g
  have bx (s t j) : bit (s ^^^ t) j = bit s j ^^^ bit t j := by
    simp only [bit,Nat.shiftRight_xor_distrib,Nat.and_xor_distrib_right]
  simp only [even,bx]
  exact ⟨Nat.xor_lt_two_pow (n:=3) a u,Nat.xor_lt_two_pow (n:=12) b v,
    triple_add h0 g0,triple_add h1 g1,triple_add h2 g2,triple_add h3 g3,
    triple_add h4 g4,triple_add h5 g5,triple_add h6 g6,triple_add h7 g7⟩

def Chain (R : Nat → Nat → Prop) (p : Nat) : List Nat → Nat → Prop
  | [], t => p = t
  | x :: xs, t => R p x ∧ Chain R (x >>> 9) xs t

def edges (k : Nat) (R : Nat → Nat → Prop) (xs : List Nat) :=
  xs.length = k ∧ ∃ p, Chain R p xs p

def plus := List.zipWith (fun x y : Nat => x ^^^ y)

def graph (k : Nat) : SnarkRank.Model (List Nat) :=
  ⟨plus,edges k even,edges k fun p x => cellOK p x⟩

theorem regular (k : Nat) : (graph k).Regular := by
  constructor
  · rintro xs ⟨len,p,h⟩
    refine ⟨len,p,?_⟩
    clear len
    -- Free the ending seam for induction.
    suffices ∀ (v : List Nat) a b, Chain (fun i j => cellOK i j) a v b → Chain even a v b from
      this _ _ _ h
    intro v
    induction v with
    | nil => exact fun _ _ h => h
    | cons x v ih => exact fun _ _ h => ⟨even_of_factor h.1,ih _ _ h.2⟩
  · rintro xs ys ⟨lx,p,h⟩ ⟨ly,q,g⟩
    refine ⟨by simp [graph,plus,lx,ly],p ^^^ q,?_⟩
    suffices ∀ (a b : List Nat) u v s t, a.length = b.length →
        Chain even u a s → Chain even v b t → Chain even (u ^^^ v) (plus a b) (s ^^^ t) from
      this _ _ _ _ _ _ (lx.trans ly.symm) h g
    intro a
    induction a with
    | nil => intro b u v s t l m n; cases b <;> simp_all [Chain,plus]
    | cons z zs ih =>
      intro b u v s t l m n
      cases b with
      | nil => simp at l
      | cons w ws =>
        simp only [Chain,plus,List.zipWith_cons_cons,Nat.shiftRight_xor_distrib]
        exact ⟨even_add m.1 n.1,ih ws _ _ _ _ (by simpa using l) m.2 n.2⟩

def mark (b : Bool) : Nat := if b then 430 else 0

theorem realize {s e w} (t : Walk s w e) :
    ∃ a b c : List Nat, a.length = w.length ∧ b.length = w.length ∧ c.length = w.length ∧
      Chain (fun p x => cellOK p x) s.1 a e.1 ∧
      Chain (fun p x => cellOK p x) s.2.1 b e.2.1 ∧
      Chain (fun p x => cellOK p x) s.2.2 c e.2.2 ∧
      plus (plus a b) c = w.map mark := by
  induction t with
  | nil => exact ⟨[],[],[],rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | @cons s e d w x y z hx hy hz hxor _ ih =>
    obtain ⟨a,b,c,la,lb,lc,ha,hb,hc,eq⟩ := ih
    refine ⟨x::a,y::b,z::c,by simp [la],by simp [lb],by simp [lc],
      ⟨hx,ha⟩,⟨hy,hb⟩,⟨hz,hc⟩,?_⟩
    change (x ^^^ y ^^^ z) :: plus (plus a b) c = mark d :: w.map mark
    rw [eq,hxor]; rfl

def letters (x : BitVec k) := List.ofFn fun i : Fin k => x.getLsbD i.val
def six (x : BitVec k) := (letters x).map mark

theorem six_cycles (x : BitVec k) : (graph k).cycle (six x) := by
  refine ⟨by simp [six,letters],0,?_⟩
  unfold six
  induction letters x with
  | nil => rfl
  | cons b w ih =>
    cases b <;> exact ⟨by unfold even mark bit; decide,ih⟩

theorem six_add (x y : BitVec k) : six (x ^^^ y) = plus (six x) (six y) := by
  apply List.ext_getElem
  · simp [six,letters,plus]
  · intro i h h'
    simp only [six,letters,plus,List.getElem_zipWith,List.getElem_map,List.getElem_ofFn,
      BitVec.getLsbD_xor]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem six_injective (x y : BitVec k) (e : six x = six y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (fun w : List Nat => w[i]?) e
  simp [six,letters,hi] at h
  cases a : x.getLsbD i <;> cases b : y.getLsbD i <;> simp_all [mark]

theorem saturation (large : 3 ≤ k) (odd : k%2 = 1) (x : BitVec k) (nx : x ≠ 0) :
    (graph k).Forbidden (six x) := by
  have hl : (letters x).length = k := by simp [letters]
  have one : true ∈ letters x := by
    apply Classical.byContradiction
    intro h
    apply nx
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hh : x.getLsbD i ≠ true := fun e => h (List.mem_ofFn.mpr ⟨⟨i,hi⟩,e⟩)
    simpa using hh
  obtain ⟨s,hs⟩ := goldWalk (letters x) (by omega) (by omega) one
  obtain ⟨a,b,c,la,lb,lc,ha,hb,hc,eq⟩ := realize hs
  exact ⟨a,b,c,⟨la.trans hl,s.1,ha⟩,⟨lb.trans hl,s.2.1,hb⟩,⟨lc.trans hl,s.2.2,hc⟩,eq⟩

theorem linear_lower (large : 3 ≤ k) (odd : k%2 = 1) (ok : (graph k).Admits r) :
    k ≤ r :=
  (graph k).saturated (regular k) six six_cycles six_add (saturation large odd) ok
end Gold
