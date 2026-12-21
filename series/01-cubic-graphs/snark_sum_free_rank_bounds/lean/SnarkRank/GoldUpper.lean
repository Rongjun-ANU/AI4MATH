import SnarkRank.GoldRank
/-! A four-coordinate projection per Goldberg block. A zero triple would
alternate the two parts of a bipartite state graph around an odd ring.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace Gold
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000

def locals : List (Nat × Nat) :=
 [(0,2975),(0,3559),(1,2415),(1,3815),(2,2491),(2,3997),(3,2747),
  (3,3437),(4,927),(4,1511),(4,4054),(5,367),(5,1767),(5,2910),
  (6,443),(6,1949),(6,3570),(7,699),(7,1389),(7,2426),(7,3826),(7,3932)]

theorem complete {p x} (h : cellOK p x) : (p,x) ∈ locals := by
  have b : p < 8 ∧ x < 4096 := by
    simp only [cellOK,decide_eq_true_eq] at h
    exact ⟨h.1,h.2.1⟩
  have t : (List.range 8).all (fun i => (List.range 4096).all
    (fun j => !cellOK i j || locals.contains (i,j))) := by decide +kernel
  have z := List.all_eq_true.mp (List.all_eq_true.mp t p (List.mem_range.mpr b.1))
    x (List.mem_range.mpr b.2)
  simpa [h] using z

def coord (x : Nat) : BitVec 4 :=
  (BitVec.ofNat 12 x).extractLsb' 8 3 ++ (BitVec.ofNat 12 x).extractLsb' 1 1

def part (a b c : Nat) : Bool :=
  [501,494,126,469,462,189,445,382,508,319,487,476,287,455,252,63,231,375,431].contains
    (a + 8*b + 64*c)
def aligned (p q r : Nat) := ((p ^^^ q ^^^ r) &&& 3) == 0

private theorem step {p q r x y z} (hx : cellOK p x) (hy : cellOK q y) (hz : cellOK r z)
    (h : coord x ^^^ coord y ^^^ coord z = 0) :
    aligned (x >>> 9) (y >>> 9) (z >>> 9) = true ∧
    (aligned p q r → part (x >>> 9) (y >>> 9) (z >>> 9) = !part p q r) := by
  have t : locals.all (fun a => locals.all fun b => locals.all fun c =>
    decide (coord a.2 ^^^ coord b.2 ^^^ coord c.2 = 0 →
      aligned (a.2 >>> 9) (b.2 >>> 9) (c.2 >>> 9) = true ∧
      (aligned a.1 b.1 c.1 → part (a.2 >>> 9) (b.2 >>> 9) (c.2 >>> 9) = !part a.1 b.1 c.1))) :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp t _ (complete hx)) _ (complete hy)) _ (complete hz)) h

def pack : (n : Nat) → List Nat → BitVec (4*n)
  | 0, _ => 0
  | _+1, [] => 0
  | n+1, x::xs => pack n xs ++ coord x

theorem additive (n : Nat) : (graph n).Linear (pack n) := by
  suffices ∀ k a b, a.length = k → b.length = k →
      pack k (plus a b) = pack k a ^^^ pack k b from fun a b ha hb => this n a b ha.1 hb.1
  intro k
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rintro (_|⟨x,a⟩) (_|⟨y,b⟩) ha hb <;> simp at ha hb
    change pack k (plus a b) ++ coord (x ^^^ y) = (pack k a ++ coord x) ^^^ (pack k b ++ coord y)
    rw [ih a b ha hb,BitVec.xor_append]
    simp only [coord,BitVec.ofNat_xor,BitVec.extractLsb'_xor]
    rw [BitVec.xor_append (w:=3) (v:=1)]

abbrev F := Chain (fun i j => cellOK i j)
private theorem transport (k : Nat) {a b c : List Nat} {p q r s t u}
    (la : a.length = k) (lb : b.length = k) (lc : c.length = k)
    (ha : F p a s) (hb : F q b t) (hc : F r c u)
    (h : pack k a ^^^ pack k b ^^^ pack k c = 0) :
    (0 < k → aligned s t u) ∧
    (aligned p q r → part s t u = (part p q r ^^ decide (k%2 = 1))) := by
  induction k generalizing a b c p q r with
  | zero =>
    simp only [List.length_eq_zero_iff] at la lb lc
    subst a b c
    change p = s at ha
    change q = t at hb
    change r = u at hc
    simp [ha,hb,hc]
  | succ k ih =>
    cases a with
    | nil => simp at la
    | cons x a =>
    cases b with
    | nil => simp at lb
    | cons y b =>
    cases c with
    | nil => simp at lc
    | cons z c =>
    simp only [pack] at h
    rw [BitVec.xor_append (w:=4*k) (v:=4),BitVec.xor_append (w:=4*k) (v:=4)] at h
    have he : (0 : BitVec (4*k+4)) = (0 : BitVec (4*k)) ++ (0 : BitVec 4) :=
      BitVec.zero_append_zero.symm
    replace h := h.trans he
    have low := congrArg (fun v : BitVec (4*k+4) => v.extractLsb' 0 4) h
    have high := congrArg (fun v : BitVec (4*k+4) => v.extractLsb' 4 (4*k)) h
    simp only [BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right] at low high
    obtain ⟨al,flip⟩ := step ha.1 hb.1 hc.1 low
    obtain ⟨next,eq⟩ := ih (by simpa using la : a.length = k) (by simpa using lb : b.length = k)
      (by simpa using lc : c.length = k) ha.2 hb.2 hc.2 high
    constructor
    · intro _
      by_cases hpos : 0 < k
      · exact next hpos
      have ek : k = 0 := by omega
      simp [ek] at la lb lc
      subst a b c
      simp only [F,Chain] at ha hb hc
      rwa [ha.2,hb.2,hc.2] at al
    · intro h0
      rw [eq al,flip h0]
      by_cases e : k%2 = 1
      · simp [e,show (k+1)%2 ≠ 1 by omega]
      · simp [e,show (k+1)%2 = 1 by omega]

theorem upper (odd : k%2 = 1) : (graph k).Admits (4*k) := by
  refine ⟨pack k,additive k,?_⟩
  rintro a b c ⟨la,p,ha⟩ ⟨lb,q,hb⟩ ⟨lc,r,hc⟩ h
  obtain ⟨al,eq⟩ := transport k la lb lc ha hb hc h
  have bad := eq (al (by omega))
  simp [odd] at bad

theorem growth (large : 3 ≤ k) (odd : k%2 = 1) :
    ∃ r, (graph k).HasRank r ∧ k ≤ r ∧ r ≤ 4*k := by
  suffices ∀ n, (graph k).Admits n → ∃ r, (graph k).HasRank r ∧ k ≤ r ∧ r ≤ n from
    this _ (upper odd)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    have lb := linear_lower large odd h
    by_cases lower : ∃ d, d < n ∧ (graph k).Admits d
    · obtain ⟨d,hd,ok⟩ := lower
      obtain ⟨r,rank,lr,hr⟩ := ih d hd ok
      exact ⟨r,rank,lr,by omega⟩
    · exact ⟨n,⟨by omega,h,fun d ok => Nat.le_of_not_gt fun lt =>
        lower ⟨d,lt,ok⟩⟩,lb,Nat.le_refl n⟩
end Gold
