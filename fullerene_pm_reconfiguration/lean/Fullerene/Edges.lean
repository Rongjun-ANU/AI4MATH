-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Incidence
import Fullerene.Global
namespace Fullerene
variable {p n : Nat} {u v w : Word} {x y z : Tile}

/-- On each edge a partial flip must use the original or the new value. -/
abbrev Pick (a c b : Bool) := c = a ∨ c = b
def Bits (a c b : Nat) := ∀ i, Pick (a.testBit i) (c.testBit i) (b.testBit i)
def TileMix (x z y : Tile) := Bits x.d z.d y.d ∧ Bits x.h z.h y.h

inductive Mix : Word → Word → Word → Prop where
  | empty : Mix [] [] []
  | cons {x z y a c b} : TileMix x z y → Mix a c b → Mix (x::a) (z::c) (y::b)

/-- At a vertex, a valid splice chooses both changed incidences together.
    Thus the chosen changed edges form a closed union of components. -/
theorem vertex_choice (a b c d e f g h i : Bool)
    (A : One a b c) (B : One d e f) (C : One g h i)
    (x : Pick a g d) (y : Pick b h e) (z : Pick c i f) :
    (g = a ∧ h = b ∧ i = c) ∨ (g = d ∧ h = e ∧ i = f) := by
  have opts (s t u : Bool) (h : One s t u) :
      (s = false ∧ t = false ∧ u = false) ∨
      (s = true ∧ t = true ∧ u = false) ∨
      (s = true ∧ t = false ∧ u = true) := by
    cases s <;> cases t <;> cases u <;> simp_all [One]
  rcases opts a b c A with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases opts d e f B with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases opts g h i C with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp_all [Pick]

theorem bit_sum (k a b : Nat) (ha : a < 2^k) (hb : b < 2^k) :
    ones k (a ^^^ b) = ((List.range k).map fun i =>
      if a.testBit i = b.testBit i then 0 else 1).sum := by
  induction k generalizing a b with
  | zero =>
    have a0 : a = 0 := by omega
    have b0 : b = 0 := by omega
    subst a b; rfl
  | succ k ih =>
    rw [ones, Nat.xor_div_two, List.range_succ_eq_map]
    rw [Nat.pow_succ] at ha hb
    rw [ih (a/2) (b/2) (by omega) (by omega)]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,Nat.testBit_succ]
    congr 1
    have t : (a ^^^ b)%2 = 1 ↔ ¬(a%2 = 1 ↔ b%2 = 1) := Nat.xor_mod_two_eq_one
    simp only [Nat.testBit_zero,decide_eq_decide]
    split <;> omega

def Fits (x : Tile) := x.d < 2^12 ∧ x.h < 2^12

theorem fits_word (hp : Width p) (h : PM p n u) : u.length = n+2 ∧ ∀ t ∈ u, Fits t := by
  have upper : 2^p ≤ 64 := by rcases hp with rfl|rfl <;> decide
  have help {k w} (hw : Pref p k w) : w.length = k+1 ∧ ∀ t ∈ w, Fits t := by
    induction hw with
    | top he =>
      have ha := (cap_spec hp he).1
      have hb := (cap_iff.mp he).1
      refine ⟨rfl,?_⟩
      intro t ht
      rw [List.mem_singleton] at ht
      subst t
      unfold Fits
      omega
    | add hw he ih =>
      have ha := (next_spec hp (hw.bound hp) he).1
      have hb := ((ring_iff hp (hw.bound hp)).mp he).2.1
      refine ⟨by simp [ih.1],?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · unfold Fits; omega
      · exact ih.2 _ ht
  obtain ⟨e,t,rfl,ht,he,_⟩ := h
  have a := help ht
  refine ⟨by simp [a.1],?_⟩
  intro g hg
  rcases List.mem_cons.mp hg with rfl|hg
  · have b := (cap_iff.mp he).1
    simp only [Fits,foot]; omega
  · exact a.2 _ hg

theorem bit_interval (a c b k : Nat) (ha : a < 2^k) (hc : c < 2^k) (hb : b < 2^k) :
    ones k (a ^^^ b) ≤ ones k (a ^^^ c) + ones k (c ^^^ b) ∧
    (ones k (a ^^^ c) + ones k (c ^^^ b) = ones k (a ^^^ b) ↔ Bits a c b) := by
  induction k generalizing a c b with
  | zero =>
    have a0 : a = 0 := by omega
    have b0 : b = 0 := by omega
    have c0 : c = 0 := by omega
    subst a b c
    simp [ones,Bits,Pick]
  | succ k ih =>
    rw [Nat.pow_succ] at ha hb hc
    have ⟨t,r⟩ := ih (a/2) (c/2) (b/2) (by omega) (by omega) (by omega)
    have ht : Bits a c b ↔ Pick (a.testBit 0) (c.testBit 0) (b.testBit 0) ∧
        Bits (a/2) (c/2) (b/2) := by
      constructor
      · intro h
        exact ⟨h 0,fun i => by simpa only [Nat.testBit_succ] using h (i+1)⟩
      · rintro ⟨h,g⟩ (_|i)
        · exact h
        · simpa only [Nat.testBit_succ] using g i
    have first (x y : Nat) : (x ^^^ y)%2 =
        (if x.testBit 0 = y.testBit 0 then 0 else 1) := by
      have r : (x ^^^ y)%2 = 1 ↔ ¬(x%2 = 1 ↔ y%2 = 1) := Nat.xor_mod_two_eq_one
      simp only [Nat.testBit_zero,decide_eq_decide]; split <;> omega
    rw [ht,← r]
    simp only [ones,Nat.xor_div_two,first,Pick]
    cases a.testBit 0 <;> cases b.testBit 0 <;> cases c.testBit 0 <;> simp <;> omega

theorem tile_interval (hx : Fits x) (hz : Fits z) (hy : Fits y) :
    cost x y ≤ cost x z + cost z y ∧
    (cost x z + cost z y = cost x y ↔ TileMix x z y) := by
  have ⟨a,b⟩ := bit_interval _ _ _ _ hx.1 hz.1 hy.1
  have ⟨c,d⟩ := bit_interval _ _ _ _ hx.2 hz.2 hy.2
  rw [TileMix,← b,← d]
  simp only [cost,pc]; omega

theorem word_interval (h : u.length = w.length) (g : u.length = v.length)
    (hu : ∀ i ∈ u, Fits i) (hw : ∀ i ∈ w, Fits i) (hv : ∀ i ∈ v, Fits i) :
    dist u v ≤ dist u w + dist w v ∧
    (dist u w + dist w v = dist u v ↔ Mix u w v) := by
  induction u generalizing w v with
  | nil =>
    have a : w = [] := List.length_eq_zero_iff.mp h.symm
    have b : v = [] := List.length_eq_zero_iff.mp g.symm
    subst w v
    exact ⟨by decide,fun _ => .empty,fun _ => rfl⟩
  | cons x u ih =>
    cases w <;> cases v <;> simp only [List.length_cons,List.length_nil] at h g <;>
      try omega
    rename_i z w y v
    simp only [List.forall_mem_cons] at hu hw hv
    have ⟨a,b⟩ := tile_interval hu.1 hw.1 hv.1
    have ⟨c,d⟩ := ih (by omega) (by omega) hu.2 hw.2 hv.2
    have e : Mix (x::u) (z::w) (y::v) ↔ TileMix x z y ∧ Mix u w v := by
      exact ⟨fun m => by cases m with | cons i j => exact ⟨i,j⟩,fun t => .cons t.1 t.2⟩
    rw [e,← b,← d]
    simp only [dist]; omega

/-- A cut definition of a single alternating cycle. A nonempty two-regular
    difference is connected iff its only closed edge choices are trivial. -/
def OneCycle (p n : Nat) (u v : Word) :=
  u ≠ v ∧ ∀ w, Perfect p n w → Mix u w v → w = u ∨ w = v

theorem cycle_iff (hp : Width p) (hu : PM p n u) (hv : PM p n v) :
    OneCycle p n u v ↔ Single (PM p n) u v := by
  have a := fits_word hp hu
  have b := fits_word hp hv
  have aux (w) (hw : PM p n w) : dist u w + dist w v = dist u v ↔ Mix u w v := by
    have c := fits_word hp hw
    exact (word_interval (a.1.trans c.1.symm) (a.1.trans b.1.symm) a.2 c.2 b.2).2
  simp only [OneCycle, Single,perfect_iff hp]
  exact and_congr_right fun _ => ⟨fun t x h hx => t x h ((aux _ h).mp hx),
    fun t x h hx => t x h ((aux _ h).mpr hx)⟩

end Fullerene
