-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Metric

namespace Fullerene

abbrev Width (p : Nat) := p = 5 ∨ p = 6

def masks (p : Nat) := List.range (2^p)

/-- Edge i goes to column i-1. A cyclic right shift lists its other endpoints. -/
def shift (p x : Nat) := x / 2 + (x % 2) * 2^(p-1)

/-- Select cap edges. Their starts and ends must be disjoint, and together
    they are exactly the columns with no vertical dimer. -/
def caps (p : Nat) : List Tile :=
  (masks p).filterMap fun h =>
    let b := shift p h
    if h &&& b == 0 then some ⟨h ||| b,h⟩ else none

/-- Every black vertex in a has a horizontal edge. Choose those going
    left. The rest go straight. Require distinct white neighbours.
    The union of the two images is exactly the next set of holes. -/
def next (p a : Nat) : List Tile :=
  (masks p).filterMap fun l =>
    let r := a ^^^ l
    let b := shift p l
    if (l &&& a == l) && (r &&& b == 0) then
      some ⟨r ||| b,l + 64*r⟩ else none

def foot (e : Tile) : Tile := ⟨0,e.h⟩
def idle (a : Nat) : Tile := ⟨a,64*a⟩
def node : Word → Nat
  | [] => 0
  | x::_ => x.d

/-- Words are stored bottom first. A prefix consists of a top cap
    and n consecutive rings, with the outgoing cut of each piece. -/
inductive Pref (p : Nat) : Nat → Word → Prop where
  | top {e} : e ∈ caps p → Pref p 0 [e]
  | add {n u e} : Pref p n u → e ∈ next p (node u) → Pref p (n+1) (e::u)

def PM (p n : Nat) (w : Word) :=
  ∃ e u, w = foot e :: u ∧ Pref p n u ∧ e ∈ caps p ∧ e.d = node u

def holes (w : Word) := pc (node w.tail)

def Sec (p n q : Nat) (w : Word) := PM p n w ∧ holes w = q

def states (p q : Nat) := (masks p).filter fun a => pc a == q
def ports (p q : Nat) := (caps p).filter fun e => pc e.d == q

def prefixes (p q : Nat) : Nat → List Word
  | 0 => (ports p q).map fun e => [e]
  | n+1 => (prefixes p q n).flatMap fun u => (next p (node u)).map (· :: u)

def words (p q n : Nat) :=
  (prefixes p q n).flatMap fun u =>
    ((caps p).filter fun e => e.d == node u).map fun e => foot e :: u

variable {p n q : Nat} {u v : Word} {e : Tile} {a : Nat}

theorem mem_states : a ∈ states p q ↔ a < 2^p ∧ pc a = q := by
  simp [states,masks]

theorem mem_ports : e ∈ ports p q ↔ e ∈ caps p ∧ pc e.d = q := by
  simp [ports]

def spec (p : Nat) : Bool :=
  (caps p).all (fun x => x.d < 2^p && 2*pc x.h == pc x.d) &&
  (masks p).all fun b =>
    (next p b).contains (idle b) && (next p b).all fun x =>
     x.d < 2^p && pc x.d == pc b && pc x.h == pc b

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem spec_ok (hp : Width p) : spec p = true := by
  rcases hp with rfl|rfl <;> decide +kernel

theorem cap_spec (hp : Width p) (h : e ∈ caps p) :
    e.d < 2^p ∧ 2*pc e.h = pc e.d := by
  have hh := (Bool.and_eq_true _ _).mp (spec_ok hp) |>.1
  simpa using List.all_eq_true.mp hh e h

theorem next_spec (hp : Width p) (ha : a < 2^p) (h : e ∈ next p a) :
    e.d < 2^p ∧ pc e.d = pc a ∧ pc e.h = pc a := by
  have hh := (Bool.and_eq_true _ _).mp (spec_ok hp) |>.2
  have t := List.all_eq_true.mp hh a (List.mem_range.mpr ha)
  have r := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp t).2 e h
  simpa [and_assoc] using r

instance : LawfulBEq Tile where
  eq_of_beq := by
    intro x y
    cases x; cases y
    simp [BEq.beq, instBEqTile.beq]
  rfl := by
    intro x
    cases x
    simp [BEq.beq, instBEqTile.beq]

theorem idle_mem (hp : Width p) (ha : a < 2^p) : idle a ∈ next p a := by
  have hh := (Bool.and_eq_true _ _).mp (spec_ok hp) |>.2
  have t := List.all_eq_true.mp hh a (List.mem_range.mpr ha)
  simpa using ((Bool.and_eq_true _ _).mp t).1

theorem Pref.bound (hp : Width p) (h : Pref p n u) : node u < 2^p := by
  induction h with
  | top hx => exact (cap_spec hp hx).1
  | add _ hx ih => exact (next_spec hp ih hx).1

theorem Pref.flux (hp : Width p) (h : Pref p n u) :
    ∀ e ∈ u, pc e.d = pc (node u) := by
  induction h with
  | top hx => simp [node]
  | add ht hx ih =>
    intro f hf
    rw [node,(next_spec hp (ht.bound hp) hx).2.1]
    rcases List.mem_cons.mp hf with rfl|hf
    · exact (next_spec hp (ht.bound hp) hx).2.1
    · exact ih f hf

theorem mem_prefixes (hp : Width p) :
    u ∈ prefixes p q n ↔ Pref p n u ∧ pc (node u) = q := by
  induction n generalizing u with
  | zero =>
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact ⟨.top (mem_ports.mp he).1,(mem_ports.mp he).2⟩
    · rintro ⟨hu,hq⟩
      cases hu with
      | top h => exact List.mem_map.mpr ⟨_,mem_ports.mpr ⟨h,hq⟩,rfl⟩
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      obtain ⟨hw,hq⟩ := ih.mp hw
      exact ⟨.add hw hx,((next_spec hp (hw.bound hp) hx).2.1).trans hq⟩
    · rintro ⟨hu,hq⟩
      cases hu with
      | add hw he =>
        have hh := (next_spec hp (hw.bound hp) he).2.1
        exact List.mem_flatMap.mpr ⟨_,ih.mpr ⟨hw,hh.symm.trans hq⟩,
          List.mem_map.mpr ⟨_,he,rfl⟩⟩

theorem mem_words (hp : Width p) :
    u ∈ words p q n ↔ Sec p n q u := by
  constructor
  · intro h
    obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨hc,hd⟩ := List.mem_filter.mp hx
    obtain ⟨hw,hq⟩ := (mem_prefixes hp).mp hw
    exact ⟨⟨x,w,rfl,hw,hc,eq_of_beq hd⟩,hq⟩
  · rintro ⟨⟨e,w,rfl,hw,hc,hd⟩,hq⟩
    exact List.mem_flatMap.mpr ⟨_,(mem_prefixes hp).mpr ⟨hw,hq⟩,
      List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨hc,beq_iff_eq.mpr hd⟩,rfl⟩⟩

theorem Pref.parity (hp : Width p) (h : Pref p n u) : pc (node u) % 2 = 0 := by
  induction h with
  | top he => rw [node,← (cap_spec hp he).2]; omega
  | add hw he ih => rw [node,(next_spec hp (hw.bound hp) he).2.1]; exact ih

theorem prefix_gap (hp : Width p) (x : Pref p n u) (y : Pref p n v)
    (hne : pc (node u) ≠ pc (node v)) : 4*n+3 ≤ dist u v := by
  have d (a b : Nat) := ones_le 12 a b
  have d' (a b : Nat) : pc b ≤ pc (a ^^^ b) + pc a := by
    rw [Nat.xor_comm]; exact d b a
  have hq := x.parity hp
  have hr := y.parity hp
  induction x generalizing v with
  | @top e he =>
    cases y with
    | @top f hf =>
      simp only [node] at *
      have m := (cap_spec hp he).2
      have t := (cap_spec hp hf).2
      have d1 := d e.d f.d
      have d2 := d' e.d f.d
      have d3 := d e.h f.h
      have d4 := d' e.h f.h
      simp only [dist,cost]
      unfold pc at *
      omega
  | @add n w e hw he ih =>
    cases y with
    | @add _ z f hz hf =>
      have ⟨_,e1,e2⟩ := next_spec hp (hw.bound hp) he
      have ⟨_,f1,f2⟩ := next_spec hp (hz.bound hp) hf
      simp only [node] at hne hq hr
      have lower := ih hz (by omega) (hw.parity hp) (hz.parity hp)
      have d1 := d e.d f.d
      have d2 := d' e.d f.d
      have d3 := d e.h f.h
      have d4 := d' e.h f.h
      rw [dist,cost]
      unfold pc at *
      omega

theorem crossing_gap (hp : Width p) (x : PM p n u) (y : PM p n v)
    (hne : holes u ≠ holes v) : 4*(n+1) ≤ dist u v := by
  obtain ⟨e,w,rfl,hw,he,ed⟩ := x
  obtain ⟨f,z,rfl,hz,hf,fd⟩ := y
  change pc (node w) ≠ pc (node z) at hne
  have low := prefix_gap hp hw hz hne
  have a := (cap_spec hp he).2
  have b := (cap_spec hp hf).2
  rw [ed] at a
  rw [fd] at b
  have ne : foot e ≠ foot f := by
    intro h
    have H := congrArg Tile.h h
    change e.h = f.h at H
    rw [H] at a
    omega
  have pos : cost (foot e) (foot f) ≠ 0 := fun h => ne (cost_zero.mp h)
  rw [dist]
  omega

theorem induced_walk {L : Nat} (hp : Width p) (hl : L < 8*(n+1))
    (h : Chain (Sec p n q) L u v) : Walk (PM p n) (Sec p n q) L u v := by
  apply h.walk
  intro a b c ha hb hc hd
  refine ⟨hc, ?_⟩
  by_cases hq : holes c = q
  · exact hq
  · have x := crossing_gap hp ha.1 hc (ha.2 ▸ Ne.symm hq)
    have y := crossing_gap hp hc hb.1 (hb.2 ▸ hq)
    omega

end Fullerene
