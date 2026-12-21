import Tait.Nanotube

namespace Tait.Nanotube.Connectivity
open Tait.Nanotube

/-- A bit for each physical edge in a fixed order. The leading 1 keeps the
length, so two encodings agree exactly when all edge membership bits agree. -/
def bits : List Bool → Nat
  | [] => 1
  | b :: bs => 2 * bits bs + b.toNat

theorem bits_pos (bs : List Bool) : 0 < bits bs := by
  induction bs <;> simp [bits] at * <;> omega

theorem bits_injective (a b : List Bool) (h : bits a = bits b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => have := bits_pos ys; simp only [bits] at h; omega
  | cons x xs ih =>
    cases b with
    | nil => have := bits_pos xs; simp only [bits] at h; omega
    | cons y ys =>
      cases x <;> cases y <;> simp only [bits, Bool.toNat_true, Bool.toNat_false] at h
      all_goals first | omega | congr 1; exact ih _ (by omega)

structure Marks where
  red : Nat
  green : Nat
  blue : Nat
  deriving DecidableEq

def maskOf (c : Color) (s : Word) := bits (s.map fun a => decide (a = c))
def marksOf (s : Word) : Marks := ⟨maskOf .red s, maskOf .green s, maskOf .blue s⟩
def Marks.atColor (m : Marks) : Color → Nat
  | .red => m.red | .green => m.green | .blue => m.blue

theorem marked_edges (a b : Word) (c : Color)
    (h : (marksOf a).atColor c = (marksOf b).atColor c) :
    a.map (fun x => decide (x = c)) = b.map (fun x => decide (x = c)) := by
  apply bits_injective
  cases c <;> exact h

structure Tile where
  upper : Word
  seed : Color
  offset : Residue
  edgeColors : Word
  marks : Marks
  deriving DecidableEq

abbrev Code := List Tile

def tile (upper : Word) (seed : Color) (offset : Residue) (edges : Word) : Tile :=
  ⟨upper, seed, offset, edges, marksOf edges⟩

def edgesFrom : Word → Color → Word
  | [], _ => []
  | s :: ss, i => match third s i with
    | none => []
    | some j => j :: edgesFrom ss j

def weave : Word → Word → Word
  | a :: as, b :: bs => a :: b :: weave as bs
  | _, _ => []

def poleTiles (north : Bool) (v : Word) : List Tile :=
  colors.filterMap fun seed => do
    let (last, r) ← polePath north v seed
    if last = seed then some (tile v seed r (v ++ edgesFrom v seed)) else none

def beltTiles (forward : Bool) (v : Word) : List Tile :=
  colors.flatMap fun seed =>
    let low := rotate (orient forward v)
    (beltPaths forward low seed).filterMap fun t =>
      if t.last = seed then
        let u := orient forward t.upper
        some (tile u seed t.residue (u ++ v ++ edgesFrom (weave t.upper low) seed))
      else none

theorem poleTiles_offsets (north : Bool) (v : Word) :
    (poleTiles north v).map Tile.offset = poleOffsets north v := by
  simp only [poleTiles, poleOffsets, List.map_filterMap]
  congr 1
  funext seed
  cases hx : polePath north v seed with
  | none => simp
  | some p => obtain ⟨last, r⟩ := p; by_cases h : last = seed <;> simp [h, tile]

def moveOf (p : Tile) : Move := ⟨p.upper,p.offset⟩

theorem beltTiles_moves (forward : Bool) (v : Word) :
    (beltTiles forward v).map moveOf = predecessors forward v := by
  simp only [beltTiles, predecessors, List.map_flatMap]
  congr 1
  funext seed
  rw [List.map_filterMap]
  congr 1
  funext t
  by_cases h : t.last = seed <;> simp [h, moveOf, tile]

theorem tile_belt (f : Bool) (v : Word) (p : Tile) (hp : p ∈ beltTiles f v) :
    BeltFilling f p.upper v p.offset := by
  apply (predecessors_spec f v (moveOf p)).mp
  rw [← beltTiles_moves]
  exact List.mem_map.mpr ⟨p,hp,rfl⟩

def codes : Nat → Word → List Code
  | 0, v => (poleTiles true v).map fun p => [p]
  | L+1, v => (beltTiles (L % 2 == 0) v).flatMap fun p =>
    (codes L p.upper).map fun xs => p :: xs

def residue : Code → Residue
  | [] => 0
  | p :: xs => residue xs + p.offset

def Valid (L : Nat) (v : Word) (r : Residue) (xs : Code) : Prop :=
  xs ∈ codes L v ∧ residue xs = r

theorem valid_cons {L : Nat} {v : Word} {r : Residue} {p : Tile} {xs : Code} :
    Valid (L+1) v r (p::xs) ↔
      p ∈ beltTiles (L%2==0) v ∧ xs ∈ codes L p.upper ∧ residue xs + p.offset = r := by
  simp [Valid, codes, residue, List.mem_flatMap, and_assoc]

theorem valid_cons_make {L : Nat} {v : Word} {r : Residue} {p : Tile} {xs : Code}
    (hp : p ∈ beltTiles (L%2==0) v) (h : Valid L p.upper r xs) :
    Valid (L+1) v (r+p.offset) (p::xs) :=
  valid_cons.mpr ⟨hp, h.1, congrArg (· + p.offset) h.2⟩

theorem valid_iff_filling (w L : Nat) (v : Word) (hv : v.length = w) (r : Residue) :
    (∃ xs, Valid L v r xs) ↔ CapFilling w L v r := by
  induction L generalizing v r with
  | zero =>
    constructor
    · rintro ⟨xs, hx, hxR⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      apply CapFilling.pole hv
      apply (poleOffsets_spec _ _ _).mp
      rw [← poleTiles_offsets]
      refine List.mem_map.mpr ⟨p,hp,?_⟩
      simpa [residue] using hxR
    · intro h
      cases h with
      | pole _ h =>
        have h' := (poleOffsets_spec _ _ _).mpr h
        rw [← poleTiles_offsets] at h'
        obtain ⟨p,hp,hr⟩ := List.mem_map.mp h'
        exact ⟨[p], List.mem_map.mpr ⟨p,hp,rfl⟩, by simpa [residue] using hr⟩
  | succ L ih =>
    constructor
    · rintro ⟨xs,hx,hr⟩
      obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp hx
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp ht
      have strip := tile_belt _ _ _ hp
      have north := (ih _ (strip.length_eq.trans hv) (residue ys)).mp ⟨ys,hy,rfl⟩
      exact hr ▸ CapFilling.belt north strip
    · intro h
      cases h with
      | @belt _ u _ a d north strip =>
        obtain ⟨ys,hy⟩ := (ih _ north.width _).mpr north
        have hMoves := (predecessors_spec _ _ ⟨u,d⟩).mpr strip
        rw [← beltTiles_moves] at hMoves
        obtain ⟨p,hTile,hm⟩ := List.mem_map.mp hMoves
        have hu := congrArg Move.upper hm
        have hd := congrArg Move.offset hm
        change p.upper = u at hu
        change p.offset = d at hd
        subst u d
        exact ⟨p::ys, valid_cons_make hTile hy⟩

def agree (c : Color) : Code → Code → Bool
  | [], [] => true
  | p :: xs, q :: ys => (p.marks.atColor c == q.marks.atColor c) && agree c xs ys
  | _, _ => false

theorem agree_refl (c : Color) (xs : Code) : agree c xs xs = true := by
  induction xs <;> simp_all [agree]

/-- Fix one of the three matchings. On a proper cubic graph this reverses a
union of components of the complementary two-colour cycles. -/
def swap (a b : Code) : Bool := colors.any fun c => agree c a b

inductive Path {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl (x : α) : Path R x x
  | edge {x y} (e : R x y) : Path R x y
  | symm {x y} (p : Path R x y) : Path R y x
  | trans {x y z} (p : Path R x y) (q : Path R y z) : Path R x z

def Joined (D : Code → Prop) :=
  Path (fun a b => D a ∧ D b ∧ swap a b = true)

theorem prepend_path {D E : Code → Prop} {a b : Code} (p : Tile)
    (incl : ∀ x, D x → E (p::x)) (path : Joined D a b) : Joined E (p::a) (p::b) := by
  induction path with
  | refl => exact .refl _
  | edge h =>
    obtain ⟨ha,hb,hc⟩ := h
    obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hc
    exact .edge ⟨incl _ ha, incl _ hb, List.any_eq_true.mpr
      ⟨c, mem_colors _, by simpa [agree] using hc⟩⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

/-! This finite breadth-first search only adds neighbours of a reached
vertex. The correctness argument accepts any binary relation on the list. -/
def visit {α : Type} (edge : α → α → Bool) : Nat → List α → List α → Bool
  | 0, _, left => left.isEmpty
  | _+1, [], left => left.isEmpty
  | fuel+1, x::pending, left =>
    visit edge fuel ((left.filter (edge x)) ++ pending) (left.filter fun y => !(edge x y))

def connects {α : Type} (edge : α → α → Bool) : List α → Bool
  | [] => true
  | x::xs => visit edge (xs.length+1) [x] xs

private theorem visit_sound {α : Type} (edge : α → α → Bool) (P : α → Prop)
    (D : α → Prop) (next : ∀ x y, P x → D y → edge x y = true → P y) :
    ∀ n todo left, (∀ z ∈ todo, P z) → (∀ z ∈ left, D z) →
      visit edge n todo left = true → ∀ z ∈ left, P z := by
  intro n
  induction n with
  | zero =>
    intro todo left _ _ h
    have : left = [] := List.isEmpty_iff.mp h
    simp [this]
  | succ n ih =>
    intro todo left htodo hleft h
    cases todo with
    | nil =>
      have : left = [] := List.isEmpty_iff.mp h
      simp [this]
    | cons x xs =>
      have px := htodo x (by simp)
      have hnew : ∀ z ∈ (left.filter (edge x) ++ xs), P z := by
        intro z hz
        rcases List.mem_append.mp hz with h | h
        · obtain ⟨hz,he⟩ := List.mem_filter.mp h
          exact next x z px (hleft z hz) he
        · exact htodo z (by simp [h])
      have rem := ih _ _ hnew (fun z hz => hleft z (List.mem_filter.mp hz).1) h
      intro z hz
      cases he : edge x z with
      | false => exact rem z (List.mem_filter.mpr ⟨hz, by simp [he]⟩)
      | true => exact next x z px (hleft z hz) he

theorem connects_sound {α : Type} (edge : α → α → Bool) (xs : List α)
    (h : connects edge xs = true) {β : Type} (R : β → β → Prop) (f : α → β)
    (one : ∀ x ∈ xs, ∀ y ∈ xs, edge x y = true → Path R (f x) (f y)) :
    ∀ x ∈ xs, ∀ y ∈ xs, Path R (f x) (f y) := by
  cases xs with
  | nil => simp
  | cons q qs =>
    let P (z : α) := z ∈ q::qs ∧ Path R (f q) (f z)
    have hroot : P q := ⟨by simp, .refl _⟩
    have step : ∀ x y, P x → y ∈ q::qs → edge x y = true → P y :=
      fun x y hx hy he => ⟨hy, .trans hx.2 (one x hx.1 y hy he)⟩
    have all := visit_sound edge P (· ∈ q::qs) step _ [q] qs
      (by simpa using hroot) (by intro z hz; simp [hz]) h
    have reach : ∀ z ∈ q::qs, P z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hroot
      · exact all z hz
    exact fun x hx y hy => .trans (.symm (reach x hx).2) (reach y hy).2

def four : List Residue := [0,1,2,3]
@[simp] theorem mem_four : ∀ r : Residue, r ∈ four := by
  intro r
  rcases r with ⟨n,hn⟩
  match n with
  | 0 | 1 | 2 | 3 => simp [four]
  | n+4 => omega

def coreProperty (w L : Nat) (accept : Word → Bool) : Prop :=
  ∀ v, v.length = w → accept v = true → ∀ r a b,
    Valid L v r a → Valid L v r b → Joined (Valid L v r) a b

def baseCheck (w L : Nat) (accept : Word → Bool) : Bool :=
  (words w).all fun v => !(accept v) || four.all fun r =>
    connects swap ((codes L v).filter fun xs => decide (residue xs = r))

theorem baseCheck_sound {w L : Nat} {accept : Word → Bool}
    (h : baseCheck w L accept = true) : coreProperty w L accept := by
  intro v hv hadm r a b ha hb
  have hvv := List.all_eq_true.mp h v ((mem_words _ _).mpr hv)
  simp only [hadm, Bool.not_true, Bool.false_or] at hvv
  have test := List.all_eq_true.mp hvv r (mem_four _)
  let vs := (codes L v).filter fun xs => decide (residue xs = r)
  have mem (xs : Code) : xs ∈ vs ↔ Valid L v r xs := by simp [vs, Valid]
  exact connects_sound swap vs test (fun a b => Valid L v r a ∧ Valid L v r b ∧ swap a b = true)
    id (fun x hx y hy he => .edge ⟨(mem _).mp hx, (mem _).mp hy, he⟩)
    _ ((mem _).mpr ha) _ ((mem _).mpr hb)

/-- An active last belt has a compatible cap at the required residue. -/
def live (prev : CapState) (v : Word) (r : Residue) : List Tile :=
  (beltTiles prev.forward v).filter fun p => (prev.table.get p.upper).has (r-p.offset)

/-- The two alternate predecessors have the same top cut, the same total
residue and a matching color on all edges of both belts. The shorter cap is
required to realize its specified residue on that actual top cut. -/
def blockEdge (short : CapState) (r : Residue) (p q : Tile) : Bool :=
  (beltTiles short.forward p.upper).any fun a =>
    (beltTiles short.forward q.upper).any fun b =>
      decide (a.upper = b.upper) && decide (a.offset+p.offset = b.offset+q.offset) &&
      (short.table.get a.upper).has (r-p.offset-a.offset) && swap [p,a] [q,b]

def blockCheck (w : Nat) (short prev : CapState) (accept : Word → Bool) : Bool :=
  (words w).all fun v => !(accept v) || four.all fun r =>
    connects (blockEdge short r) (live prev v r)

def sectorCheck (w : Nat) (f : Bool) (accept : Word → Bool) : Bool :=
  (words w).all fun v => !(accept v) || (beltTiles f v).all fun p => accept p.upper

theorem sectorCheck_sound {w : Nat} {f : Bool} {accept : Word → Bool}
    (test : sectorCheck w f accept = true) {v : Word} (width : v.length = w)
    (hv : accept v = true) {p : Tile} (hp : p ∈ beltTiles f v) : accept p.upper = true := by
  have hh := List.all_eq_true.mp test v ((mem_words _ _).mpr width)
  simp only [hv, Bool.not_true, Bool.false_or] at hh
  exact List.all_eq_true.mp hh _ hp

private theorem residue_sub : ∀ r d : Residue, r-d+d=r := by decide
private theorem residue_cancel : ∀ a d : Residue, a+d-d=a := by decide
private theorem residue_cancel_right : ∀ a b d : Residue, a+d=b+d → a=b := by decide
private theorem residue_glue : ∀ r p a q b : Residue, a+p=b+q → (r-p-a+b)+q=r := by decide

theorem live_iff_exists (w L : Nat) (v : Word) (width : v.length=w) (r : Residue) (p : Tile) :
    p ∈ live (state w L) v r ↔ ∃ xs, Valid (L+1) v r (p::xs) := by
  simp only [live, List.mem_filter, state_forward]
  constructor
  · rintro ⟨hp,hs⟩
    have hu := (tile_belt _ _ _ hp).length_eq.trans width
    have hc := (state_spec _ _ _ _ hu).mp hs
    obtain ⟨xs,hx⟩ := (valid_iff_filling _ _ _ hu _).mpr hc
    exact ⟨xs, residue_sub r p.offset ▸ valid_cons_make hp hx⟩
  · rintro ⟨xs,hx⟩
    obtain ⟨hp,hm,hr⟩ := valid_cons.mp hx
    refine ⟨hp,?_⟩
    have hu := (tile_belt _ _ _ hp).length_eq.trans width
    apply (state_spec _ _ _ _ hu).mpr
    apply (valid_iff_filling _ _ _ hu _).mp
    refine ⟨xs,hm,?_⟩
    rw [← hr,residue_cancel]

theorem agree_common_tail {p q a b : Tile} {xs : Code}
    (h : swap [p,a] [q,b] = true) : swap (p::a::xs) (q::b::xs) = true := by
  obtain ⟨c,hc,hm⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨c,hc,?_⟩
  simpa [agree, agree_refl] using hm

private theorem same_tile {w L : Nat} {accept : Word → Bool} (ih : coreProperty w L accept)
    (sector : sectorCheck w (L%2==0) accept = true) {v : Word} (width : v.length=w)
    (hadm : accept v = true) {r : Residue} {p : Tile} {x y : Code}
    (hx : Valid (L+1) v r (p::x)) (hy : Valid (L+1) v r (p::y)) :
    Joined (Valid (L+1) v r) (p::x) (p::y) := by
  obtain ⟨hp,hxm,hrx⟩ := valid_cons.mp hx
  obtain ⟨_,hym,hry⟩ := valid_cons.mp hy
  have hu := (tile_belt _ _ _ hp).length_eq.trans width
  have h := ih p.upper hu (sectorCheck_sound sector width hadm hp) (residue x) x y
    ⟨hxm,rfl⟩ ⟨hym,residue_cancel_right _ _ _ (hry.trans hrx.symm)⟩
  apply prepend_path p (D := Valid L p.upper (residue x)) _ h
  intro z hz
  exact hrx ▸ valid_cons_make hp hz

private theorem block_sound {w L : Nat} {v : Word} (width : v.length=w) {r : Residue}
    {p q : Tile} (hp : p ∈ live (state w (L+1)) v r) (hq : q ∈ live (state w (L+1)) v r)
    (edge : blockEdge (state w L) r p q = true) :
    ∃ x y, Valid (L+2) v r (p::x) ∧ Valid (L+2) v r (q::y) ∧ swap (p::x) (q::y) = true := by
  obtain ⟨_,hx⟩ := (live_iff_exists _ _ _ width _ _).mp hp
  obtain ⟨_,hy⟩ := (live_iff_exists _ _ _ width _ _).mp hq
  have pMem := (valid_cons.mp hx).1
  have qMem := (valid_cons.mp hy).1
  simp only [blockEdge, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, state_forward] at edge
  obtain ⟨a,ha,b,hb,⟨⟨hu,hs⟩,hpre⟩,hmatch⟩ := edge
  have widthU := (tile_belt _ _ _ ha).length_eq.trans ((tile_belt _ _ _ pMem).length_eq.trans width)
  obtain ⟨xs,base⟩ := (valid_iff_filling _ _ _ widthU _).mpr ((state_spec _ _ _ _ widthU).mp hpre)
  have base' : Valid L b.upper (r-p.offset-a.offset) xs := hu ▸ base
  refine ⟨a::xs,b::xs,?_,?_,agree_common_tail hmatch⟩
  · have all := valid_cons_make pMem (valid_cons_make ha base)
    simpa only [residue_sub] using all
  · have all := valid_cons_make qMem (valid_cons_make hb base')
    simpa only [residue_glue _ _ _ _ _ hs] using all

theorem induction_step (w L : Nat) (accept : Word → Bool)
    (ih : coreProperty w (L+1) accept) (sector : sectorCheck w ((L+1)%2==0) accept = true)
    (checked : blockCheck w (state w L) (state w (L+1)) accept = true) :
    coreProperty w (L+2) accept := by
  classical
  intro v width hadm r x y hx hy
  let opts := live (state w (L+1)) v r
  have choice : ∀ p ∈ opts, ∃ t, Valid (L+2) v r (p::t) :=
    fun p hp => (live_iff_exists _ _ _ width _ p).mp hp
  let pick (p : Tile) := if h : p∈opts then Classical.choose (choice p h) else []
  have pick_valid (p : Tile) (hp : p ∈ opts) : Valid (L+2) v r (p::pick p) := by
    simp only [pick, dite_eq_left hp]
    exact Classical.choose_spec (choice p hp)
  have hh := List.all_eq_true.mp checked v ((mem_words _ _).mpr width)
  simp only [hadm, Bool.not_true, Bool.false_or] at hh
  have rootGraph := List.all_eq_true.mp hh r (mem_four _)
  let R := fun a b => Valid (L+2) v r a ∧ Valid (L+2) v r b ∧ swap a b = true
  have edge : ∀ p ∈ opts, ∀ q ∈ opts, blockEdge (state w L) r p q = true →
      Path R (p::pick p) (q::pick q) := by
    intro p hp q hq he
    obtain ⟨a,b,va,vb,sw⟩ := block_sound width hp hq he
    exact .trans (same_tile ih sector width hadm (pick_valid p hp) va)
      (.trans (.edge ⟨va,vb,sw⟩) (same_tile ih sector width hadm vb (pick_valid q hq)))
  have path := connects_sound _ opts rootGraph R (fun p => p::pick p) edge
  obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp hx.1
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  obtain ⟨q,hq,ht⟩ := List.mem_flatMap.mp hy.1
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  have op := (live_iff_exists _ _ _ width _ p).mpr ⟨a,hx⟩
  have oq := (live_iff_exists _ _ _ width _ q).mpr ⟨b,hy⟩
  exact .trans (same_tile ih sector width hadm hx (pick_valid _ op))
    (.trans (path _ op _ oq) (same_tile ih sector width hadm (pick_valid _ oq) hy))

end Tait.Nanotube.Connectivity
