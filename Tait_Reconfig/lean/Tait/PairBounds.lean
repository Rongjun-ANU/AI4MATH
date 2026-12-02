import Tait.NanotubeWitness
import Tait.PairBoundsData

/-! A lower bound for two arbitrary closed tube colourings at different residues.
The invariant depends only on their cut words and accumulated difference modulo four.
All tests below are on the two poles and one belt in either orientation. -/
namespace Tait.Nanotube.Bounds

instance : LawfulBEq Color where
  rfl := by intro c; cases c <;> rfl
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction

def value : Color → Nat
  | .red => 1 | .green => 2 | .blue => 3

def good (v : Word) := (v.foldl (fun a c => a ^^^ value c) 0 == 0)

def lex : Nat → List Word
  | 0 => [[]]
  | n+1 => colors.flatMap fun c => (lex n).map (c :: ·)

def cuts (w : Nat) := (lex w).filter good

theorem mem_lex (v : Word) (w : Nat) : v ∈ lex w ↔ v.length = w := by
  induction w generalizing v with
  | zero => cases v <;> simp [lex]
  | succ w ih =>
    cases v with
    | nil => simp [lex,List.mem_flatMap]
    | cons c cs => simp [lex,List.mem_flatMap,ih]

theorem in_cuts {v : Word} {w : Nat} (width : v.length = w) (ad : good v = true) :
    v ∈ cuts w := List.mem_filter.mpr ⟨(mem_lex _ _).mpr width,ad⟩

def poleFlow (w : Nat) := (words w).all fun v =>
  (poleOffsets true v).isEmpty || good v

def beltFlow (w : Nat) (f : Bool) := (words w).all fun v =>
  (predecessors f v).all fun m => !good m.upper || good v

theorem cap_flow {w : Nat} (p : poleFlow w = true) (b : ∀ f, beltFlow w f = true)
    {L v r} (h : CapFilling w L v r) : good v = true := by
  induction h with
  | @pole v r width north =>
    have hm := (poleOffsets_spec _ _ _).mpr north
    have hn := List.all_eq_true.mp p _ ((mem_words _ _).mpr width)
    cases he : poleOffsets true v with
    | nil => simp_all
    | cons a as => simpa [he] using hn
  | belt cap strip ih =>
    have hwidth := strip.length_eq.symm.trans cap.width
    have hm := (predecessors_spec _ _ ⟨_,_⟩).mpr strip
    have hn := List.all_eq_true.mp (List.all_eq_true.mp (b _) _ ((mem_words _ _).mpr hwidth)) _ hm
    simpa [ih] using hn

def delta (x : PairCounts) : Nat := (x.positiveA + 3*x.positiveB) % 4

theorem delta_add (x d : PairCounts) : delta (x.plus d) = (delta x + delta d) % 4 := by
  simp only [delta,PairCounts.plus,Nat.mul_add]
  omega

def entry (rows : Array Nat) (i j r : Nat) : Nat :=
  ((rows[i]?.getD 0 >>> (12*j + 3*r)) &&& 7)

structure Cut where
  word : Word
  index : Nat
  deriving DecidableEq

def tagged (ws : List Word) (v : Word) : Cut := ⟨v,ws.idxOf v⟩

def poleChoices (ws : List Word) (north : Bool) : List Cut :=
  (ws.filter (fun v => !(poleOffsets north v).isEmpty)).map (tagged ws)

def beltChoices (ws : List Word) (f : Bool) : List (Cut × Cut) :=
  ws.flatMap fun v => ((predecessors f v).map Move.upper).eraseDups.map
    (fun u => (tagged ws u, tagged ws v))

private theorem pole_mem (ws : List Word) {n v r} (hv : v ∈ ws) (h : PoleFilling n v r) :
    tagged ws v ∈ poleChoices ws n := by
  apply List.mem_map.mpr
  refine ⟨v,List.mem_filter.mpr ⟨hv,?_⟩,rfl⟩
  have hr := (poleOffsets_spec _ _ _).mpr h
  cases he : poleOffsets n v <;> simp_all

private theorem belt_mem (ws : List Word) {f u v r} (hv : v ∈ ws) (h : BeltFilling f u v r) :
    (tagged ws u,tagged ws v) ∈ beltChoices ws f := by
  apply List.mem_flatMap.mpr
  refine ⟨v,hv,List.mem_map.mpr ⟨u,?_,rfl⟩⟩
  apply List.mem_eraseDups.mpr
  exact List.mem_map.mpr ⟨⟨u,r⟩,(predecessors_spec _ _ _).mpr h,rfl⟩

theorem zip_words (v : PairedWord) : (firstWord v).zip (secondWord v) = v := by
  induction v with
  | nil => rfl
  | cons p v ih => simpa [firstWord,secondWord] using ih

def seeds : List EdgePair := colors.flatMap fun a => colors.map (a,·)

private theorem mem_seeds (s : EdgePair) : s ∈ seeds := by
  exact List.mem_flatMap.mpr ⟨s.1,mem_colors _,List.mem_map.mpr ⟨s.2,mem_colors _,rfl⟩⟩

def testRing (ports : Option (List Port)) (test : PairCounts → Bool) : Bool :=
  match ports with
  | none => true
  | some ps => seeds.all fun s =>
    match runRing ps s with
    | some (last,x) => if last = s then test x else true
    | none => true

theorem ring_ok {ps : Option (List Port)} {test : PairCounts → Bool} {s x}
    (h : testRing ps test = true) (walk : (ps.bind (runRing · s)) = some (s,x)) : test x = true := by
  cases ps with
  | none => simp at walk
  | some ps =>
    change runRing ps s = some (s,x) at walk
    have hs := List.all_eq_true.mp h s (mem_seeds _)
    simpa [walk] using hs

def initialRule (rows : Array Nat) (a b : Cut) (d : PairCounts) : Bool :=
  decide (d.branches < 4 → entry rows a.index b.index (delta d) ≤ d.branches)

def stepRule (rows : Array Nat) (a b : Cut × Cut) (d : PairCounts) : Bool :=
  decide (∀ r : Fin 4, let cost := entry rows a.1.index b.1.index r.val + d.branches
    cost < 4 → entry rows a.2.index b.2.index ((r.val + delta d) % 4) ≤ cost)

def closeRule (rows : Array Nat) (a b : Cut) (d : PairCounts) : Bool :=
  decide (∀ r : Fin 4, entry rows a.index b.index r.val + d.branches < 4 →
    (r.val + delta d) % 4 = 0)

def checkPole (ws : List Word) (n : Bool) (rule : Cut → Cut → PairCounts → Bool) :=
  let choices := poleChoices ws n
  choices.all fun a => choices.all fun b =>
    testRing (some (polePorts n (a.word.zip b.word))) (rule a b)

def checkBelt (ws : List Word) (rows : Array Nat) (f : Bool) :=
  let choices := beltChoices ws f
  choices.all fun a => choices.all fun b =>
    testRing (beltPorts f (a.1.word.zip b.1.word) (a.2.word.zip b.2.word)) (stepRule rows a b)

private theorem pole_rule {ws : List Word} {n v d} (rule : Cut → Cut → PairCounts → Bool)
    (h : checkPole ws n rule = true) (a : firstWord v ∈ ws) (b : secondWord v ∈ ws)
    (p : PairedPole n v d) : rule (tagged ws (firstWord v)) (tagged ws (secondWord v)) d = true := by
  obtain ⟨s,hs⟩ := p.walk
  have ok := List.all_eq_true.mp (List.all_eq_true.mp h _ (pole_mem ws a p.first)) _ (pole_mem ws b p.second)
  simp only [tagged,zip_words] at ok
  exact ring_ok ok (s := s) hs

private theorem belt_rule {ws : List Word} {rows : Array Nat} {f u v d}
    (h : checkBelt ws rows f = true) (a : firstWord v ∈ ws) (b : secondWord v ∈ ws)
    (p : PairedBelt f u v d) :
    stepRule rows (tagged ws (firstWord u),tagged ws (firstWord v))
      (tagged ws (secondWord u),tagged ws (secondWord v)) d = true := by
  obtain ⟨s,hs⟩ := p.walk
  have ok := List.all_eq_true.mp (List.all_eq_true.mp h _ (belt_mem ws a p.first)) _ (belt_mem ws b p.second)
  simp only [tagged,zip_words] at ok
  exact ring_ok ok (s := s) hs

structure Valid (w : Nat) (rows : Array Nat) : Prop where
  pole : poleFlow w = true
  belt : ∀ f, beltFlow w f = true
  initial : checkPole (cuts w) true (initialRule rows) = true
  step : ∀ f, checkBelt (cuts w) rows f = true
  close : checkPole (cuts w) false (closeRule rows) = true

private theorem cap_words {w rows} (h : Valid w rows) {L v x} (cap : PairedCap w L v x) :
    firstWord v ∈ cuts w ∧ secondWord v ∈ cuts w := by
  have ⟨a,b⟩ := cap.projections
  exact ⟨in_cuts a.width (cap_flow h.pole h.belt a),in_cuts b.width (cap_flow h.pole h.belt b)⟩

theorem cap_bound {w rows} (h : Valid w rows) {L v x} (cap : PairedCap w L v x)
    (small : x.branches < 4) :
    entry rows ((cuts w).idxOf (firstWord v)) ((cuts w).idxOf (secondWord v)) (delta x) ≤ x.branches := by
  induction cap with
  | north width p =>
    have ⟨a,b⟩ := cap_words h (.north width p)
    exact of_decide_eq_true (pole_rule _ h.initial a b p) small
  | @belt L u v x d cap band ih =>
    have ⟨a,b⟩ := cap_words h (.belt cap band)
    have step := of_decide_eq_true (belt_rule (h.step _) a b band)
    change x.branches + d.branches < 4 at small
    have before := ih (by omega)
    have next := step ⟨delta x,Nat.mod_lt _ (by decide)⟩ (by simpa [tagged] using (Nat.lt_of_le_of_lt (Nat.add_le_add_right before _) small))
    rw [delta_add]
    exact Nat.le_trans next (Nat.add_le_add_right before _)

/-- For every length, any transition with fewer than four branches preserves the residue. -/
theorem small_preserves {w rows} (h : Valid w rows) {L s t x} (tube : PairedTube w L s t x)
    (small : x.branches < 4) : residueOf x.positiveA = residueOf x.positiveB := by
  obtain ⟨v,c,d,_,_,cap,p,rfl⟩ := tube
  change c.branches + d.branches < 4 at small
  have bound := cap_bound h cap (by omega)
  have ⟨a,b⟩ := cap_words h cap
  have close := of_decide_eq_true (pole_rule _ h.close a b p)
  have z := close ⟨delta c,Nat.mod_lt _ (by decide)⟩ (Nat.lt_of_le_of_lt (Nat.add_le_add_right bound _) small)
  have dz : delta (c.plus d) = 0 := (delta_add _ _).trans z
  apply Fin.ext
  simp only [delta,residueOf] at *
  omega

end Tait.Nanotube.Bounds
