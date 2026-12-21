import ParityTunneling.OddPairings
import ParityTunneling.PortGluing

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Interpret the six-fold boundary pairing computation on the graph made
of the actual cap rings, belt rings, and active spokes. Each ring vertex
is retained when the next ring is added.
-/
namespace ParityTunneling.OddPaths
open Tait.Nanotube Tait.Nanotube.Connectivity OddPairings ComponentCertificates
abbrev Port := Fin 6
private instance (es : OddPairings.Links) (a b : Nat) : Decidable (Edge es a b) :=
  inferInstanceAs (Decidable ((a,b)∈es ∨ (b,a)∈es))
def used (u : Word) (o : Color) (i : Port) := u[i.val]?.any (fun c => decide (c≠o))

structure Layer where
  Node : Type
  vertex : Node → Prop
  edge : Node → Node → Prop
  port : Port → Node

def pole (p : Tile) (o : Color) : Layer :=
  ⟨Nat,fun i => i<6,Edge (capLinks p o),Fin.val⟩
def glue (T : Layer) (n offset : Nat) (cut : Word) (o : Color) (es : OddPairings.Links) : Layer where
  Node := T.Node ⊕ Nat
  vertex := Sum.elim T.vertex (fun i => i<n)
  edge := PortGluing.Joined T.edge (Edge es) T.port Fin.val (fun i => used cut o i=true)
  port i := .inr (offset+i.val)
def belt (T : Layer) (cut : Word) (o : Color) (f : Bool) (t : Tile) :=
  glue T 12 6 cut o (cyclic (ringOrder f) (t.edgeColors.drop 12) o)
def close (T : Layer) (cut : Word) (o : Color) (p : Tile) := glue T 6 0 cut o (capLinks p o)

structure Describes (T : Layer) (u : Word) (o : Color) (ps : Partition) : Prop where
  hits : ∀ x, T.vertex x → ∃ i, used u o i=true ∧ Path T.edge x (T.port i)
  pair : ∀ i j : Port, i≠j → (Edge (links ps) i.val j.val ↔
    used u o i=true ∧ used u o j=true ∧ Path T.edge (T.port i) (T.port j))
  bound : ∀ a b, Edge (links ps) a b → a<6 ∧ b<6

private theorem edge_union (a b : Nat) (es fs : OddPairings.Links) :
    Edge (es++fs) a b ↔ Edge es a b ∨ Edge fs a b := by
  simp only [Edge,List.mem_append]; grind

/-- Connections between new ring vertices can be read off from the new
ring and the preceding port pairs. Inactive spokes create no connection. -/
theorem next_paths {T u o ps} (D : Describes T u o ps) (n offset : Nat) (es : OddPairings.Links)
    (a b : Nat) : Path (glue T n offset u o es).edge (.inr a) (.inr b) ↔ Path (Edge (links ps++es)) a b := by
  change Path (PortGluing.Joined T.edge (Edge es) T.port Fin.val (fun i => used u o i=true))
    (.inr a) (.inr b) ↔ _
  rw [PortGluing.compression]
  constructor
  · apply PortGluing.map_path id
    intro x y step
    cases step with
    | after h => exact .edge ((edge_union ..).mpr (Or.inr h))
    | @through p q hp hq path =>
      by_cases same : p=q
      · subst q; exact .refl _
      · exact .edge ((edge_union ..).mpr (Or.inl ((D.pair p q same).mpr ⟨hp,hq,path⟩)))
  · apply PortGluing.map_path id
    intro x y e
    rcases (edge_union ..).mp e with prev|newEdge
    · obtain ⟨hx,hy⟩ := D.bound _ _ prev
      let i : Port := ⟨x,hx⟩
      let j : Port := ⟨y,hy⟩
      by_cases h : i=j
      · have xy : x=y := congrArg Fin.val h
        subst y; exact .refl _
      · obtain ⟨hi,hj,path⟩ := (D.pair i j h).mp prev
        exact .edge (PortGluing.Reduced.through (p:=i) (q:=j) hi hj path)
    · exact .edge (PortGluing.Reduced.after newEdge)

private def together (cs : Partition) (a b : Nat) := cs.any (fun c => decide (a∈c ∧ b∈c))
private theorem together_iff {cs a b} : together cs a b=true ↔ ∃ c∈cs, a∈c ∧ b∈c := by simp [together]
private def test (n offset : Nat) (u : Word) (o : Color) (es : OddPairings.Links) (ps : Partition) :=
  let cs := OddPairings.components n es
  check n es cs &&
  (links ps).all (fun (a,b) => decide (a<6 ∧ b<6)) &&
  (List.range n).all (fun x => (List.finRange 6).any (fun i => used u o i && together cs x (offset+i.val))) &&
  (List.finRange 6).all (fun i => (List.finRange 6).all (fun j =>
    decide (i=j ∨ (Edge (links ps) i.val j.val ↔ used u o i=true ∧ used u o j=true ∧
      together cs (offset+i.val) (offset+j.val)=true))))

private theorem interpret {n offset u o es ps} (fits : offset+6≤n) (ok : test n offset u o es ps=true) :
    (∀ a b, Edge (links ps) a b → a<6 ∧ b<6) ∧
    (∀ x<n, ∃ i, used u o i=true ∧ Path (Edge es) x (offset+i.val)) ∧
    (∀ i j : Port, i≠j → (Edge (links ps) i.val j.val ↔ used u o i=true ∧ used u o j=true ∧
      Path (Edge es) (offset+i.val) (offset+j.val))) := by
  simp only [test,Bool.and_eq_true] at ok
  have index_lt (i : Port) : offset+i.val<n := by omega
  have reach {a b} (ha : a<n) (hb : b<n) := together_iff.trans (same_block_iff ok.1.1.1 ha hb)
  refine ⟨?_,?_,?_⟩
  · intro a b e
    have h {x y} (inside : (x,y)∈links ps) : x<6 ∧ y<6 :=
      of_decide_eq_true (List.all_eq_true.mp ok.1.1.2 (x,y) inside)
    exact e.elim (fun p => h p) (fun p => And.symm (h p))
  · intro x hx
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.1.2 x (List.mem_range.mpr hx))
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hi
    exact ⟨i,a,(reach hx (index_lt i)).mp b⟩
  · intro i j ne
    have ij := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok.2 i (List.mem_finRange i)) j (List.mem_finRange j))
    simpa only [← reach (index_lt i) (index_lt j)] using ij.resolve_left ne

private def initialTest (mono : Bool) (p : Tile) := (omitted mono).all fun o =>
  test 6 0 p.upper o (capLinks p o) (capPairs p o)
private def beltTest (mono f : Bool) (s : State) (t : Tile) :=
  ((omitted mono).zip s.pairings).all fun (o,ps) =>
    test 12 6 t.upper o (links ps ++ cyclic (ringOrder f) (t.edgeColors.drop 12) o) (attachment f t o ps).1
private def checkedState (mono : Bool) (s : State) :=
  (beltTiles false s.cut).all fun lo => beltTest mono false s lo &&
    (beltTiles true (step mono false s lo).1.cut).all (beltTest mono true (step mono false s lo).1)
private theorem certificates : ∀ mono : Bool,
    (ends 6 (fixedNames mono)).all (initialTest mono)=true ∧
    (seeds mono++domain mono).all (checkedState mono)=true := by native_decide

theorem initial {mono p o} (p0 : p∈ends 6 (fixedNames mono)) (included : o∈omitted mono) :
    Describes (pole p o) p.upper o (capPairs p o) := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (certificates mono).1 p p0) o included
  obtain ⟨bound,visible,pair⟩ := interpret (by decide : 0+6≤6) ok
  exact ⟨by simpa [pole] using visible,by simpa [pole] using pair,bound⟩

private theorem advances {T u o ps} (D : Describes T u o ps) {f t}
    (ok : test 12 6 t.upper o (links ps ++ cyclic (ringOrder f) (t.edgeColors.drop 12) o) (attachment f t o ps).1=true) :
    Describes (belt T u o f t) t.upper o (attachment f t o ps).1 := by
  let es := cyclic (ringOrder f) (t.edgeColors.drop 12) o
  obtain ⟨bound,visible,pair⟩ := interpret (by decide : 6+6≤12) ok
  have right {x : Nat} (hx : x<12) : ∃ i, used t.upper o i=true ∧
      Path (belt T u o f t).edge (.inr x) (.inr (6+i.val)) := by
    obtain ⟨i,hi,p⟩ := visible x hx
    exact ⟨i,hi,(next_paths D 12 6 es _ _).mpr p⟩
  refine ⟨?_,fun i j ne => (pair i j ne).trans (and_congr_right (fun _ => and_congr_right (fun _ =>
    (next_paths D 12 6 es _ _).symm))),bound⟩
  intro v hv
  cases v with
  | inr x => exact right hv
  | inl x =>
    obtain ⟨p,hp,hx⟩ := D.hits x hv
    obtain ⟨i,hi,path⟩ := right (show p.val<12 by omega)
    exact ⟨i,hi,.trans (PortGluing.map_path Sum.inl (fun e => .edge (PortGluing.Joined.before e)) hx)
      (.trans (.edge (PortGluing.Joined.spoke hp)) path)⟩

theorem transition {mono n s z lo hi} (pr : Prefix mono n s z) (a : lo∈beltTiles false s.cut)
    (b : hi∈beltTiles true (step mono false s lo).1.cut) :
    (∀ op∈(omitted mono).zip s.pairings, ∀ T, Describes T s.cut op.1 op.2 →
      Describes (belt T s.cut op.1 false lo) lo.upper op.1 (attachment false lo op.1 op.2).1) ∧
    (∀ op∈(omitted mono).zip (step mono false s lo).1.pairings, ∀ T, Describes T lo.upper op.1 op.2 →
      Describes (belt T lo.upper op.1 true hi) hi.upper op.1 (attachment true hi op.1 op.2).1) := by
  have h := (classified pr).2
  have inside : s∈seeds mono++domain mono := by
    by_cases e : n=0
    · exact List.mem_append_left _ (by simpa [e] using h)
    · exact List.mem_append_right _ (by simpa [e] using h)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (certificates mono).2 s inside) lo a)
  constructor
  · rintro ⟨o,ps⟩ mem T d
    exact advances d (List.all_eq_true.mp both.1 (o,ps) mem)
  · rintro ⟨o,ps⟩ mem T d
    exact advances d (List.all_eq_true.mp (List.all_eq_true.mp both.2 hi b) (o,ps) mem)

def blocks (u : Word) (o : Color) (ps : Partition) (p : Tile) :=
  (restrictTo (OddPairings.components 6 (links ps++capLinks p o)) u 0 o).1
structure Closed (T : Layer) (u : Word) (o : Color) (cs : Partition) : Prop where
  hits : ∀ x, T.vertex x → ∃ i, used u o i=true ∧ Path T.edge x (T.port i)
  ports : ∀ i j : Port, (∃ c∈cs, i.val∈c ∧ j.val∈c) ↔
    used u o i=true ∧ used u o j=true ∧ Path T.edge (T.port i) (T.port j)

private def lastTest (u : Word) (o : Color) (ps : Partition) (p : Tile) :=
  let es := links ps++capLinks p o
  let cs := OddPairings.components 6 es
  check 6 es cs && (List.finRange 6).all (fun x => (List.finRange 6).any (fun i =>
    used u o i && together cs x.val i.val)) &&
  (List.finRange 6).all (fun i => (List.finRange 6).all (fun j =>
    decide (together (blocks u o ps p) i.val j.val=true ↔ used u o i=true ∧ used u o j=true ∧
      together cs i.val j.val=true)))
private theorem closings : ∀ mono : Bool, (seeds mono++domain mono).all (fun s =>
    (poleTiles true s.cut).all (fun p => ((omitted mono).zip s.pairings).all (fun (o,ps) =>
      lastTest s.cut o ps p)))=true := by native_decide

private theorem close_correct {mono n s z o ps p T} (pr : Prefix mono n s z) (hp : p∈poleTiles true s.cut)
    (op : (o,ps)∈(omitted mono).zip s.pairings) (D : Describes T s.cut o ps) :
    Closed (close T s.cut o p) s.cut o (blocks s.cut o ps p) := by
  have inside : s∈seeds mono++domain mono := by
    have h := (classified pr).2
    by_cases e : n=0
    · exact List.mem_append_left _ (by simpa [e] using h)
    · exact List.mem_append_right _ (by simpa [e] using h)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (closings mono) s inside) p hp) (o,ps) op
  change lastTest s.cut o ps p=true at ok
  simp only [lastTest,Bool.and_eq_true] at ok
  have paths (a b : Port) := (together_iff.trans (same_block_iff ok.1.1 a.isLt b.isLt)).trans
    (next_paths D 6 0 (capLinks p o) a.val b.val).symm
  have right (x : Port) : ∃ i, used s.cut o i=true ∧ Path (close T s.cut o p).edge (.inr x.val) (.inr i.val) := by
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.1.2 x (List.mem_finRange x))
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp hi
    exact ⟨i,u,(paths x i).mp v⟩
  constructor
  · intro x hx
    cases x with
    | inr x => simpa [close,glue] using right ⟨x,hx⟩
    | inl x =>
      obtain ⟨j,hj,v⟩ := D.hits x hx
      obtain ⟨i,hi,pth⟩ := right j
      refine ⟨i,hi,?_⟩
      change Path (close T s.cut o p).edge (.inl x) (.inr (0+i.val))
      rw [Nat.zero_add]
      exact .trans (PortGluing.map_path Sum.inl (fun e => .edge (PortGluing.Joined.before e)) v)
        (.trans (.edge (PortGluing.Joined.spoke hj)) pth)
  · intro i j
    have test := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok.2 i (List.mem_finRange i)) j (List.mem_finRange j))
    simpa only [close,glue,Nat.zero_add] using together_iff.symm.trans
      (test.trans (and_congr_right (fun _ => and_congr_right (fun _ => paths i j))))

abbrev Family := Color → Layer
private def agrees (mono : Bool) (s : State) (F : Family) :=
  ∀ (op : Color × Partition), op∈(omitted mono).zip s.pairings → Describes (F op.1) s.cut op.1 op.2
private def nextFamily (F : Family) (f : Bool) (u : Word) (t : Tile) : Family :=
  fun o => belt (F o) u o f t
private theorem init_agrees {mono p} (base : p∈ends 6 (fixedNames mono)) :
    agrees mono (OddPairings.initial mono p) (pole p) := by
  have zip (os : List Color) : os.zip (os.map (capPairs p))=os.map (fun o => (o,capPairs p o)) := by
    induction os <;> simp_all
  intro op mem
  change op∈(omitted mono).zip ((omitted mono).map (capPairs p)) at mem
  rw [zip] at mem
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp mem
  exact initial base ho
private theorem next_agrees {mono f s t F} (a : agrees mono s F)
    (b : ∀ op∈(omitted mono).zip s.pairings, ∀ T, Describes T s.cut op.1 op.2 →
      Describes (belt T s.cut op.1 f t) t.upper op.1 (attachment f t op.1 op.2).1) :
    agrees mono (step mono f s t).1 (nextFamily F f s.cut t) := by
  let update (op : Color × Partition) := attachment f t op.1 op.2
  have zip (os : List Color) (parts : List Partition) :
      os.zip (((os.zip parts).map update).map Prod.fst) =
      (os.zip parts).map (fun op => (op.1,(update op).1)) := by
    induction os generalizing parts with
    | nil => simp
    | cons h os ih =>
      cases parts with
      | nil => rfl
      | cons p ps => exact congrArg (List.cons (h,(update (h,p)).1)) (ih ps)
  intro op mem
  change op∈(omitted mono).zip ((((omitted mono).zip s.pairings).map update).map Prod.fst) at mem
  rw [zip] at mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  exact b v hv _ (a v hv)

/-- Rebuild all rings and spokes in the order supplied by the closed code. -/
def assemble (o : Color) : Nat → Layer → Word → Code → Option Layer
  | 0,T,u,[p] => some (close T u o p)
  | n+1,T,u,lo::hi::xs => assemble o n (belt (belt T u o false lo) lo.upper o true hi) hi.upper xs
  | _,_,_,_ => none
def completeLayer (o : Color) (n : Nat) : Code → Option Layer
  | p::xs => assemble o n (pole p o) p.upper xs
  | [] => none

private theorem finish {mono d s z F} (pr : Prefix mono d s z) (a : agrees mono s F) (n : Nat) {xs}
    (valid : xs∈codes (2*n) s.cut) : ∃ t c p, scan mono n s z xs=some (t,c,p) ∧
    ∀ op∈(omitted mono).zip t.pairings, ∃ T, assemble op.1 n (F op.1) s.cut xs=some T ∧
      Closed T t.cut op.1 (blocks t.cut op.1 op.2 p) := by
  induction n generalizing d s z F xs with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp valid
    exact ⟨s,z,p,rfl,fun op mem => ⟨_,rfl,close_correct pr hp mem (a op mem)⟩⟩
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega] at valid
    obtain ⟨lo,hl,tail⟩ := List.mem_flatMap.mp valid
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp tail
    obtain ⟨hi,hh,rest⟩ := List.mem_flatMap.mp hy
    obtain ⟨ts,ht,rfl⟩ := List.mem_map.mp rest
    have l : lo∈beltTiles false s.cut := by simpa [show (2*n+1)%2=1 by omega] using hl
    have h : hi∈beltTiles true (step mono false s lo).1.cut := by simpa [OddPairings.step,show (2*n)%2=0 by omega] using hh
    have checks := transition pr l h
    exact ih (Prefix.belts pr l h) (next_agrees (next_agrees a checks.1) checks.2) ht

/-- On every complete nonbalanced code, all tracked bicolored components
meet the closing cut. Two active cut ports belong to the same physical
component exactly when they occur in the same returned block. -/
theorem closed_components {mono n x} (valid : x∈closedCodes 6 (2*n) (fixedNames mono)) :
    ∃ s p, readClosed mono n x=some (s,0,p) ∧
    ∀ op∈(omitted mono).zip s.pairings, ∃ T, completeLayer op.1 n x=some T ∧
      Closed T s.cut op.1 (blocks s.cut op.1 op.2 p) := by
  obtain ⟨poleTile,hp,tail⟩ := List.mem_flatMap.mp valid
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp tail
  have init : Prefix mono 0 (OddPairings.initial mono poleTile) 0 := .pole (List.mem_map.mpr ⟨poleTile,hp,rfl⟩)
  obtain ⟨s,c,p,sc,hh⟩ := finish init (init_agrees hp) n hxs
  obtain ⟨t,d,q,sc2,pr,_⟩ := read_closed (List.mem_flatMap.mpr
    ⟨poleTile,hp,List.mem_map.mpr ⟨xs,hxs,rfl⟩⟩ : poleTile::xs∈closedCodes 6 (2*n) (fixedNames mono))
  change scan mono n (OddPairings.initial mono poleTile) 0 xs=_ at sc2
  rw [sc] at sc2
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj sc2)
  obtain rfl := (classified pr).1
  exact ⟨s,p,sc,hh⟩
end ParityTunneling.OddPaths
