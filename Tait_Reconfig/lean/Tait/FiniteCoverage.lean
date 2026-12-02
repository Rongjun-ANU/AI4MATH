import Tait.Finite

namespace Tait.Finite.Coverage
open Tait.Finite

/-- Cubic propriety is built into the six local frames. The conditions here are
normalization at vertex zero and equality of colours at the two ends of each edge. -/
def valid (g : Rotation) (c : Coloring) : Bool :=
  c.size == g.size && c[0]? == some 0 && (vertices g).all fun v => ports.all fun i =>
    let w := (g[v]!).get i
    ports.all fun j => (g[w]!).get j != v || (colors c[v]!).get i == (colors c[w]!).get j

private abbrev Record := List (Nat × Frame)
private def putOK (g : Rotation) (v : Nat) (a : Frame) (before : Record) : Bool :=
  (v != 0 || a == 0) && ports.all fun i =>
    let w := (g[v]!).get i
    match before.lookup w with
    | none => true
    | some b => ports.all fun j => (g[w]!).get j != v || (colors a).get i == (colors b).get j

private def enumerate (g : Rotation) : List Nat → List Record
  | [] => [[]]
  | v::vs => (enumerate g vs).flatMap fun old =>
      ((List.finRange 6).filter (putOK g v · old)).map (fun a => (v,a)::old)

private def encode (c : Coloring) (vs : List Nat) : Record := vs.map fun v => (v,c[v]!)

private theorem read_encode (c : Coloring) (vs : List Nat) (n : Nat) :
    (encode c vs).lookup n = if n ∈ vs then some (c[n]!) else none := by
  induction vs with
  | nil => simp [encode]
  | cons v vs ih =>
    by_cases e : n=v
    · subst v; simp [encode]
    · have ne : (n == v)=false := by simpa using e
      simp [encode,List.lookup,e,ne] at ih ⊢; exact ih

private theorem enum_covers (g : Rotation) (c : Coloring) (hc : valid g c = true) (ns : List Nat)
    (subset : ns ⊆ vertices g) : encode c ns ∈ enumerate g ns := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at hc
  have root : c[0]! = 0 := by
    have hh := hc.1.2
    have idx := Array.getElem?_eq_some_iff.mp hh
    obtain ⟨h,e⟩ := idx
    simpa [h] using e
  induction ns with
  | nil => simp [enumerate,encode]
  | cons v vs ih =>
    apply List.mem_flatMap.mpr
    refine ⟨_,ih (fun _ h => subset (by simp [h])),List.mem_map.mpr ⟨c[v]!,List.mem_filter.mpr ⟨by simp,?_⟩,rfl⟩⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by by_cases hz : v=0 <;> simp_all,?_⟩
    apply List.all_eq_true.mpr; intro i hi
    have hv := List.all_eq_true.mp (List.all_eq_true.mp hc.2 v (subset (by simp))) i hi
    simp only [read_encode]
    by_cases hw : (g[v]!).get i ∈ vs
    · simpa only [ite_eq_left hw] using hv
    · simp [hw]

private def fromRecord (g : Rotation) (rec : Record) : Coloring :=
  ((vertices g).map fun v => (rec.lookup v).getD 0).toArray

private def search (g : Rotation) := (enumerate g (bfs g).reverse).map (fromRecord g)

private def check (g : Rotation) : Bool :=
  let vs := vertices g
  let order := bfs g
  let actual := (colorings g).toList
  vs.all order.contains && order.all vs.contains && actual.all (valid g) && (search g).all actual.contains

theorem sound_and_complete (g : Rotation) (checked : check g = true) (c : Coloring) :
    c ∈ (colorings g).toList ↔ valid g c = true := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at checked
  constructor
  · exact checked.1.2 c
  · intro hc
    have sub : (bfs g).reverse ⊆ vertices g := fun x hx => checked.1.1.2 x (List.mem_reverse.mp hx)
    have encoded := enum_covers g c hc _ sub
    have eq : fromRecord g (encode c (bfs g).reverse) = c := by
      have size : c.size = g.size := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1 |> eq_of_beq
      apply Array.ext
      · simp [fromRecord,vertices,size]
      · intro i hi _
        have ig : i<g.size := by simpa [fromRecord,vertices] using hi
        have mem := checked.1.1.1 i ((List.mem_range).mpr ig)
        simp [fromRecord,vertices,read_encode,mem,show i<c.size by omega]
    exact checked.2 c (List.mem_map.mpr ⟨_,encoded,eq⟩)

private theorem c20_check : check c20 = true := by native_decide
private theorem c28_check : check c28 = true := by native_decide

theorem c20_exact (c : Coloring) : c ∈ (colorings c20).toList ↔ valid c20 c = true := sound_and_complete _ c20_check _
theorem c28_exact (c : Coloring) : c ∈ (colorings c28).toList ↔ valid c28 c = true := sound_and_complete _ c28_check _

/-- Every normalized proper coloring occurs in the finite base-case search for
both families. The search follows a second enumeration with a proved coverage lemma. -/
theorem fivefold_base_exact (k : Nat) (base : k=2 ∨ k=3 ∨ k=4 ∨ k=5) (c : Coloring) :
    c∈(colorings (tube 5 k)).toList ↔ valid (tube 5 k) c=true := by
  apply sound_and_complete
  rcases base with rfl|rfl|rfl|rfl
  · exact c20_check
  · native_decide
  · native_decide
  · native_decide

theorem sixfold_base_exact (k : Nat) (base : k=2 ∨ k=3 ∨ k=4) (c : Coloring) :
    c∈(colorings (tube 6 k)).toList ↔ valid (tube 6 k) c=true := by
  apply sound_and_complete
  rcases base with rfl|rfl|rfl <;> native_decide

end Tait.Finite.Coverage
