/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialPlacement
import JFlat.LinkShapes

/-! Links in the actual radial subdivision. At a corner of a polygon
the two incident sides contribute an edge. At a vertex group all
such contributions, counting parallel edges separately. -/
namespace JFlat.Disk.Spherical.Radial.VertexLink
open Germ

abbrev Wedge := Nat × List Block
abbrev Data := List (Pair × Wedge)
abbrev Book := Std.HashMap Pair (List Wedge)

def incident (b : Block) (v : Pair) := b.sides.filter fun e => (corners e).contains v

def flags (d : Grid) : Data :=
  d.graph.nodes.flatMap fun i =>
    let b := d.cell i
    let l := b.sides
    (corners b).eraseDups.map fun v => (v,i,l.filter fun e => (corners e).contains v)

def insert (t : Book) (p : Pair × Wedge) :=
  t.insert p.1 (p.2 :: t[p.1]?.getD [])

def bucket (v : Pair) (l : Data) :=
  (l.filterMap fun p => if p.1 = v then some p.2 else none).reverse

theorem read (v : Pair) (l : Data) (t : Book) :
    (l.foldl insert t)[v]?.getD [] = bucket v l ++ t[v]?.getD [] := by
  induction l generalizing t with
  | nil => simp [bucket]
  | cons p l ih =>
    rw [List.foldl_cons,ih,insert,Std.HashMap.getElem?_insert]
    by_cases h : p.1 = v
    · simp [bucket,h]
    · simp [bucket,h]

def atVertex (d : Grid) (v : Pair) := bucket v (flags d)

theorem exact_flags {d : Grid} {v : Pair} {i : Nat} {l : List Block} :
    (i,l) ∈ atVertex d v ↔
      i ∈ d.graph.nodes ∧ v ∈ corners (d.cell i) ∧ l = incident (d.cell i) v := by
  simp only [atVertex,bucket,flags,List.mem_reverse,List.mem_filterMap,List.mem_flatMap,
    List.mem_map,List.mem_eraseDups]
  constructor
  · rintro ⟨_,⟨j,h,_,q,rfl⟩,e⟩
    split at e
    · rename_i eq
      simp only [Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      subst v
      exact ⟨h,q,rfl⟩
    · contradiction
  · rintro ⟨h,q,rfl⟩
    exact ⟨_,⟨i,h,v,q,rfl⟩,ite_eq_left rfl⟩

def directions (l : List Wedge) := (l.flatMap Prod.snd).eraseDups

def arc (l : List Wedge) (p : Wedge) : Pair :=
  ((directions l).idxOf p.2[0]!, (directions l).idxOf p.2[1]!)

def diagram (l : List Wedge) : Germ.Graph :=
  let a := directions l
  l.map fun p => (a.idxOf p.2[0]!,a.idxOf p.2[1]!)

def endpoint (g : Germ.Graph) (i : Nat) : Nat := (ends g).count i

def branch (g : Germ.Graph) :=
  ((ends g).eraseDups.filter fun i => endpoint g i == 3).length

def kind : Link → Nat
  | .regular => 0
  | .seam => 2
  | .tetra => 4

/-- The open end of a product collar has one inward ray and one
horizontal ray for each edge germ. -/
def rim (g : Germ.Graph) :=
  (g.length == 2 || g.length == 3) &&
    (ends g).any (fun i => g.all (hasEnd i) &&
      ((ends g).filter (· != i)).Nodup)

def inspect (d : Grid) (n : Nat) (v : Pair) (l : List Wedge) : Bool :=
  let a := directions l
  let g := diagram l
  l.all (fun p => p.2.length == 2) &&
    g.all (fun p => p.1 != p.2) &&
    (a.all fun e =>
      let k := (d.index e).length
      k == endpoint g (a.idxOf e) &&
      (if e.lo == n then k == 1 else (k == 2 || k == 3))) &&
    (if v.2 == n then rim g else
      match Germ.scan (List.range a.length) g with
      | some t => branch g == kind t
      | none => false)

def verify (d : Grid) (n : Nat) :=
  ((flags d).foldl insert (∅ : Book)).toList.all fun (v,l) => inspect d n v l

theorem lookup {d : Grid} {n : Nat} (ok : verify d n = true)
    {v : Pair} {i : Nat} (hi : i ∈ d.graph.nodes) (hv : v ∈ corners (d.cell i)) :
    inspect d n v (atVertex d v) = true := by
  let t := (flags d).foldl insert (∅ : Book)
  have e : t[v]?.getD [] = atVertex d v := by
    simp [t,read,atVertex]
  have ne : (i,incident (d.cell i) v) ∈ atVertex d v := exact_flags.mpr ⟨hi,hv,rfl⟩
  cases a : t[v]? with
  | none => rw [← e,a] at ne; contradiction
  | some l =>
    rw [a] at e
    change l = _ at e
    rw [← e]
    exact List.all_eq_true.mp ok (v,l) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr a)

def path (w : Web) (p : Path) : Bool :=
  match render w p with
  | none => false
  | some g => verify (build g) (g.floors.length + 1)

def all := marked.all fun z => (paths z.1 z.2).all (path z.1)

end JFlat.Disk.Spherical.Radial.VertexLink
