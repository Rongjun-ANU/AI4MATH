import ParityTunneling.WidthRows
import Tait.NanotubeCircuitVertices

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Construct a tube coloring from values assigned to individual physical
edges. Propriety can be checked at the three incident edges of each vertex.
-/
namespace ParityTunneling.RowColorings
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows PhysicalMoves WidthMoves
abbrev Paint := Key → Color
def table (n : Nat) (f : Nat → Color) := (List.range n).map f
private theorem table_get {n i} (f : Nat → Color) (h : i<n) : (table n f)[i]?=some (f i) := by
  simp [table,List.getElem?_map,List.getElem?_range h]
private theorem table_size (n : Nat) (f : Nat → Color) : (table n f).length=n := by simp [table]
def cap (w : Nat) (f : Paint) : Nat → CapEdges
  | 0 => .north (table w (fun j => f (.cut 0 j))) (table w (fun j => f (.ring 0 j)))
  | n+1 => .belt (cap w f n) (table w (fun j => f (.cut (n+1) j))) (table (2*w) (fun j => f (.ring (n+1) j)))
def build (w L : Nat) (f : Paint) : EdgeColoring :=
  ⟨cap w f L,table w (fun j => f (.ring (L+1) j))⟩
private theorem boundary (w : Nat) (f : Paint) (n : Nat) :
    (cap w f n).boundary=table w (fun j => f (.cut n j)) := by cases n <;> rfl

def rowSize (w L r : Nat) := if r=0 ∨ r=L+1 then w else 2*w
def vOK (f : Paint) (n : Nat) (sp : Nat → Key) (r i : Nat) :=
  vertexProper (some (f (sp i))) (some (f (.ring r ((i+n-1)%n)))) (some (f (.ring r i)))
def beltSpoke (w n i : Nat) : Key :=
  let s := (slots w (n%2==0))[i]?.getD ⟨false,0⟩
  .cut (if s.lower then n+1 else n) s.column
def PoleOK (w : Nat) (f : Paint) (c r : Nat) := ∀ i<w, vOK f w (.cut c) r i
def BeltOK (w : Nat) (f : Paint) (n : Nat) := ∀ i<2*w, vOK f (2*w) (beltSpoke w n) (n+1) i
def Proper (w L : Nat) (f : Paint) := ∀ r, r≤L+1 → ∀ i, i<rowSize w L r → vOK f (rowSize w L r) (spoke w L r) r i

private theorem before {n i} (f : Nat → Color) (hi : i<n) :
    beforeEdge (table n f) i=some (f ((i+n-1)%n)) := by
  cases i with
  | zero =>
    simp only [beforeEdge,List.getLast?_eq_getElem?,table_size,Nat.zero_add,Nat.mod_eq_of_lt (show n-1<n by omega)]
    exact table_get _ (by omega)
  | succ i =>
    rw [show i+1+n-1=n+i by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (show i<n by omega)]
    exact table_get _ (by omega)

private theorem circuit {n spokes} (f : Paint) (r : Nat) (sp : Nat → Key)
    (len : spokes.length=n) (readSpoke : ∀ i<n, spokes[i]?=some (f (sp i))) :
    ProperCircuit spokes (table n (fun j => f (.ring r j))) ↔ ∀ i<n, vOK f n sp r i := by
  simp only [circuit_iff_vertices,len,table_size,eq_self,true_and]
  apply forall_congr'; intro i; apply forall_congr'; intro hi
  simp only [atVertex,readSpoke i hi,before _ hi,table_get _ hi,vOK]

private theorem pole_ok (w : Nat) (f : Paint) (c r : Nat) :
    ProperCircuit (table w (fun j => f (.cut c j))) (table w (fun j => f (.ring r j))) ↔ PoleOK w f c r :=
  circuit f r _ (table_size ..) (fun _ h => table_get _ h)
private theorem strip_ok {w} (width : w=5 ∨ w=6) (f : Paint) (n : Nat) :
    ProperCircuit (stripSpokes (n%2==0) (cap w f n).boundary (table w (fun j => f (.cut (n+1) j))))
      (table (2*w) (fun j => f (.ring (n+1) j))) ↔ BeltOK w f n := by
  rw [boundary,spoke_indexing w width _ _ _ (table_size ..) (table_size ..)]
  have slotCheck : (slots w (n%2==0)).length=2*w ∧
      (slots w (n%2==0)).all (fun s => decide (s.column<w))=true := by
    rcases width with rfl|rfl <;> cases h : (n%2==0) <;> decide
  apply circuit f _ _
  · simp [slotCheck.1]
  · intro i hi
    have bound : i<(slots w (n%2==0)).length := slotCheck.1 ▸ hi
    let s := (slots w (n%2==0))[i]
    have col : s.column<w := of_decide_eq_true (List.all_eq_true.mp slotCheck.2 s (List.getElem_mem bound))
    have atSlot : (slots w (n%2==0))[i]?=some s := List.getElem?_eq_getElem bound
    simp only [List.getElem?_map,atSlot,Option.map_some,beltSpoke,Option.getD_some]
    cases h : s.lower <;> simp [h,edgeAt,table_get _ col]

private theorem cap_iff {w} (width : w=5 ∨ w=6) (f : Paint) (L : Nat) :
    ProperCap w L (cap w f L) ↔ PoleOK w f 0 0 ∧ ∀ n<L, BeltOK w f n := by
  induction L with
  | zero =>
    constructor
    · intro h; cases h with | pole _ ring => exact ⟨(pole_ok ..).mp ring,by omega⟩
    · rintro ⟨p,_⟩; exact .pole (table_size ..) ((pole_ok ..).mpr p)
  | succ L ih =>
    constructor
    · intro h
      cases h with
      | belt prev _ ring =>
        obtain ⟨p,lower⟩ := ih.mp prev
        refine ⟨p,fun n hn => ?_⟩
        rcases Nat.lt_or_eq_of_le (by omega : n≤L) with low|rfl
        · exact lower n low
        · exact (strip_ok width f n).mp ring
    · rintro ⟨p,all⟩
      exact .belt (ih.mpr ⟨p,fun n hn => all n (by omega)⟩) (table_size ..) ((strip_ok width f L).mpr (all L (by omega)))

theorem build_iff {w} (width : w=5 ∨ w=6) (L : Nat) (f : Paint) :
    IsProper w L Sector.all.accepts (build w L f) ↔ Proper w L f := by
  have south : ProperCircuit (cap w f L).boundary (table w (fun j => f (.ring (L+1) j))) ↔ PoleOK w f L (L+1) := by
    rw [boundary,pole_ok]
  simp only [IsProper,build,Sector.accepts,cap_iff width,south,eq_self,and_true]
  have mid (n : Nat) (hn : n<L) : rowSize w L (n+1)=2*w ∧ spoke w L (n+1)=beltSpoke w n := by
    constructor
    · simp [rowSize,show n≠L by omega]
    · funext j; simp [spoke,beltSpoke,show n≠L by omega]
  have start : spoke w L 0=Key.cut 0 := by funext j; simp [spoke]
  have last (t : Nat) : spoke w t (t+1)=Key.cut t := by funext j; simp [spoke]
  constructor
  · rintro ⟨⟨north,belts⟩,bottom⟩ r hr
    cases r with
    | zero => simpa [rowSize,start,PoleOK] using north
    | succ n =>
      rcases Nat.lt_or_eq_of_le (by omega : n≤L) with lt|rfl
      · simpa [(mid n lt).1,(mid n lt).2,BeltOK] using belts n lt
      · simpa [rowSize,last,PoleOK] using bottom
  · intro h
    refine ⟨⟨?_,fun n hn => ?_⟩,?_⟩
    · simpa [rowSize,start,PoleOK] using h 0 (by omega)
    · simpa [(mid n hn).1,(mid n hn).2,BeltOK] using h (n+1) (by omega)
    · simpa [rowSize,last,PoleOK] using h (L+1) (by omega)

private theorem cap_congr (w : Nat) {f g : Paint} (L : Nat) (h : ∀ i≤L, ∀ j,
    f (.cut i j)=g (.cut i j) ∧ f (.ring i j)=g (.ring i j)) : cap w f L=cap w g L := by
  have cut (i) (hi : i≤L) := funext (fun j => (h i hi j).1)
  have ringC (i) (hi : i≤L) := funext (fun j => (h i hi j).2)
  induction L with
  | zero => simp [cap,cut 0 (by omega),ringC 0 (by omega)]
  | succ n ih =>
    have p := ih (fun i hi => h i (by omega)) (fun i hi => cut i (by omega)) (fun i hi => ringC i (by omega))
    simp only [cap,p,cut _ (Nat.le_refl _),ringC _ (Nat.le_refl _)]
private theorem rebuild_word (v : Word) : table v.length (fun j => v[j]?.getD .red)=v := by
  apply List.ext_getElem?; intro i
  by_cases h : i<v.length
  · simp [table_get _ h,List.getElem?_eq_getElem h]
  · have out : (table v.length (fun j => v[j]?.getD .red)).length ≤ i := by rw [table_size]; omega
    rw [List.getElem?_eq_none out,List.getElem?_eq_none (Nat.le_of_not_gt h)]
private def replace (f : Paint) (r : Nat) (v e : Word) : Paint
  | .cut i j => if i=r then v[j]?.getD .red else f (.cut i j)
  | .ring i j => if i=r then e[j]?.getD .red else f (.ring i j)
private theorem cap_exists {w L g} (h : ProperCap w L g) : ∃ f, cap w f L=g := by
  induction h with
  | @pole v e hv hc =>
    have he := (circuit_iff_vertices ..).mp hc |>.1
    refine ⟨replace (fun _ => .red) 0 v e,?_⟩
    simp only [cap,replace,ite_true,← hv]
    rw [rebuild_word v,he,rebuild_word e]
  | @belt n g v e prev width circ ih =>
    obtain ⟨f,hf⟩ := ih
    let p := replace f (n+1) v e
    have lower : cap w p n=g := (cap_congr w n (fun i hi j => by simp [p,replace,show i≠n+1 by omega])).trans hf
    have hlen := (circuit_iff_vertices ..).mp circ |>.1
    have sp := stripSpokes_length (n%2==0) g.boundary v (prev.width.trans width.symm)
    have len : e.length=2*w := by rw [← hlen,sp,prev.width]; omega
    refine ⟨p,?_⟩
    simp only [cap,lower,p,replace,ite_true]
    rw [← width,rebuild_word v,width,← len,rebuild_word e]

theorem exists_build {w L} (x : EdgeColoring) (h : IsProper w L Sector.all.accepts x) : ∃ f, build w L f=x := by
  obtain ⟨f,capEq⟩ := cap_exists h.1
  let p : Paint := fun k => match k with
    | .cut i j => f (.cut i j)
    | .ring i j => if i=L+1 then x.south[j]?.getD .red else f (.ring i j)
  have lower : cap w p L=x.cap := (cap_congr w L (fun i hi j => by simp [p,show i≠L+1 by omega])).trans capEq
  have len := ((circuit_iff_vertices ..).mp h.2.1).1.symm.trans h.1.width
  refine ⟨p,EdgeColoring.mk.injEq .. |>.mpr ⟨lower,?_⟩⟩
  change table w (fun j => if L+1=L+1 then x.south[j]?.getD .red else _) = _
  simp only [ite_true,← len,rebuild_word]

def Live (w L : Nat) : Key → Prop
  | .cut r i => r≤L ∧ i<w
  | .ring r i => r≤L+1 ∧ i<rowSize w L r
private instance (w L : Nat) (k : Key) : Decidable (Live w L k) := by cases k <;> unfold Live <;> infer_instance
private theorem built_rows (w : Nat) (f : Paint) (L : Nat) :
    (rows (cap w f L)).reverse=(List.range (L+1)).map (fun r =>
      (table w (fun j => f (.cut r j)), table (if r=0 then w else 2*w) (fun j => f (.ring r j)))) := by
  induction L with
  | zero => rfl
  | succ n ih =>
    simp [cap,rows,List.range_succ (n:=n+1),ih]
private theorem get_entry {n i j} (size : Nat → Nat) (f : Nat → Nat → Color) :
    entry ((List.range n).map (fun r => table (size r) (f r))) i j =
    if i<n ∧ j<size i then some (f i j) else none := by
  by_cases row : i<n
  · simp only [entry,List.getElem?_map,List.getElem?_range row,Option.map_some,Option.bind_some]
    by_cases col : j<size i
    · simp [row,col,table_get _ col]
    · have out : (table (size i) (f i)).length≤j := by rw [table_size]; omega
      simp [row,col,List.getElem?_eq_none out]
  · have out : (List.range n).length ≤ i := by rw [List.length_range]; omega
    simp [entry,List.getElem?_map,List.getElem?_eq_none out,row]

theorem read_build (w L : Nat) (f : Paint) (k : Key) :
    read (build w L f) k=if Live w L k then some (f k) else none := by
  cases k with
  | cut r i =>
    simp only [PhysicalMoves.read,cuts,build,built_rows,List.map_map,Function.comp_def]
    rw [get_entry]
    simp only [Live,Nat.lt_succ_iff]
  | ring r i =>
    have ringList : rings (build w L f)=(List.range (L+2)).map
        (fun r => table (rowSize w L r) (fun j => f (.ring r j))) := by
      rw [List.range_succ (n:=L+1),List.map_append,List.map_singleton]
      unfold rings build
      simp only [built_rows,List.map_map,Function.comp_def]
      congr 1
      · apply List.map_congr_left
        intro a ha
        have ne : a≠L+1 := by have := List.mem_range.mp ha; omega
        simp [rowSize,ne]
      · simp [rowSize]
    simp only [PhysicalMoves.read,ringList,get_entry,Live,Nat.lt_succ_iff]
end ParityTunneling.RowColorings
