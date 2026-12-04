import ParityTunneling.TubeConnectivity
import ParityTunneling.FiveCrossing

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The five axial rotations act by automorphisms of the physical quotient graph.
Rows traversed in the reverse orientation rotate in the opposite direction. -/
namespace ParityTunneling.FiveRotation
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open PhysicalMoves WidthMoves RowColorings FiveFoldQuotient FiveCrossing

private def shift (n d i : Nat) := if i<n then (i+d)%n else i
private def amt (d : Fin 5) (f : Bool) := if f then 2*d.val else 2*(5-d.val)
private def offset (L r : Nat) (d : Fin 5) :=
  if r=0 ∨ r=L+1 then d.val else amt d ((r-1)%2==0)
private def pos (L r : Nat) (d : Fin 5) := shift (rowSize 5 L r) (offset L r d)
def key (L : Nat) (d : Fin 5) : Key → Key
  | .cut r i => .cut r (shift 5 d.val i)
  | .ring r i => .ring r (pos L r d i)
private theorem ring_key (L : Nat) (d : Fin 5) (r i : Nat) :
    key L d (.ring r i)=.ring r (pos L r d i) := rfl

private theorem below {n d i} : shift n d i<n ↔ i<n := by
  by_cases h : i<n
  · simp [shift,h,Nat.mod_lt _ (by omega : 0<n)]
  · simp [shift,h]
private theorem key_live (L : Nat) (d : Fin 5) (e : Key) : Live 5 L (key L d e) ↔ Live 5 L e := by
  cases e <;> simp [key,Live,pos,below]
private theorem undo (L : Nat) (d : Fin 5) (e : Key) : key L (-d) (key L d e)=e := by
  have p (i : Nat) : shift 5 (-d).val (shift 5 d.val i)=i := by
    by_cases h : i<5
    · exact (by decide : ∀ j t : Fin 5, shift 5 (-t).val (shift 5 t.val j.val)=j.val) ⟨i,h⟩ d
    · simp [shift,h]
  have b (f : Bool) (i : Nat) : shift 10 (amt (-d) f) (shift 10 (amt d f) i)=i := by
    by_cases h : i<10
    · exact (by decide : ∀ f : Bool, ∀ j : Fin 10, ∀ t : Fin 5,
        shift 10 (amt (-t) f) (shift 10 (amt t f) j.val)=j.val) f ⟨i,h⟩ d
    · simp [shift,h]
  cases e with
  | cut => simp [key,p]
  | ring r i =>
    by_cases pole : r=0 ∨ r=L+1 <;> simp [key,pos,offset,rowSize,pole,p,b]

private theorem at_spoke {L r i} (d : Fin 5) (hi : i<rowSize 5 L r) :
    key L d (spoke 5 L r i)=spoke 5 L r (pos L r d i) := by
  by_cases n : r=0
  · simp [spoke,key,pos,offset,rowSize,n]
  by_cases s : r=L+1
  · simp [spoke,key,pos,offset,rowSize,s]
  let f := (r-1)%2==0
  let sl (j : Nat) := ((slots 5 f)[j]?).getD ⟨false,0⟩
  have ih : i<10 := by simpa [rowSize,n,s] using hi
  have cert : ∀ g : Bool, ∀ d : Fin 5, ∀ j : Fin 10,
      let a := ((slots 5 g)[j.val]?).getD ⟨false,0⟩
      let b := ((slots 5 g)[shift 10 (amt d g) j.val]?).getD ⟨false,0⟩
      a.lower=b.lower ∧ shift 5 d.val a.column=b.column := by decide
  have h := cert f d ⟨i,ih⟩
  change (sl i).lower=(sl (shift 10 (amt d f) i)).lower ∧ _ at h
  simp only [spoke,ite_eq_right n,ite_eq_right s,key,pos,offset,rowSize,show ¬(r=0 ∨ r=L+1) from not_or.mpr ⟨n,s⟩,ite_false]
  change Key.cut (if (sl i).lower then r else r-1) (shift 5 d.val (sl i).column) = _
  rw [h.1,h.2]

private theorem before {L r i} (d : Fin 5) (hi : i<rowSize 5 L r) :
    let n := rowSize 5 L r
    pos L r d ((i+n-1)%n)=(pos L r d i+n-1)%n := by
  by_cases pole : r=0 ∨ r=L+1
  · have h : i<5 := by simpa [rowSize,pole] using hi
    have t := (by decide : ∀ j t : Fin 5, shift 5 t.val ((j.val+5-1)%5)=(shift 5 t.val j.val+5-1)%5) ⟨i,h⟩ d
    simpa [pos,rowSize,offset,pole] using t
  · have h : i<10 := by simpa [rowSize,pole] using hi
    have t := (by decide : ∀ f : Bool, ∀ j : Fin 10, ∀ t : Fin 5,
      shift 10 (amt t f) ((j.val+10-1)%10)=(shift 10 (amt t f) j.val+10-1)%10) ((r-1)%2==0) ⟨i,h⟩ d
    simpa [pos,rowSize,offset,pole] using t

private theorem meets_key {L a b} (d : Fin 5) (h : Meets 5 L a b) : Meets 5 L (key L d a) (key L d b) := by
  obtain ⟨r,i,ha,hb⟩ := h
  have bounds : r≤L+1 ∧ i<rowSize 5 L r := by
    by_contra! no
    have bad : r>L+1 ∨ i≥rowSize 5 L r := by omega
    have empty : incidence 5 L r i=[] := ite_eq_left bad
    rw [empty] at ha; contradiction
  have inside : pos L r d i<rowSize 5 L r := below.mpr bounds.2
  have eq : (incidence 5 L r i).map (key L d)=incidence 5 L r (pos L r d i) := by
    simp only [SwitchConstruction.incidence_eq bounds.1 bounds.2,SwitchConstruction.incidence_eq bounds.1 inside,
      List.map_cons,List.map_nil,at_spoke d bounds.2,ring_key,before d bounds.2]
  exact ⟨r,_,eq ▸ List.mem_map_of_mem ha,eq ▸ List.mem_map_of_mem hb⟩

private theorem coloring {L} (d : Fin 5) (x : Vertex L) :
    ∃ y : Vertex L, ∀ e, read (FivePolar.physical y) e=read (FivePolar.physical x) (key L d e) := by
  obtain ⟨f,hf⟩ := exists_build _ (FivePolar.proper x)
  have pf := (build_iff (Or.inl rfl) L f).mp (hf ▸ FivePolar.proper x)
  let g := f ∘ key L d
  have pg : RowColorings.Proper 5 L g := by
    intro r hr i hi
    have h := pf r hr (pos L r d i) (below.mpr hi)
    simpa only [vOK,g,Function.comp_apply,at_spoke d hi,ring_key,before d hi] using h
  obtain ⟨v,hv,decodeV⟩ := GraphRows.complete ((build_iff (Or.inl rfl) L g).mpr pg)
  let y : Vertex L := ⟨v,hv⟩
  have equal := Option.some.inj ((FivePolar.decoded y).symm.trans decodeV)
  refine ⟨y,fun e => ?_⟩
  rw [equal,← hf,read_build,read_build]
  simp only [key_live,g,Function.comp_apply]

private noncomputable def rotated {L} (d : Fin 5) (x : Vertex L) : Vertex L := (coloring d x).choose
private theorem redo (L : Nat) (d : Fin 5) (e : Key) : key L d (key L (-d) e)=e := by simpa using undo L (-d) e
private theorem reads {L} (d : Fin 5) (x : Vertex L) (e : Key) :
    read (FivePolar.physical (rotated d x)) e=read (FivePolar.physical x) (key L d e) := (coloring d x).choose_spec e
private theorem ext {L} (a b : Vertex L) (h : ∀ e, read (FivePolar.physical a) e=read (FivePolar.physical b) e) : a=b := by
  have eq := read_ext _ _ (FivePolar.proper a).1 (FivePolar.proper b).1 h
  exact Subtype.ext (GraphRows.injective 5 L (by decide) _ a.property b.property
    ((FivePolar.decoded a).trans ((congrArg some eq).trans (FivePolar.decoded b).symm)))

private noncomputable def onOrbit {L} (d : Fin 5) : QuotientColoring L → QuotientColoring L :=
  Quotient.map (rotated d) (by
    intro x y ⟨s,h⟩
    have eq : relabel s x=y := Subtype.ext h
    have same : relabel s (rotated d x)=rotated d y := ext _ _ (fun e => by
      rw [read_relabel,reads,reads,← eq,read_relabel])
    exact ⟨s,congrArg Subtype.val same⟩)

private theorem back {L} (d : Fin 5) (q : QuotientColoring L) : onOrbit (-d) (onOrbit d q)=q := by
  induction q using Quotient.inductionOn with
  | _ x =>
    exact congrArg (Quotient.mk _) (ext (rotated (-d) (rotated d x)) x
      (fun e => by rw [reads,reads,redo]))

private theorem adjacent {L} (d : Fin 5) {q z : QuotientColoring L} (h : (FiveMoves.graph L).Adj q z) :
    (FiveMoves.graph L).Adj (onOrbit d q) (onOrbit d z) := by
  obtain ⟨ne,x,y,rfl,rfl,o,root,live,m⟩ := h
  have paths (a b) : Path (Related 5 L (FivePolar.physical (rotated d x)) o) a b ↔
      Path (Related 5 L (FivePolar.physical x) o) (key L d a) (key L d b) := by
    constructor
    · exact PortGluing.map_path (key L d) (fun ⟨m,u,v⟩ => .edge ⟨meets_key d m,reads d x _ ▸ u,reads d x _ ▸ v⟩)
    · intro p
      have g := PortGluing.map_path (U:=Related 5 L (FivePolar.physical x) o)
        (W:=Related 5 L (FivePolar.physical (rotated d x)) o) (key L (-d)) (fun {a b} ⟨m,u,v⟩ => by
          apply Path.edge; exact ⟨meets_key (-d) m,by simpa only [reads,redo] using u,by simpa only [reads,redo] using v⟩) p
      simpa only [undo] using g
  refine ⟨fun e => ne (by simpa only [back] using congrArg (onOrbit (-d)) e),
    rotated d x,rotated d y,rfl,rfl,o,key L (-d) root,?_,?_⟩
  · simpa only [reads,redo] using live
  · intro e
    have equiv := paths (key L (-d) root) e
    rw [redo] at equiv
    simp only [reads,m,switched]
    rw [propext equiv]

noncomputable def iso (L : Nat) (d : Fin 5) : FiveMoves.graph L ≃g FiveMoves.graph L where
  toFun := onOrbit d
  invFun := onOrbit (-d)
  left_inv := back d
  right_inv := fun q => by simpa using back (-d) q
  map_rel_iff' := by
    intro a b
    change (FiveMoves.graph L).Adj (onOrbit d a) (onOrbit d b) ↔ _
    exact ⟨fun h => by simpa only [back] using adjacent (-d) h,adjacent d⟩

theorem port_image {L} (d : Fin 5) (q : QuotientColoring L) : port 0 (iso L d q)=port d q := by
  induction q using Quotient.inductionOn with
  | _ x =>
    let p := FivePolar.north (FivePolar.physical x).cap
    let t := FivePolar.north (FivePolar.physical (rotated d x)).cap
    have values (i : Nat) : t.1[i]?=p.1[shift 5 d.val i]? ∧ t.2[i]?=p.2[shift 5 d.val i]? := by
      dsimp only [p,t]; rw [← (FivePolar.north_reads _ i).1,← (FivePolar.north_reads _ i).2,reads,reads]
      simp [key,pos,offset,rowSize,FivePolar.north_reads]
    have test : ∀ d : Fin 5, FivePolar.profiles.all (fun p => FivePolar.profiles.all (fun t =>
      !((List.range 5).all (fun j => decide (t.1[j]?=p.1[shift 5 d.val j]? ∧ t.2[j]?=p.2[shift 5 d.val j]?))) ||
      decide (FivePolar.sector t 0=FivePolar.sector p d.val)))=true := by native_decide
    have eq := List.all_eq_true.mp (List.all_eq_true.mp (test d) p (FivePolar.north_valid (FivePolar.proper x).1))
      t (FivePolar.north_valid (FivePolar.proper _).1)
    have yes : (List.range 5).all (fun j => decide (t.1[j]?=p.1[shift 5 d.val j]? ∧ t.2[j]?=p.2[shift 5 d.val j]?))=true :=
      List.all_eq_true.mpr (fun i _ => decide_eq_true (values i))
    change FivePolar.sector t 0=FivePolar.sector p d.val
    exact of_decide_eq_true (by simpa only [yes,Bool.not_true,Bool.false_or] using eq)
end ParityTunneling.FiveRotation
