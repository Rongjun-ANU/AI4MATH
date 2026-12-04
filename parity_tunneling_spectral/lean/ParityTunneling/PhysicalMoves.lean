import ParityTunneling.SixOrbits
import Tait.NanotubeRotationGeometry
import Tait.NanotubeNormalize
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Single Kempe switches on the physical cut and ring edges of a closed
six-fold tube. Two active edges are joined if they meet at a common
cap or belt vertex. A move switches exactly one entire such component. -/
namespace ParityTunneling.PhysicalMoves
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows SixOrbits
private instance : LawfulBEq Color where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction
  rfl := by intro c; cases c <;> rfl
inductive Key where
  | cut (layer column : Nat)
  | ring (layer position : Nat)
  deriving DecidableEq, Repr

def rows : CapEdges → List (Word × Word)
  | .north u e => [(u,e)]
  | .belt g u e => (u,e)::rows g
private theorem rows_nonempty (g : CapEdges) : rows g≠[] := by cases g <;> simp [rows]
private theorem rows_injective : Function.Injective rows := by
  intro a
  induction a with
  | north u e =>
    rintro (⟨_,_⟩|⟨g,_,_⟩) eq
    · simp_all [rows]
    · exact False.elim (rows_nonempty g (List.cons.inj eq).2.symm)
  | belt g u e ih =>
    rintro (⟨_,_⟩|⟨t,_,_⟩) eq
    · exact False.elim (rows_nonempty g (List.cons.inj eq).2)
    · obtain ⟨p,tg⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      rw [ih tg]
theorem rows_length {w L g} (h : ProperCap w L g) : (rows g).length=L+1 := by
  induction h <;> simp_all [rows]

def cuts (x : EdgeColoring) := (rows x.cap).reverse.map Prod.fst
def rings (x : EdgeColoring) := (rows x.cap).reverse.map Prod.snd ++ [x.south]
def entry (words : List Word) (i j : Nat) := words[i]?.bind (fun v => v[j]?)
def read (x : EdgeColoring) : Key → Option Color
  | .cut i j => entry (cuts x) i j
  | .ring i j => entry (rings x) i j

private theorem words_ext {a b : List Word} (len : a.length=b.length)
    (h : ∀ i j, entry a i j=entry b i j) : a=b := by
  apply List.ext_getElem len
  intro i ai bi
  apply List.ext_getElem?
  intro j
  simpa only [entry,List.getElem?_eq_getElem ai,List.getElem?_eq_getElem bi,Option.bind_some] using h i j

theorem read_ext {w L} (x y : EdgeColoring) (px : ProperCap w L x.cap) (py : ProperCap w L y.cap)
    (eq : ∀ e, read x e=read y e) : x=y := by
  have len := (rows_length px).trans (rows_length py).symm
  have top := words_ext (a:=cuts x) (b:=cuts y) (by simpa only [cuts,List.length_map,List.length_reverse] using len)
    (fun i j => eq (.cut i j))
  have all := words_ext (a:=rings x) (b:=rings y) (by simp [rings,len]) (fun i j => eq (.ring i j))
  have bottom := congrArg List.getLast? all
  have cir := congrArg List.dropLast all
  simp only [rings,List.getLast?_concat,Option.some.injEq] at bottom
  simp only [rings,List.dropLast_concat] at cir
  have back : (rows x.cap).reverse=(rows y.cap).reverse := by
    apply List.ext_getElem (by simpa using len)
    intro i hi hj
    exact Prod.ext
      (by simpa only [cuts,List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
        Option.map_some,Option.some.injEq] using congrArg (fun l : List Word => l[i]?) top)
      (by simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
        Option.map_some,Option.some.injEq] using congrArg (fun l : List Word => l[i]?) cir)
  have cap := rows_injective (List.reverse_inj.mp back)
  exact EdgeColoring.mk.injEq .. |>.mpr ⟨cap,bottom⟩

theorem read_injective {L s} (x y : Labeled L s) (eq : ∀ e, read x.val e=read y.val e) : x=y :=
  Subtype.ext (read_ext _ _ x.property.1 y.property.1 eq)

private theorem mapped_rows (σ : Names) (g : CapEdges) :
    rows (mapCap σ g)=(rows g).map (fun (a,b) => (a.map σ,b.map σ)) := by
  induction g <;> simp_all [rows,mapCap]
theorem read_names {L s} (σ : Names) (x : Labeled L s) (e : Key) :
    read (σ • x).val e = (read x.val e).map σ := by
  rw [read_relabel]
  have cutNames : cuts (recolor σ x.val)=(cuts x.val).map (List.map σ) := by
    simp only [cuts,recolor,mapped_rows,← List.map_reverse,List.map_map]
    rfl
  have ringNames : rings (recolor σ x.val)=(rings x.val).map (List.map σ) := by
    simp only [rings,recolor,mapped_rows,← List.map_reverse,List.map_append,List.map_cons,List.map_nil,List.map_map]
    rfl
  have ren (w : List Word) (i j : Nat) : entry (w.map (List.map σ)) i j=(entry w i j).map σ := by
    cases a : w[i]? <;> simp only [entry,List.getElem?_map,a,Option.map_none,Option.map_some,Option.bind_none,Option.bind_some]
  cases e <;> simp only [read,cutNames,ringNames,ren]

private theorem first_row (g : CapEdges) :
    ((rows g).reverse.map Prod.fst)[0]?=some (northCut g) := by
  induction g with
  | north => rfl
  | belt g u e ih =>
    have nz : 0<((rows g).reverse.map Prod.fst).length := by
      simpa using List.length_pos_iff.mpr (rows_nonempty g)
    simp only [rows,List.reverse_cons,List.map_append,List.getElem?_append_left nz,northCut]
    exact ih
theorem polar_read {L s} (x : Labeled L s) : polar (Quotient.mk _ x) =
    decide (read x.val (.cut 0 0)=read x.val (.cut 0 3)) := by
  simp only [polar_at,opposite,read,entry,cuts,first_row,Option.bind_some]

/-- North is ring zero and south is ring L+1. Within a belt the
cyclic ring index is the slot in the alternating traversal of Paper I. -/
def spokeAt (L row i : Nat) : Key := if row=0 then Key.cut 0 i else if row=L+1 then .cut L i else
  let f := (row-1)%2==0
  let slot := (slots 6 f)[i]?.getD ⟨false,0⟩
  .cut (if slot.lower then row else row-1) slot.column
def star (L row i : Nat) : List Key :=
  let pole := row=0 ∨ row=L+1
  let n := if pole then 6 else 12
  if row>L+1 ∨ i≥n then [] else [spokeAt L row i,.ring row ((i+n-1)%n),.ring row i]

def Touch (L : Nat) (a b : Key) := ∃ row i, a∈star L row i ∧ b∈star L row i
def active (o : Color) (v : Option Color) := v.isSome && decide (v≠some o)
def Link (L : Nat) (x : EdgeColoring) (o : Color) (a b : Key) :=
  Touch L a b ∧ active o (read x a)=true ∧ active o (read x b)=true
noncomputable def changed (L : Nat) (x : EdgeColoring) (o : Color) (root e : Key) : Option Color :=
  open Classical in if Path (Link L x o) root e then (read x e).map (flip o) else read x e

def Single (L : Nat) (x y : EdgeColoring) := ∃ o r,
  active o (read x r)=true ∧ ∀ e, read y e=changed L x o r e

private theorem links_preserved {L x y o r} (move : ∀ e, read y e=changed L x o r e) :
    Link L y o=Link L x o := by
  have keep : ∀ (c : Color) (v : Option Color), active c (v.map (flip c))=active c v := by decide
  have mask (e) : active o (read y e)=active o (read x e) := by
    rw [move,changed]; split <;> first | apply keep | rfl
  funext a b
  simp only [Link,mask]

theorem single_symm {L x y} (h : Single L x y) : Single L y x := by
  obtain ⟨o,r,act,move⟩ := h
  have same := links_preserved move
  have root : Path (Link L x o) r r := .refl _
  refine ⟨o,r,?_,fun e => ?_⟩
  · rw [move,changed,if_pos root]
    exact ((by decide : ∀ c v, active c (Option.map (flip c) v)=active c v) o _).trans act
  · unfold changed
    rw [same,move,changed]
    by_cases yes : Path (Link L x o) r e
    · simp only [if_pos yes]
      exact (by decide : ∀ (o : Color) (v : Option Color), v=(v.map (flip o)).map (flip o)) o _
    · simp [yes]

private instance : Fintype Color := Fintype.ofList colors mem_colors
theorem single_rename {L s} (σ : Names) {x y : Labeled L s} (h : Single L x.val y.val) :
    Single L (σ • x).val (σ • y).val := by
  obtain ⟨o,r,act,move⟩ := h
  have names (v : Option Color) : active (σ o) (v.map σ)=active o v := by
    cases v <;> simp [active,σ.injective.eq_iff]
  have same : Link L (σ • x).val (σ o)=Link L x.val o := by
    funext a b
    simp [Link,read_names,names]
  refine ⟨σ o,r,by rwa [read_names,names],?_⟩
  intro e
  rw [read_names,move,changed,changed,same,read_names]
  by_cases yes : Path (Link L x.val o) r e
  · simp only [if_pos yes]
    exact (by native_decide : ∀ (τ : Names) (c : Color) (v : Option Color),
      (v.map (flip c)).map τ=(v.map τ).map (flip (τ c))) σ o _
  · simp [yes]

def graph (L : Nat) (s : Sector) : SimpleGraph (Orbits L s) where
  Adj q z := q≠z ∧ ∃ x y : Labeled L s, Quotient.mk _ x=q ∧ Quotient.mk _ y=z ∧ Single L x.val y.val
  symm := ⟨by rintro _ _ ⟨ne,x,y,xa,yb,move⟩; exact ⟨ne.symm,y,x,yb,xa,single_symm move⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem representative {L s} (x : Labeled L s) {z} (adj : (graph L s).Adj (Quotient.mk _ x) z) :
    ∃ y : Labeled L s, Quotient.mk _ y=z ∧ Single L x.val y.val := by
  obtain ⟨_,a,b,ha,hb,h⟩ := adj
  obtain ⟨σ,hs⟩ := Quotient.exact ha
  change σ • x=a at hs
  subst a
  exact ⟨σ⁻¹ • b,(Quotient.sound (show MulAction.orbitRel Names (Labeled L s) (σ⁻¹ • b) b from
    ⟨σ⁻¹,rfl⟩)).trans hb,by simpa using single_rename σ⁻¹ h⟩

private noncomputable def target {L s} (x : Labeled L s) (o : Color) (r : Key) : Orbits L s :=
  open Classical in if h : ∃ y : Labeled L s, ∀ e, read y.val e=changed L x.val o r e then
    Quotient.mk _ h.choose else Quotient.mk _ x
private def others (color : Option Color) := colors.filter (fun o => decide (o≠color.getD .red))
private theorem other_of_change : ∀ (o : Color) (c : Option Color), c.map (flip o)≠c → o∈others c := by
  intro o c
  cases c with
  | none => simp
  | some c => cases o <;> cases c <;> decide

private theorem at_changed {L s} (x y : Labeled L s) (o : Color) (r e : Key)
    (move : ∀ t, read y.val t=changed L x.val o r t) (diff : read y.val e≠read x.val e) :
    o∈others (read x.val e) ∧ target x o e=Quotient.mk _ y := by
  classical
  have inComp : Path (Link L x.val o) r e := by
    by_contra no
    exact diff (by simpa [changed,no] using move e)
  have atPort := move e
  rw [changed,if_pos inComp] at atPort
  have omitted : o∈others (read x.val e) := by
    apply other_of_change o _
    rwa [← atPort]
  have readAll (t) : read y.val t=changed L x.val o e t := by
    have equiv : Path (Link L x.val o) r t ↔ Path (Link L x.val o) e t :=
      ⟨fun h => .trans (.symm inComp) h,fun h => .trans inComp h⟩
    simpa only [changed,propext equiv] using move t
  have ex : ∃ a : Labeled L s, ∀ t, read a.val t=changed L x.val o e t := ⟨y,readAll⟩
  refine ⟨omitted,?_⟩
  rw [target,dif_pos ex]
  exact congrArg (Quotient.mk _) (read_injective _ _ (fun t => (ex.choose_spec t).trans (readAll t).symm))

/-- At every length at most four distinct physical single-cycle moves
of an orbit can change equality of the two opposite north spokes. -/
theorem polar_targets {L s} (q : Orbits L s) :
    ∃ ys : List (Orbits L s), ys.length=4 ∧ ∀ z, (graph L s).Adj q z → polar z≠polar q → z∈ys := by
  induction q using Quotient.inductionOn with
  | _ x =>
    let options (e : Key) := (others (read x.val e)).map fun o => target x o e
    have length : ∀ c, (others c).length=2 := by decide
    refine ⟨options (.cut 0 0) ++ options (.cut 0 3),by simp [options,length],?_⟩
    intro z adj across
    obtain ⟨y,rfl,o,r,_,move⟩ := representative x adj
    have onEdge (e : Key) (h : read y.val e≠read x.val e) : Quotient.mk _ y∈options e := by
      obtain ⟨m,hit⟩ := at_changed x y o r e move h
      exact List.mem_map.mpr ⟨o,m,hit⟩
    by_cases first : read y.val (.cut 0 0)=read x.val (.cut 0 0)
    · apply List.mem_append_right
      apply onEdge
      intro other
      exact across (by rw [polar_read,polar_read,first,other])
    · exact List.mem_append_left _ (onEdge _ first)

end ParityTunneling.PhysicalMoves
