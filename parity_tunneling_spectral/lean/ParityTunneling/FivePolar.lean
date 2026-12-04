import ParityTunneling.FiveVolume
import ParityTunneling.PhysicalMoves
import ParityTunneling.Belts

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
On an arbitrary labeling, the north second port has the majority name
exactly when its color occurs three times on the south terminal cut. -/
namespace ParityTunneling.FivePolar
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open FiveFoldQuotient PhysicalMoves

def physical {L} (x : Vertex L) : EdgeColoring := (decode L x.val).getD ⟨.north [] [],[]⟩
theorem proper {L} (x : Vertex L) : IsProper 5 L Sector.all.accepts (physical x) := by
  obtain ⟨g,h,hg⟩ := GraphRows.sound 5 L _ x.property
  simpa [physical,h] using hg
theorem decoded {L} (x : Vertex L) : decode L x.val=some (physical x) := by
  obtain ⟨g,h,_⟩ := GraphRows.sound 5 L _ x.property
  simp [physical,h]

private def northName (p : Tile) := p.edgeColors[p.upper.length]?
private def name (x : Code) := x.getLast?.bind northName
private def tag (x : Code) := (name x).any (fun c => (terminal x).count c == 3)
private theorem tile_rename (s : Perm) (r : Residue) (p : Tile) :
    northName (renameTile s r p)=(northName p).map (paint s) := by simp [northName,renameTile]

private theorem last_cap (s : Perm) (L : Nat) (xs : Code) :
    name (renameCap s L xs)=(name xs).map (paint s) ∧ (renameCap s L xs=[] ↔ xs=[]) := by
  induction L generalizing xs with
  | zero =>
    constructor
    · simp only [renameCap,name,List.getLast?_map]
      cases eq : xs.getLast? with | none => rfl | some t => exact tile_rename s 1 t
    · simp [renameCap]
  | succ L ih =>
    cases xs with
    | nil => exact ⟨rfl,Iff.rfl⟩
    | cons t ts =>
      refine ⟨?_,by simp [renameCap]⟩
      by_cases emp : ts=[]
      · subst ts
        simp only [renameCap,(ih []).2.mpr rfl,name,List.getLast?_singleton,Option.bind_some]
        exact tile_rename s 2 t
      · simpa only [renameCap,name,List.getLast?_cons_of_ne_nil emp,
          List.getLast?_cons_of_ne_nil (fun h => emp ((ih ts).2.mp h))] using (ih ts).1

private theorem last_rename (L : Nat) (s : Perm) (x : Code) : name (rename L s x)=(name x).map (paint s) := by
  cases x with
  | nil => rfl
  | cons p xs =>
    by_cases emp : xs=[]
    · subst xs
      simp only [rename,(last_cap s L []).2.mpr rfl,name,List.getLast?_singleton,Option.bind_some]
      exact tile_rename s 1 p
    · simpa only [rename,name,List.getLast?_cons_of_ne_nil emp,
        List.getLast?_cons_of_ne_nil (fun h => emp ((last_cap s L xs).2.mp h))] using (last_cap s L xs).1

private theorem tag_names (L : Nat) (s : Perm) (x : Code) : tag (rename L s x)=tag x := by
  have terminal_eq : terminal (rename L s x)=(terminal x).map (paint s) := by cases x <;> rfl
  have equal := (by decide : ∀ t : Perm, ∀ a b : Color, paint t a=paint t b ↔ a=b) s
  have count (xs : Word) (c : Color) : (xs.map (paint s)).count (paint s c)=xs.count c := by
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      by_cases h : v=c
      · subst v; simp [ih]
      · have ne := (mt (equal v c).mp h)
        simp [List.count_cons,beq_iff_eq,h,ne,ih]
  simp only [tag,last_rename,terminal_eq]
  cases z : name x with | none => rfl | some c => simp [count]

def event {L} : QuotientColoring L → Bool := Quotient.lift (fun x : Vertex L => tag x.val) (by
  rintro x y ⟨s,eq⟩; exact (tag_names L s x.val).symm.trans (congrArg tag eq))

theorem projected {L} (q : QuotientColoring L) : FiveVolume.polar q=event q := by
  let e := red_lift_equiv L
  let x := e.symm (q,true)
  have eq : BlockSwitches.fiveProject x=q := (red_lift_projection x).symm.trans
    (congrArg Prod.fst (e.apply_symm_apply (q,true)))
  rw [← eq]
  refine (FiveVolume.projected (L:=L) x).trans ?_
  change x.val.getLast?.any CapEvents.fiveEvent=tag x.val
  have ok := (end_spec.mp x.property).2
  simp only [FiveFold.majorityRed,Bool.and_eq_true,beq_iff_eq] at ok
  simp only [tag,name]
  cases hp : x.val.getLast? with
  | none => rfl
  | some t =>
    change decide (northName t=some .red)=(northName t).any _
    cases ht : northName t with
    | none => rfl
    | some c => cases c <;> simp [ok.1.1,ok.1.2,ok.2]

private def northRing : CapEdges → Word
  | .north _ e => e
  | .belt g _ _ => northRing g
private theorem first_ring (g : CapEdges) :
    ((rows g).reverse.map Prod.snd)[0]?=some (northRing g) := by
  induction g with
  | north => rfl
  | belt g u e ih =>
    have nz : 0<((rows g).reverse.map Prod.snd).length := by
      cases g <;> simp [rows]
    simp only [rows,List.reverse_cons,List.map_append,List.getElem?_append_left nz,northRing]
    exact ih

private theorem cap_name {L v xs g} (hx : xs∈codes L v) (run : decodeCap L v xs=some g) :
    name xs=(northRing g)[0]? := by
  induction L generalizing v xs g with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [decodeCap,Option.some.injEq] at run
    subst g
    simp [name,northRing,ringEdges,northName,(pole_local hp).1]
  | succ L ih =>
    obtain ⟨p,_,rest⟩ := List.mem_flatMap.mp hx
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp rest
    cases out : decodeCap L p.upper ys with
    | none => simp [decodeCap,out] at run
    | some g' =>
      simp only [decodeCap,out,Option.map_some,Option.some.injEq] at run
      subst g
      have ne : ys≠[] := by rintro rfl; cases L <;> simp [decodeCap] at out
      simpa only [name,List.getLast?_cons_of_ne_nil ne,northRing] using ih hy out

private theorem endpoints {L} (x : Vertex L) :
    terminal x.val=(physical x).cap.boundary ∧ name x.val=read (physical x) (.ring 0 0) := by
  obtain ⟨p,hp,tail⟩ := List.mem_flatMap.mp x.property
  obtain ⟨ys,hy,eq⟩ := List.mem_map.mp tail
  obtain ⟨g,cap,pr,bd⟩ := cap_sound 5 L (ends_good hp).1 hy
  have whole := decoded x
  rw [← eq] at whole
  simp only [decode,cap,Option.map_some,Option.some.injEq] at whole
  rw [← whole,← eq]
  have ne : ys≠[] := by rintro rfl; cases L <;> simp [decodeCap] at cap
  have nz : 0<((rows g).reverse.map Prod.snd).length := by simp [rows_length pr]
  exact ⟨bd.symm,by simpa only [name,List.getLast?_cons_of_ne_nil ne,PhysicalMoves.read,entry,rings,
    List.getElem?_append_left nz,first_ring,Option.bind_some] using cap_name hy cap⟩

private theorem last_cut {L g} (h : ProperCap 5 L g) : ((rows g).reverse.map Prod.fst)[L]?=some g.boundary := by
  cases h with
  | pole => rfl
  | @belt L g v e prior _ _ =>
    simp [rows,List.reverse_cons,List.getElem?_append_right,rows_length prior,CapEdges.boundary]

def observedKeys (L : Nat) := Key.ring 0 0 :: (List.range 5).map (Key.cut L)

theorem cap_change {L} (x y : Vertex L)
    (d : event (Quotient.mk _ x) ≠ event (Quotient.mk _ y)) :
    ∃ e∈observedKeys L, read (physical x) e≠read (physical y) e := by
  by_contra! no
  have first := no (.ring 0 0) (by simp [observedKeys])
  have cX := endpoints x
  have cY := endpoints y
  have same : (physical x).cap.boundary=(physical y).cap.boundary := by
    apply List.ext_getElem ((proper x).1.width.trans (proper y).1.width.symm)
    intro i hi hj
    have bound : i<5 := hi.trans_eq (proper x).1.width
    have eq := no (.cut L i) (by simp [observedKeys,bound])
    simpa only [PhysicalMoves.read,entry,cuts,last_cut (proper x).1,last_cut (proper y).1,Option.bind_some,
      List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.some.injEq] using eq
  apply d
  change tag x.val=tag y.val
  simp only [tag,cX.1,cY.1,cX.2,cY.2,first,same]

/-- The actual five spokes and five outgoing ring edges at the north pentagon. -/
abbrev Profile := Word × Word
def north (g : CapEdges) : Profile := (SixOrbits.northCut g,northRing g)
def profiles : List Profile := (words 5).flatMap fun u =>
  (poleTiles true u).map fun p => (u,ringEdges 5 p)

theorem north_valid {L g} (h : ProperCap 5 L g) : north g ∈ profiles := by
  induction h with
  | pole width circ =>
    obtain ⟨p,hp,_,eq⟩ := encode_pole true circ
    exact List.mem_flatMap.mpr ⟨_,(mem_words ..).mpr width,List.mem_map.mpr ⟨p,hp,by rw [← width,eq]; rfl⟩⟩
  | belt _ _ _ ih => exact ih

theorem north_reads {L} (x : Vertex L) (j : Nat) :
    read (physical x) (.cut 0 j)=(north (physical x).cap).1[j]? ∧
    read (physical x) (.ring 0 j)=(north (physical x).cap).2[j]? := by
  have cut (g : CapEdges) : ((rows g).reverse.map Prod.fst)[0]?=some (SixOrbits.northCut g) := by
    induction g with
    | north => rfl
    | belt g _ _ ih =>
      have nz : 0<((rows g).reverse.map Prod.fst).length := by cases g <;> simp [rows]
      simpa only [rows,List.reverse_cons,List.map_append,List.getElem?_append_left nz,SixOrbits.northCut] using ih
  have nz : 0<((rows (physical x).cap).reverse.map Prod.snd).length := by simp [rows_length (proper x).1]
  simp only [PhysicalMoves.read,entry,cuts,rings,List.getElem?_append_left nz,cut,first_ring,north,Option.bind_some,and_self]

/-- Port order at the reference vertex is spoke, outgoing ring edge, incoming ring edge. -/
def sector (p : Profile) (j : Nat := 0) : Fin 3 :=
  let majority (v : Option Color) := v.any (fun c => p.1.count c == 3)
  if majority p.1[j]? then 0 else if majority p.2[j]? then 1 else 2

theorem polar_north {L} (x : Vertex L) :
    FiveVolume.polar (Quotient.mk _ x) = decide (sector (north (physical x).cap) 0=1) := by
  have atNorth (g : CapEdges) : SixOrbits.northCut g ∈ Belts.cuts g := by
    induction g with
    | north => simp [SixOrbits.northCut,Belts.cuts]
    | belt _ _ _ ih => exact List.mem_cons_of_mem _ ih
  have last (g : CapEdges) : g.boundary ∈ Belts.cuts g := by cases g <;> simp [CapEdges.boundary,Belts.cuts]
  have count (c : Color) (u : Word) : u.count c=Belts.multiplicity c u := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      change (a::u).count c=(a == c).toNat+Belts.multiplicity c u
      rw [← ih]; cases c <;> cases a <;> simp [Nat.add_comm]
  have same (c : Color) : (physical x).cap.boundary.count c=(north (physical x).cap).1.count c := by
    rw [count,count]; exact (Belts.exact_belt_multiplicity (proper x) c (last _) (atNorth _)).1
  have localTag : profiles.all (fun p => decide
      (p.2[0]?.any (fun c => p.1.count c == 3) = decide (sector p 0=1)))=true := by native_decide
  rw [projected]
  change tag x.val=_
  rw [tag,(endpoints x).1,(endpoints x).2,(north_reads x 0).2]
  simpa only [same] using (of_decide_eq_true (List.all_eq_true.mp localTag _ (north_valid (proper x).1)))
end ParityTunneling.FivePolar
