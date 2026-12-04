import ParityTunneling.FiveMoves

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The sector at the reference vertex and its four-neighbor bound on the
physical five-fold quotient graph. -/
namespace ParityTunneling.FiveCrossing
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open FiveFoldQuotient PhysicalMoves WidthMoves FivePolar

def relabel {L} (s : Perm) (x : Vertex L) : Vertex L := ⟨rename L s x.val,valid_rename x.property s⟩
private def mapRows (s : Perm) : CapEdges → CapEdges
  | .north v e => .north (v.map (paint s)) (e.map (paint s))
  | .belt g v e => .belt (mapRows s g) (v.map (paint s)) (e.map (paint s))

private theorem decode_names (s : Perm) (L : Nat) (v : Word) (xs : Code) :
    decodeCap L (v.map (paint s)) (renameCap s L xs)=(decodeCap L v xs).map (mapRows s) := by
  induction L generalizing v xs with
  | zero => cases xs with
    | nil => rfl
    | cons p xs => cases xs <;> simp [renameCap,decodeCap,renameTile,mapRows,ringEdges]
  | succ L ih =>
    cases xs with
    | nil => rfl
    | cons p xs =>
      simp only [renameCap,decodeCap,renameTile,ih,List.length_map]
      cases h : decodeCap L p.upper xs <;> simp [mapRows,ringEdges]

theorem read_relabel {L} (s : Perm) (x : Vertex L) (e : Key) :
    read (physical (relabel s x)) e=(read (physical x) e).map (paint s) := by
  have decoded' : physical (relabel s x) =
      ⟨mapRows s (physical x).cap,(physical x).south.map (paint s)⟩ := by
    have h := decoded x
    have h' := decoded (relabel s x)
    change decode L (rename L s x.val)=_ at h'
    cases eq : x.val with
    | nil => simp [eq,decode] at h
    | cons p xs =>
      rw [eq] at h h'
      cases t : decodeCap L p.upper xs with
      | none => simp [decode,t] at h
      | some g =>
        simp only [decode,t,Option.map_some,Option.some.injEq] at h
        rw [← h]
        exact Option.some.inj (by simpa [rename,decode,renameTile,decode_names,t,ringEdges] using h'.symm)
  have rows' (g : CapEdges) : rows (mapRows s g)=(rows g).map
      (fun t => (t.1.map (paint s),t.2.map (paint s))) := by induction g <;> simp_all [mapRows,rows]
  have ent (ws : List Word) (i j : Nat) :
      entry (ws.map (List.map (paint s))) i j=(entry ws i j).map (paint s) := by
    cases h : ws[i]? <;> simp [entry,h]
  rw [decoded']
  cases e with
  | cut i j => simpa [PhysicalMoves.read,cuts,rows',← List.map_reverse,List.map_map,Function.comp_def] using ent (cuts (physical x)) i j
  | ring i j => simpa [PhysicalMoves.read,rings,rows',← List.map_reverse,List.map_map,Function.comp_def] using ent (rings (physical x)) i j

theorem move_relabel {L} (s : Perm) {x y : Vertex L} (h : SingleAt 5 L (physical x) (physical y)) :
    SingleAt 5 L (physical (relabel s x)) (physical (relabel s y)) := by
  obtain ⟨o,r,live,moves⟩ := h
  have act : ∀ (t : Perm) (c : Color) (v : Option Color), active (paint t c) (v.map (paint t))=active c v := by decide
  have swap : ∀ (t : Perm) (c : Color) (v : Option Color),
      (v.map (flip c)).map (paint t)=(v.map (paint t)).map (flip (paint t c)) := by decide
  have same : Related 5 L (physical (relabel s x)) (paint s o)=Related 5 L (physical x) o := by
    funext a b; simp only [Related,read_relabel,act]
  refine ⟨paint s o,r,by rwa [read_relabel,act],fun k => ?_⟩
  rw [read_relabel,moves,switched,switched,same,read_relabel]
  split <;> first | apply swap | rfl

theorem representative {L} (x : Vertex L) {q} (a : (FiveMoves.graph L).Adj (Quotient.mk _ x) q) :
    ∃ y : Vertex L, Quotient.mk _ y=q ∧ SingleAt 5 L (physical x) (physical y) := by
  obtain ⟨_,u,v,ux,vq,move⟩ := a
  obtain ⟨s,hs⟩ := (Quotient.exact ux : Orbit L u.val x.val)
  have eq : relabel s u=x := Subtype.ext hs
  exact ⟨relabel s v,(Quotient.sound (orbit_symm (show Orbit L v.val (relabel s v).val from ⟨s,rfl⟩))).trans vq,
    eq ▸ move_relabel s move⟩

private def sameMask (o : Color) (p q : Profile) := (List.range 5).all fun j =>
  decide ((p.1[j]?=some o ↔ q.1[j]?=some o) ∧ (p.2[j]?=some o ↔ q.2[j]?=some o))

private def hits (o : Color) (p : Profile) (ij : Nat × Nat) := profiles.all fun q =>
  !(sameMask o p q && decide (sector p 0≠sector q 0)) ||
    decide (p.1[ij.1]?≠q.1[ij.1]? ∨ p.1[ij.2]?≠q.1[ij.2]?)
private def pair (o : Color) (p : Profile) := (((List.range 5).flatMap
  fun i => (List.range 5).map (i,·)).find? (hits o p)).getD (0,0)
private def roots (p : Profile) := (colors.filter (fun o => p.1.count o != 3)).flatMap fun o =>
  [(o,(pair o p).1),(o,(pair o p).2)]

/-- For each excluded minority color, two north spokes meet every possible
change of sector preserving the matching of that color. -/
private theorem cap_certificate : profiles.all (fun p => decide ((roots p).length=4) &&
    profiles.all (fun q => colors.all (fun o =>
      !(sameMask o p q && decide (sector p 0≠sector q 0)) ||
        (roots p).any (fun t => decide (t.1=o ∧ p.1[t.2]?≠q.1[t.2]?)))))=true := by native_decide

private theorem sector_names (s : Perm) (p : Profile) (j : Fin 5) (hp : p∈profiles) :
    sector (p.1.map (paint s),p.2.map (paint s)) j.val=sector p j.val := by
  have t : ∀ s : Perm, ∀ j : Fin 5, profiles.all (fun p => decide
      (sector (p.1.map (paint s),p.2.map (paint s)) j.val=sector p j.val))=true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp (t s j) p hp)

theorem north_relabel {L} (s : Perm) (x : Vertex L) :
    north (physical (relabel s x)).cap =
      ((north (physical x).cap).1.map (paint s),(north (physical x).cap).2.map (paint s)) := by
  apply Prod.ext <;> apply List.ext_getElem? <;> intro j
  · rw [← (north_reads _ j).1,read_relabel,(north_reads x j).1,List.getElem?_map]
  · rw [← (north_reads _ j).2,read_relabel,(north_reads x j).2,List.getElem?_map]

def port {L} (j : Fin 5) : QuotientColoring L → Fin 3 := Quotient.lift
  (fun x : Vertex L => sector (north (physical x).cap) j.val) (by
    intro x y ⟨s,h⟩
    have eq : relabel s x=y := Subtype.ext h
    rw [← eq,north_relabel,sector_names s _ j (north_valid (proper x).1)])

theorem port_polar {L} (q : QuotientColoring L) : FiveVolume.polar q=decide (port 0 q=1) := by
  induction q using Quotient.inductionOn with | _ x => exact polar_north x

theorem four_targets {L} (q : QuotientColoring L) : ∃ zs : List (QuotientColoring L),
    zs.length=4 ∧ ∀ z, (FiveMoves.graph L).Adj q z → port 0 q≠port 0 z → z∈zs := by
  induction q using Quotient.inductionOn with
  | _ x =>
    let p := north (physical x).cap
    have cert := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cap_certificate _ (north_valid (proper x).1))
    refine ⟨(roots p).map (fun t => FiveMoves.candidate x t.1 (.cut 0 t.2)),by simpa using of_decide_eq_true cert.1,?_⟩
    intro z adj different
    obtain ⟨y,rfl,o,root,_,moves⟩ := representative x adj
    let q := north (physical y).cap
    have fixed (e : Key) : read (physical x) e=some o ↔ read (physical y) e=some o := by
      rw [moves,switched]; split
      · exact (by decide : ∀ (o : Color) (v : Option Color), v=some o ↔ v.map (flip o)=some o) o _
      · rfl
    have mask : sameMask o p q=true := by
      apply List.all_eq_true.mpr
      intro j _
      exact decide_eq_true ⟨by simpa only [(north_reads x j).1,(north_reads y j).1] using fixed (.cut 0 j),
        by simpa only [(north_reads x j).2,(north_reads y j).2] using fixed (.ring 0 j)⟩
    change sector p 0≠sector q 0 at different
    have hit := List.all_eq_true.mp (List.all_eq_true.mp cert.2 _ (north_valid (proper y).1)) o (mem_colors o)
    change (!(sameMask o p q && decide (sector p 0≠sector q 0)) || _) = true at hit
    rw [mask,decide_eq_true different] at hit
    obtain ⟨⟨c,j⟩,mem,hj⟩ := List.any_eq_true.mp hit
    obtain ⟨rfl,diff⟩ := of_decide_eq_true hj
    exact List.mem_map.mpr ⟨_,mem,FiveMoves.changed_target x y c root (.cut 0 j) moves
      (by simpa only [(north_reads x j).1,(north_reads y j).1] using diff)⟩
end ParityTunneling.FiveCrossing
