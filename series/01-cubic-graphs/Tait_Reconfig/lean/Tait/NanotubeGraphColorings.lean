import Tait.NanotubeGraphRows
import Tait.NanotubeNormalize

namespace Tait.Nanotube.GraphRows
open Tait.Nanotube Tait.Nanotube.Connectivity

/-- Independent edge labels of a north cap. A pole stores its cut and its
cyclic edges. A belt adds its new cut and its cyclic edges. Every named
edge has exactly one stored colour, including each shared cut edge. -/
inductive CapEdges where
  | north (cut circuit : Word)
  | belt (earlier : CapEdges) (cut circuit : Word)
  deriving DecidableEq

def CapEdges.boundary : CapEdges → Word
  | .north cut _ | .belt _ cut _ => cut

def CapEdges.edgeCount : CapEdges → Nat
  | .north v e => v.length+e.length
  | .belt g v e => g.edgeCount+v.length+e.length

/-- Cubic propriety on every pole and belt vertex. Each belt reads its top
spokes from the preceding cap's terminal cut. -/
inductive ProperCap (w : Nat) : Nat → CapEdges → Prop
  | pole {v e : Word} (width : v.length=w) (ring : ProperCircuit v e) :
      ProperCap w 0 (.north v e)
  | belt {L : Nat} {g : CapEdges} {v e : Word} (prior : ProperCap w L g)
      (width : v.length=w) (ring : ProperCircuit (stripSpokes (L%2==0) g.boundary v) e) :
      ProperCap w (L+1) (.belt g v e)

theorem ProperCap.width {w L : Nat} {g : CapEdges} (h : ProperCap w L g) : g.boundary.length=w := by
  cases h <;> assumption

theorem ProperCap.count {w L : Nat} {g : CapEdges} (h : ProperCap w L g) :
    g.edgeCount = 2*w + (3*w)*L := by
  induction h with
  | pole width ring =>
    obtain ⟨_,h⟩ := ring
    simp only [CapEdges.edgeCount,Nat.mul_zero,Nat.add_zero,←h.length_eq,width]
    omega
  | @belt L g v e prior width ring ih =>
    obtain ⟨_,h⟩ := ring
    have le := stripSpokes_length (L%2==0) g.boundary v (prior.width.trans width.symm)
    simp only [CapEdges.edgeCount,←h.length_eq,le,prior.width,width,ih,Nat.mul_succ]
    omega

structure EdgeColoring where
  cap : CapEdges
  south : Word
  deriving DecidableEq

def IsProper (w L : Nat) (accept : Word → Bool) (g : EdgeColoring) : Prop :=
  ProperCap w L g.cap ∧ ProperCircuit g.cap.boundary g.south ∧ accept g.cap.boundary=true

theorem IsProper.edge_count {w L : Nat} {accept : Word → Bool} {g : EdgeColoring}
    (h : IsProper w L accept g) : g.cap.edgeCount + g.south.length = (3*w)*(L+1) := by
  obtain ⟨cap,⟨_,south⟩,_⟩ := h
  rw [cap.count,←south.length_eq,cap.width,Nat.mul_succ]
  omega

/-- Forget seeds, residues and matching masks. Retain the physical cut and
circuit-edge colours in row order. -/
def decodeCap : Nat → Word → Code → Option CapEdges
  | 0,v,[p] => some (.north v (ringEdges v.length p))
  | L+1,v,p::xs => (decodeCap L p.upper xs).map fun earlier =>
      .belt earlier v (ringEdges (p.upper.length+v.length) p)
  | _,_,_ => none

def decode (L : Nat) : Code → Option EdgeColoring
  | [] => none
  | p::xs => (decodeCap L p.upper xs).map fun cap => ⟨cap,ringEdges p.upper.length p⟩

theorem cap_sound (w L : Nat) {v : Word} (width : v.length=w) {x : Code} (hx : x∈codes L v) :
    ∃ g, decodeCap L v x=some g ∧ ProperCap w L g ∧ g.boundary=v := by
  induction L generalizing v x with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,rfl,.pole width ⟨p.seed,(pole_local hp).2⟩,rfl⟩
  | succ L ih =>
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hm
    obtain ⟨a,run,cap,hu⟩ := ih ((belt_local hp).1.trans width) hxs
    refine ⟨.belt a v (ringEdges (p.upper.length+v.length) p),by simp [decodeCap,run],.belt cap width ?_,rfl⟩
    rw [hu]
    exact ⟨p.seed,(belt_local hp).2⟩

theorem cap_complete {w L : Nat} {g : CapEdges} (h : ProperCap w L g) :
    ∃ x∈codes L g.boundary, decodeCap L g.boundary x=some g := by
  induction h with
  | pole width ring =>
    obtain ⟨p,hp,_,pe⟩ := encode_pole true ring
    exact ⟨[p],List.mem_map.mpr ⟨p,hp,rfl⟩,by simp [decodeCap,CapEdges.boundary,pe]⟩
  | @belt L g v e prior width ring ih =>
    obtain ⟨p,hp,pu,pe⟩ := encode_belt _ (prior.width.trans width.symm) ring
    obtain ⟨xs,hxs,run⟩ := ih
    exact ⟨p::xs,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨xs,pu ▸ hxs,rfl⟩⟩,
      by
        change (decodeCap L p.upper xs).map (fun a =>
          CapEdges.belt a v (ringEdges (p.upper.length+v.length) p)) = some (CapEdges.belt g v e)
        simp [pu,run,pe]⟩

theorem cap_injective (w L : Nat) (hw : 0<w) {v : Word} (width : v.length=w)
    {x y : Code} (hx : x∈codes L v) (hy : y∈codes L v) (equal : decodeCap L v x=decodeCap L v y) :
    x=y := by
  have nonempty : v≠[] := fun hh => by rw [hh] at width; simp at width; omega
  induction L generalizing v x y with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    simp only [decodeCap,Option.some.injEq,CapEdges.north.injEq,true_and] at equal
    exact congrArg (fun t => [t]) (pole_unique nonempty hp hq rfl equal.symm)
  | succ L ih =>
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hm
    obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp hy
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hm
    have pw := (belt_local hp).1.trans width
    have qw := (belt_local hq).1.trans width
    obtain ⟨a,ar,_,au⟩ := cap_sound w L pw hxs
    obtain ⟨b,br,_,bu⟩ := cap_sound w L qw hys
    simp only [decodeCap,ar,br,Option.map_some,Option.some.injEq,CapEdges.belt.injEq,
      true_and] at equal
    obtain ⟨rfl,ee⟩ := equal
    have pu := au.symm.trans bu
    have t := belt_unique nonempty hp hq pu rfl ee.symm
    subst q
    have un : p.upper≠[] := fun h => by rw [h] at pw; simp at pw; omega
    exact congrArg (p::·) (ih pw hxs hys (ar.trans br.symm) un)

theorem sound (w L : Nat) (accept : Word → Bool) {x : Code} (hx : x∈closedCodes w L accept) :
    ∃ g, decode L x=some g ∧ IsProper w L accept g := by
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hx
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hm
  obtain ⟨width,sec⟩ := ends_good hp
  obtain ⟨a,ar,cap,cut⟩ := cap_sound w L width hxs
  refine ⟨⟨a,ringEdges p.upper.length p⟩,by simp [decode,ar],cap,?_,?_⟩
  · change ProperCircuit a.boundary _
    rw [cut]
    exact ⟨p.seed,(pole_local (poleEnd_image hp)).2⟩
  · change accept a.boundary=true
    rwa [cut]

theorem complete {w L : Nat} {accept : Word → Bool} {g : EdgeColoring} (h : IsProper w L accept g) :
    ∃ x∈closedCodes w L accept, decode L x=some g := by
  obtain ⟨cap,south,sec⟩ := h
  obtain ⟨p,hp,pu,pe⟩ := encode_pole false south
  obtain ⟨xs,hxs,ar⟩ := cap_complete cap
  have he : p∈ends w accept := List.mem_flatMap.mpr
    ⟨g.cap.boundary,List.mem_filter.mpr ⟨(mem_words _ _).mpr cap.width,sec⟩,hp⟩
  exact ⟨p::xs,List.mem_flatMap.mpr ⟨p,he,List.mem_map.mpr ⟨xs,pu ▸ hxs,rfl⟩⟩,
    by simp [decode,pu,ar,pe]⟩

theorem injective (w L : Nat) (hw : 0<w) (accept : Word → Bool) {x y : Code}
    (hx : x∈closedCodes w L accept) (hy : y∈closedCodes w L accept) (equal : decode L x=decode L y) :
    x=y := by
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hx
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hm
  obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp hy
  obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hm
  have pw := (ends_good hp).1
  have qw := (ends_good hq).1
  obtain ⟨a,ar,_,au⟩ := cap_sound w L pw hxs
  obtain ⟨b,br,_,bu⟩ := cap_sound w L qw hys
  simp only [decode,ar,br,Option.map_some,Option.some.injEq,EdgeColoring.mk.injEq] at equal
  obtain ⟨rfl,ee⟩ := equal
  have up := au.symm.trans bu
  have un : p.upper≠[] := fun h => by rw [h] at pw; simp at pw; omega
  have qP := poleEnd_image hq
  rw [←up] at qP ee
  have t := pole_unique un (poleEnd_image hp) qP rfl ee.symm
  subst q
  exact congrArg (p::·) (cap_injective w L hw pw hxs hys (ar.trans br.symm))

/-- At every length and positive width the ordered codes and the proper
edge assignments are in bijection. No finite sampling or enumeration
completeness assumption enters the proof. -/
theorem edge_coloring_bijection (w L : Nat) (hw : 0<w) (accept : Word → Bool) :
    (∀ x∈closedCodes w L accept, ∃ g, decode L x=some g ∧ IsProper w L accept g) ∧
    (∀ g, IsProper w L accept g →
      ∃ x∈closedCodes w L accept, decode L x=some g ∧
        ∀ y∈closedCodes w L accept, decode L y=some g → y=x) := by
  refine ⟨fun _ h => sound w L accept h,?_⟩
  intro g hg
  obtain ⟨x,hx,dec⟩ := complete hg
  exact ⟨x,hx,dec,fun y hy dy => injective w L hw accept hy hx (dy.trans dec.symm)⟩

end Tait.Nanotube.GraphRows
