/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.SpatialAtlas
import JFlat.Cellular
import JFlat.FixedCheck
import JFlat.RimCheck

namespace JFlat.Disk.Spherical.Fixed
open Radial Rays

structure Common (w : Web) (a : Table) (ts : Web) (d : Grid) (s : Soup) (n : Nat) : Prop where
  spatial : Spatial a ts d s
  planes_ok : supports a (planes w) ts = true
  height : 2 ≤ n
  limit : n ≤ 64
  below : ∀ i ∈ d.graph.nodes, (d.cell i).hi ≤ n
  strip : ∀ i ∈ outer d n, ((d.cell i).keys.length = 2 ∧ (d.cell i).lo+1 = n) ∧
    ∃ e ∈ edges w, (e,d.owner i) ∈ s.top
  onto : ∀ v ∈ s.top, v.1 ∈ edges w ∧ ∃ i ∈ outer d n, d.owner i = v.2
  labels_ok : ∀ e ∈ edges w,
    joinsEdge (endpoints w e) ((tagged d s (outer d n) e).map (part a d)) = true

theorem alignment {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : Nat}
    (H : Spatial a ts d s) (ok : supports a (planes w) ts = true)
    (h : collar w a d s n = true) : Common w a ts d s n := by
  simp only [collar,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true,List.contains_iff_mem,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨l,u⟩,b⟩,v⟩,t⟩,z⟩ := h
  exact ⟨H,ok,l,u,b,v,t,z⟩

variable {w : Web} {p : Path} {ps : List Path} {b : Bool}

abbrev coords (A : Atlas w p) := table w A.globe.net
abbrev top (A : Atlas w p) := A.globe.floors.length + 1

structure Aligned (A : Atlas w p) : Prop where
  placed : A.Placed
  common : Common w (coords A) A.tiles A.grid A.sheets (top A)
  incidence : preserves A.grid A.sheets p = true

theorem align_of_checks (A : Atlas w p) (h : A.Placed)
    (v : allFixed = true) (u : allRims = true) (hw : (w,ps) ∈ jobs) (hp : p ∈ ps) :
    Aligned A := by
  have mem : (w,input w p) ∈ sources.eraseDups :=
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨(w,ps),hw,List.mem_map.mpr ⟨p,hp,rfl⟩⟩)
  have r := List.all_eq_true.mp v _ mem
  dsimp only at r
  rw [net_of_render A.rendered] at r
  have k : fits w A.globe.net = true := r
  obtain ⟨q,j⟩ := Bool.and_eq_true_iff.mp k
  have t : rimTest w p = true := List.all_eq_true.mp (List.all_eq_true.mp u _ hw) p hp
  rw [rimTest,A.checked.made] at t
  exact ⟨h,alignment ⟨j,h.cells,h.vertices⟩ q (Bool.and_eq_true_iff.mp t).1,
    (Bool.and_eq_true_iff.mp t).2⟩

theorem marked_aligned (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) :
    ∃ A : Atlas w p, Aligned A := by
  obtain ⟨A,h⟩ := marked_placement hw hp
  exact ⟨A,align_of_checks A h fixed_replay rims_replay
    (List.mem_append_left _ (List.mem_map.mpr ⟨(w,b),hw,rfl⟩)) hp⟩

theorem extra_aligned (hw : (w,ps) ∈ extra) (hp : p ∈ ps) :
    ∃ A : Atlas w p, Aligned A := by
  obtain ⟨A,h⟩ := extra_placement hw hp
  exact ⟨A,align_of_checks A h fixed_replay rims_replay (List.mem_append_right _ hw) hp⟩

end JFlat.Disk.Spherical.Fixed
