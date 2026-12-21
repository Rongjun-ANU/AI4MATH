/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.GridSound
import JFlat.MarkedAtlas
import JFlat.GridCheck
import JFlat.FanCheck
import JFlat.CornerCheck

namespace JFlat.Disk.Spherical
variable {w : Web} {p : Path} {ps : List Path} {b : Bool}

theorem net_of_render {g : Globe} (h : render w p = some g) :
    (Rays.input w p).bind mesh = some g.net := by
  have k : (Rays.input w p).bind mesh = foundation w p := by
    cases p with
    | nil => rfl
    | cons a t =>
      by_cases e : a.r.length = 1 <;> simp [Rays.input,foundation,e]
  rw [k]
  cases f : foundation w p with
  | none => simp [render,f] at h
  | some m =>
    by_cases v : m.verified = true
    · cases d : start m w p with
      | none => simp [render,guard,f,v,d] at h
      | some t =>
        cases q : walk m w t p with
        | none => simp [render,guard,f,v,d,q] at h
        | some l =>
          simp [render,guard,f,v,d,q] at h
          subst g
          rfl
    · simp [render,guard,f,v] at h
      contradiction

namespace Atlas

abbrev table (A : Atlas w p) := Rays.propose A.globe.net
abbrev grid (A : Atlas w p) := Radial.build A.globe
abbrev tiles (A : Atlas w p) := Rays.tiles A.globe.net

structure Placed (A : Atlas w p) : Prop where
  separated : Rays.valid A.table A.tiles = true
  cells : Radial.Sound A.grid A.tiles A.sheets
  vertices : Radial.stars A.grid = true
  seams : A.grid.seams.Perm (A.sheets.seams.map (fun v => (labels v).mergeSort (· ≤ ·)))

theorem rendered (A : Atlas w p) : render w p = some A.globe := by
  have h := A.checked.made
  cases r : render w p with
  | none => simp [construct,r] at h
  | some g =>
    cases y : populate g p with
    | none => simp [construct,r,y] at h
    | some s =>
      simp [construct,r,y] at h
      exact congrArg some h.1

theorem of_checks (A : Atlas w p) (r : Rays.allFans = true) (f : Radial.allGrids = true)
    (stars : Radial.allStars = true)
    (hw : (w,ps) ∈ Rays.jobs) (hp : p ∈ ps) : A.Placed := by
  have src : Rays.input w p ∈ Rays.sources.eraseDups :=
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨(w,ps),hw,List.mem_map.mpr ⟨p,hp,rfl⟩⟩)
  have r' := List.all_eq_true.mp r _ src
  rw [net_of_render A.rendered] at r'
  have h := List.all_eq_true.mp (List.all_eq_true.mp f _ hw) p hp
  change Radial.check w p = true at h
  rw [Radial.check,A.checked.made] at h
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
  have z := List.all_eq_true.mp (List.all_eq_true.mp stars _ hw) p hp
  rw [A.rendered] at z
  exact ⟨r',Radial.sound u,z,of_decide_eq_true v⟩

end Atlas

theorem marked_placement (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) :
    ∃ A : Atlas w p, A.Placed := by
  obtain ⟨A⟩ := marked_atlas hw hp
  exact ⟨A,A.of_checks Rays.fans_replay Radial.grids_replay Radial.stars_replay
    (List.mem_append_left _ (List.mem_map.mpr ⟨(w,b),hw,rfl⟩)) hp⟩

theorem extra_placement (hw : (w,ps) ∈ extra) (hp : p ∈ ps) :
    ∃ A : Atlas w p, A.Placed := by
  obtain ⟨A⟩ := extra_atlas hw hp
  exact ⟨A,A.of_checks Rays.fans_replay Radial.grids_replay Radial.stars_replay
    (List.mem_append_right _ hw) hp⟩

end JFlat.Disk.Spherical
