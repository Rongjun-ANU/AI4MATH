import Tait.NanotubeAlignment
namespace Tait.Nanotube.Connectivity
open Tait.Nanotube
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checkFrames (s : Shape) : alignmentCheck 6 allSix s=true := by
  cases s with
  | pole north => cases north <;> native_decide
  | belt forward => cases forward <;> native_decide

theorem family6 : FamilyAlignment 6 allSix := by
  refine ⟨checkFrames,?_⟩
  intro f
  cases f <;> native_decide

private theorem endsCheck : (ends 6 Sector.all.accepts).all (fun p => allSix p.upper) = true := by
  decide +kernel

theorem endsPermitted6 (s : Sector) {p : Tile} (hp : p∈ends 6 s.accepts) : allSix p.upper=true := by
  obtain ⟨v,hm,ht⟩ := List.mem_flatMap.mp hp
  have hw := (List.mem_filter.mp hm).1
  exact List.all_eq_true.mp endsCheck _ (List.mem_flatMap.mpr ⟨v,List.mem_filter.mpr ⟨hw,rfl⟩,ht⟩)

theorem alignClosed6 (L : Nat) (s t : Sector) {x y : Code}
    (hx : x∈closedCodes 6 L s.accepts) (hy : y∈closedCodes 6 L t.accepts) :
    ∃ cost, replayClosed L x y=some cost ∧ PairedTube 6 L s t cost ∧ CountsFor x y cost :=
  alignClosed 6 L allSix family6 s t hx hy (fun _ => endsPermitted6 s) (fun _ => endsPermitted6 t)

end Tait.Nanotube.Connectivity
