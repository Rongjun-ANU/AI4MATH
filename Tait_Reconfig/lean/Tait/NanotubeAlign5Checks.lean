import Tait.NanotubeAlignment
namespace Tait.Nanotube.Connectivity
open Tait.Nanotube
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checkFrames (s : Shape) : alignmentCheck 5 fiveAdmissible s=true := by
  cases s with
  | pole north => cases north <;> native_decide
  | belt forward => cases forward <;> native_decide

theorem family5 : FamilyAlignment 5 fiveAdmissible := by
  refine ⟨checkFrames,?_⟩
  intro f
  cases f; exact sector5_false; exact sector5_true

private theorem endsCheck : (ends 5 Sector.all.accepts).all (fun p => fiveAdmissible p.upper) = true := by
  decide +kernel

theorem endsPermitted5 (s : Sector) {p : Tile} (hp : p∈ends 5 s.accepts) : fiveAdmissible p.upper=true := by
  obtain ⟨v,hm,ht⟩ := List.mem_flatMap.mp hp
  have hw := (List.mem_filter.mp hm).1
  exact List.all_eq_true.mp endsCheck _ (List.mem_flatMap.mpr ⟨v,List.mem_filter.mpr ⟨hw,rfl⟩,ht⟩)

theorem alignClosed5 (L : Nat) (s t : Sector) {x y : Code}
    (hx : x∈closedCodes 5 L s.accepts) (hy : y∈closedCodes 5 L t.accepts) :
    ∃ cost, replayClosed L x y=some cost ∧ PairedTube 5 L s t cost ∧ CountsFor x y cost :=
  alignClosed 5 L fiveAdmissible family5 s t hx hy (fun _ => endsPermitted5 s) (fun _ => endsPermitted5 t)

end Tait.Nanotube.Connectivity
