import Tait.NanotubeAlign6Checks
import Tait.NanotubeNonbalanced

namespace Tait.Nanotube.Connectivity
open Tait.Nanotube

theorem code_mono {w L : Nat} {a b : Word → Bool} (inc : ∀ v, a v=true → b v=true)
    {x : Code} (h : x∈closedCodes w L a) : x∈closedCodes w L b :=
  (end_mono (r:=residue x) inc ⟨h,rfl⟩).1

theorem code_all {w L : Nat} {s : Word → Bool} {x : Code} (h : x∈closedCodes w L s) :
    x∈closedCodes w L Sector.all.accepts := code_mono (fun _ _ => rfl) h

private theorem change_end {w : Nat} {old new : Word → Bool} {p : Tile}
    (origin : p∈ends w old) (ok : new p.upper=true) : p∈ends w new :=
  List.mem_flatMap.mpr ⟨p.upper,List.mem_filter.mpr
    ⟨(mem_words _ _).mpr (ends_good origin).1,ok⟩,poleEnd_image origin⟩

theorem sixfold_sector_split (L : Nat) (x : Code) :
    x∈closedCodes 6 L Sector.all.accepts ↔
      x∈closedCodes 6 L Sector.balanced.accepts ∨ x∈closedCodes 6 L nonbalanced := by
  constructor
  · intro h
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp ht
    have hAll := endsPermitted6 .all hp
    have disj : nonbalanced p.upper=true ∨ Sector.balanced.accepts p.upper=true := by
      simpa [nonbalanced,allSix,Bool.or_eq_true] using hAll
    rcases disj with h|h
    · right
      exact List.mem_flatMap.mpr ⟨p,change_end hp h,List.mem_map.mpr ⟨xs,hxs,rfl⟩⟩
    · left
      exact List.mem_flatMap.mpr ⟨p,change_end hp h,List.mem_map.mpr ⟨xs,hxs,rfl⟩⟩
  · rintro (h|h) <;> exact code_all h

theorem sixfold_nonbalanced_split (L : Nat) (x : Code) :
    x∈closedCodes 6 L nonbalanced ↔
      x∈closedCodes 6 L Sector.monochromatic.accepts ∨ x∈closedCodes 6 L Sector.twoColors.accepts := by
  constructor
  · intro h
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp ht
    have disj := (ends_good hp).2
    simp only [nonbalanced,Bool.or_eq_true] at disj
    rcases disj with h|h
    · left
      exact List.mem_flatMap.mpr ⟨p,change_end hp h,List.mem_map.mpr ⟨xs,hxs,rfl⟩⟩
    · right
      exact List.mem_flatMap.mpr ⟨p,change_end hp h,List.mem_map.mpr ⟨xs,hxs,rfl⟩⟩
  · rintro (h|h)
    · exact code_mono (b:=nonbalanced) (fun _ ha => by simp [nonbalanced,ha]) h
    · exact code_mono (b:=nonbalanced) (fun _ ha => by simp [nonbalanced,ha]) h

private theorem disjointCheck : (words 6).all (fun v => !(nonbalanced v && Sector.balanced.accepts v))=true := by
  decide +kernel

theorem sixfold_sector_disjoint (L : Nat) (x : Code) (hb : x∈closedCodes 6 L Sector.balanced.accepts)
    (hn : x∈closedCodes 6 L nonbalanced) : False := by
  obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hb
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hx
  obtain ⟨q,hq,hx⟩ := List.mem_flatMap.mp hn
  obtain ⟨ys,hys,heq⟩ := List.mem_map.mp hx
  cases List.cons.inj heq with
  | intro eq _ =>
    subst q
    have a := ends_good hp
    have b := ends_good hq
    have F := List.all_eq_true.mp disjointCheck _ ((mem_words _ _).mpr a.1)
    simp [a.2,b.2] at F

theorem sixfold_balanced_residue (k : Nat) (hk : 2≤k) {x : Code}
    (h : x∈closedCodes 6 (k-1) Sector.balanced.accepts) :
    residue x = if k%2=0 then 0 else 2 :=
  (sixfold_balanced_parity k hk _).mp
    (EndValid.filling (s:=.balanced) (fun _ _ hs => hs) ⟨h,rfl⟩)

theorem sixfold_nonbalanced_residue (k : Nat) (hk : 2≤k) {x : Code}
    (h : x∈closedCodes 6 (k-1) nonbalanced) : residue x=2 := by
  rcases (sixfold_nonbalanced_split _ _).mp h with mono|two
  · exact (sixfold_other_parity k hk .monochromatic (Or.inl rfl) _).mp
      (EndValid.filling (s:=.monochromatic) (fun _ _ hs => hs) ⟨mono,rfl⟩)
  · exact (sixfold_other_parity k hk .twoColors (Or.inr rfl) _).mp
      (EndValid.filling (s:=.twoColors) (fun _ _ hs => hs) ⟨two,rfl⟩)

end Tait.Nanotube.Connectivity
