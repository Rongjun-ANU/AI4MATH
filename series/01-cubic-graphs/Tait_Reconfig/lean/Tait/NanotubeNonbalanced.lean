import Tait.NanotubeClosedConnectivity

namespace Tait.Nanotube.Connectivity
open Tait.Nanotube

def nonbalanced (v : Word) : Bool := Sector.monochromatic.accepts v || Sector.twoColors.accepts v
def mono (c : Color) : Word := [c,c,c,c,c,c]
def absent (c : Color) (v : Word) : Bool := !(v.contains c)

/-- Keep the matching of a colour absent from the cut. Give all spokes one
specified other colour. The retained ring matching determines the new ring. -/
def fillMonoTest (tiles : Word → List Tile) : Bool :=
  (words 6).all fun v => colors.all fun c => colors.all fun m =>
    !absent c v || decide (m=c) || (tiles v).all fun p =>
      absent c p.upper && (tiles (mono m)).any fun q =>
        decide (q.upper=mono m) && (p.marks.atColor c == q.marks.atColor c)

private theorem fillMono_sound {tiles : Word → List Tile} (test : fillMonoTest tiles=true)
    {v : Word} (hv : v.length=6) {c m : Color} (av : absent c v=true) (ne : m≠c)
    {p : Tile} (hp : p∈tiles v) :
    absent c p.upper=true ∧ ∃ q∈tiles (mono m), q.upper=mono m ∧
      p.marks.atColor c=q.marks.atColor c := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp test _ ((mem_words _ _).mpr hv)) _ (mem_colors c)) _ (mem_colors m)
  simp only [av, Bool.not_true, decide_eq_false ne,Bool.false_or] at h
  simpa [and_assoc] using List.all_eq_true.mp h _ hp

private theorem monoPoleTest (n : Bool) : fillMonoTest (poleTiles n)=true := by
  cases n <;> native_decide
private theorem monoBeltTest (f : Bool) : fillMonoTest (beltTiles f)=true := by
  cases f <;> native_decide

private theorem findAbsentTest : (words 6).all (fun v => !nonbalanced v || colors.any (fun c => absent c v)) = true := by
  decide +kernel

theorem mono_cap (L : Nat) {v : Word} (hv : v.length=6) {m c : Color} (hc : absent c v=true)
    (hne : m≠c) {x : Code} (hm : x∈codes L v) :
    ∃ y∈codes L (mono m), agree c x y=true := by
  induction L generalizing v x with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    obtain ⟨_,q,hq,_,ha⟩ := fillMono_sound (monoPoleTest true) hv hc hne hp
    exact ⟨[q],List.mem_map.mpr ⟨q,hq,rfl⟩,by simp [agree,ha]⟩
  | succ L ih =>
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp hm
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp ht
    obtain ⟨abs,q,hq,qu,ha⟩ := fillMono_sound (monoBeltTest _) hv hc hne hp
    obtain ⟨ys,hys,hy⟩ := ih ((tile_belt _ _ _ hp).length_eq.trans hv) abs hxs
    exact ⟨q::ys,List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨ys,qu ▸ hys,rfl⟩⟩,
      by simp [agree,ha,hy]⟩

def UniformClosed (L : Nat) (m : Color) (x : Code) : Prop :=
  ∃ p∈poleTiles false (mono m), ∃ xs∈codes L (mono m), p.upper=mono m ∧ x=p::xs

theorem UniformClosed.mem {L : Nat} {m : Color} {x : Code} (h : UniformClosed L m x) :
    x∈closedCodes 6 L nonbalanced := by
  obtain ⟨p,hp,xs,hxs,hu,rfl⟩ := h
  have he : p∈ends 6 nonbalanced := List.mem_flatMap.mpr
    ⟨mono m,List.mem_filter.mpr ⟨(mem_words _ _).mpr rfl, by cases m <;> decide⟩,hp⟩
  exact List.mem_flatMap.mpr ⟨p,he,List.mem_map.mpr ⟨xs,hu ▸ hxs,rfl⟩⟩

private theorem make_uniform {L : Nat} {v : Word} {p : Tile} {xs : Code} (width : v.length=6)
    (hp : p∈poleTiles false v) (hxs : xs∈codes L v) {c m : Color}
    (hc : absent c v=true) (hne : m≠c) :
    ∃ z, UniformClosed L m z ∧ swap (p::xs) z=true := by
  obtain ⟨q,hm,ha⟩ := mono_cap L width hc hne hxs
  obtain ⟨_,t,ht,hu,hh⟩ := fillMono_sound (monoPoleTest false) width hc hne hp
  exact ⟨t::q,⟨t,ht,q,hm,hu,rfl⟩,List.any_eq_true.mpr ⟨c,mem_colors _, by simp [agree,hh,ha]⟩⟩

private theorem red_path {L : Nat} {x : Code} (hx : x∈closedCodes 6 L nonbalanced) :
    ∃ y, UniformClosed L .red y ∧ Joined (fun z => z∈closedCodes 6 L nonbalanced) x y := by
  obtain ⟨p,he,hm⟩ := List.mem_flatMap.mp hx
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hm
  obtain ⟨width,sec⟩ := ends_good he
  have A := List.all_eq_true.mp findAbsentTest _ ((mem_words _ _).mpr width)
  simp only [sec, Bool.not_true, Bool.false_or, List.any_eq_true] at A
  obtain ⟨c,_,hc⟩ := A
  by_cases red : Color.red=c
  · subst c
    obtain ⟨z,hz,move⟩ := make_uniform width (poleEnd_image he) hxs hc (by decide : Color.green ≠ Color.red)
    have mid := hz.mem
    obtain ⟨t,ht,ys,hy,_,rfl⟩ := hz
    obtain ⟨y,Y,second⟩ := make_uniform (v:=mono .green) rfl ht hy
      (by decide : absent .blue (mono .green)=true) (by decide : Color.red ≠ Color.blue)
    exact ⟨y,Y,.trans (.edge ⟨hx,mid,move⟩) (.edge ⟨mid,Y.mem,second⟩)⟩
  · obtain ⟨y,Y,move⟩ := make_uniform width (poleEnd_image he) hxs hc red
    exact ⟨y,Y,.edge ⟨hx,Y.mem,move⟩⟩

def sameMonoTest (tiles : Word → List Tile) : Bool :=
  let ts := tiles (mono .red)
  ts.all fun p => decide (p.upper=mono .red) && ts.all fun q => p.marks.red==q.marks.red

private theorem sameMono_sound {tiles : Word → List Tile} (test : sameMonoTest tiles=true)
    {p q : Tile} (hp : p∈tiles (mono .red)) (hq : q∈tiles (mono .red)) :
    p.upper=mono .red ∧ p.marks.atColor .red=q.marks.atColor .red := by
  have h := List.all_eq_true.mp test _ hp
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1, by simpa [Marks.atColor] using List.all_eq_true.mp h.2 _ hq⟩

private theorem samePole (n : Bool) : sameMonoTest (poleTiles n)=true := by cases n <;> decide +kernel
private theorem sameBelt (f : Bool) : sameMonoTest (beltTiles f)=true := by cases f <;> decide +kernel

private theorem red_agree (L : Nat) {x y : Code} (hx : x∈codes L (mono .red)) (hy : y∈codes L (mono .red)) :
    agree .red x y=true := by
  induction L generalizing x y with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    simp [agree,(sameMono_sound (samePole true) hp hq).2]
  | succ L ih =>
    obtain ⟨p,hp,tx⟩ := List.mem_flatMap.mp hx
    obtain ⟨q,hq,ty⟩ := List.mem_flatMap.mp hy
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp tx
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp ty
    obtain ⟨pu,pm⟩ := sameMono_sound (sameBelt _) hp hq
    have qu := (sameMono_sound (sameBelt _) hq hp).1
    simp only [agree,pm,BEq.rfl,Bool.true_and]
    exact ih (pu ▸ hxs) (qu ▸ hys)

theorem sixfold_nonbalanced_connected (L : Nat) (x y : Code)
    (hx : x∈closedCodes 6 L nonbalanced) (hy : y∈closedCodes 6 L nonbalanced) :
    Joined (fun z => z∈closedCodes 6 L nonbalanced) x y := by
  obtain ⟨a,va,pa⟩ := red_path hx
  obtain ⟨b,vb,pb⟩ := red_path hy
  have ma := va.mem
  have mb := vb.mem
  obtain ⟨p,hp,xs,hxs,_,rfl⟩ := va
  obtain ⟨q,hq,ys,hys,_,rfl⟩ := vb
  have hswap : swap (p::xs) (q::ys)=true :=
    List.any_eq_true.mpr ⟨.red,mem_colors _,by simp [agree,(sameMono_sound (samePole false) hp hq).2,red_agree L hxs hys]⟩
  exact .trans pa (.trans (.edge ⟨ma,mb,hswap⟩) (.symm pb))

end Tait.Nanotube.Connectivity
