import Tait.NanotubeClosedConnectivity
import Tait.NanotubeWitness

namespace Tait.Nanotube.Connectivity
open Tait.Nanotube

inductive Shape where
  | pole (north : Bool)
  | belt (forward : Bool)

structure Frame where
  lower : Word
  part : Tile

def Shape.tiles : Shape → Word → List Tile
  | .pole north => poleTiles north
  | .belt forward => beltTiles forward

def Shape.ports (s : Shape) (a b : Frame) : Option (List Port) :=
  match s with
  | .pole north => some (polePorts north (a.lower.zip b.lower))
  | .belt f => beltPorts f (a.part.upper.zip b.part.upper) (a.lower.zip b.lower)

/-- Replay two actual edge-colour records with their recorded starting
edges. A failure to close either circuit rejects the pair. -/
def localStats (s : Shape) (a b : Frame) : Option PairCounts := do
  let input ← s.ports a b
  let seed := (a.part.seed,b.part.seed)
  let (last,x) ← runRing input seed
  if last = seed then some x else none

def replayCap : Nat → Word → Word → Code → Code → Option PairCounts
  | 0, a,b,[p],[q] => localStats (.pole true) ⟨a,p⟩ ⟨b,q⟩
  | L+1,a,b,p::xs,q::ys => do
    let pre ← replayCap L p.upper q.upper xs ys
    let belt ← localStats (.belt (L%2==0)) ⟨a,p⟩ ⟨b,q⟩
    return pre.plus belt
  | _,_,_,_,_ => none

def replayClosed (L : Nat) : Code → Code → Option PairCounts
  | p::xs,q::ys => do
    let pre ← replayCap L p.upper q.upper xs ys
    let south ← localStats (.pole false) ⟨p.upper,p⟩ ⟨q.upper,q⟩
    return pre.plus south
  | _,_ => none

def allSix (v : Word) : Bool :=
  Sector.monochromatic.accepts v || Sector.twoColors.accepts v || Sector.balanced.accepts v

def frames (w : Nat) (ac : Word → Bool) (s : Shape) : List Frame :=
  ((words w).filter ac).flatMap fun v => (s.tiles v).map (Frame.mk v)

def framePairCheck (s : Shape) (a b : Frame) : Bool :=
  match localStats s a b with
  | none => false
  | some x =>
    decide (residueOf x.positiveA = a.part.offset) && decide (residueOf x.positiveB = b.part.offset) &&
    (!(colors.any fun c => a.part.marks.atColor c == b.part.marks.atColor c) || x.branches==0)

def alignmentCheck (w : Nat) (ac : Word → Bool) (s : Shape) : Bool :=
  let rows := frames w ac s
  rows.all fun a => rows.all (framePairCheck s a)

def localProperties (s : Shape) (a b : Frame) (x : PairCounts) : Prop :=
  localStats s a b=some x ∧ residueOf x.positiveA=a.part.offset ∧
    residueOf x.positiveB=b.part.offset ∧
    ∀ c : Color, a.part.marks.atColor c=b.part.marks.atColor c → x.branches=0

theorem mem_frames {w : Nat} {ac : Word → Bool} {s : Shape} {v : Word} {p : Tile}
    (width : v.length=w) (ok : ac v=true) (hp : p∈s.tiles v) : ⟨v,p⟩∈frames w ac s :=
  List.mem_flatMap.mpr ⟨v,List.mem_filter.mpr ⟨(mem_words _ _).mpr width,ok⟩,
    List.mem_map.mpr ⟨p,hp,rfl⟩⟩

theorem alignmentCheck_sound {w : Nat} {ac : Word → Bool} {s : Shape}
    (checked : alignmentCheck w ac s=true) {a b : Frame}
    (ha : a∈frames w ac s) (hb : b∈frames w ac s) : ∃ x, localProperties s a b x := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked a ha) b hb
  cases hx : localStats s a b with
  | none => simp [framePairCheck,hx] at h
  | some x =>
    simp only [framePairCheck,hx,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨x,hx,h.1.1,h.1.2,?_⟩
    intro c hc
    have hit : colors.any (fun d => a.part.marks.atColor d == b.part.marks.atColor d) = true :=
      List.any_eq_true.mpr ⟨c,mem_colors _,by simp [hc]⟩
    simpa [hit] using h.2

theorem localRun_of_stats {s : Shape} {a b : Frame} {x : PairCounts}
    (h : localStats s a b=some x) :
    ((s.ports a b).bind fun ports => runRing ports (a.part.seed,b.part.seed)) =
      some ((a.part.seed,b.part.seed),x) := by
  cases hp : s.ports a b with
  | none => simp [localStats,hp] at h
  | some ps =>
    cases hr : runRing ps (a.part.seed,b.part.seed) with
    | none => simp [localStats,hp,hr] at h
    | some out =>
      obtain ⟨last,cost⟩ := out
      by_cases he : last=(a.part.seed,b.part.seed)
      · simp [localStats,hp,hr,he] at h
        simp [hr,he,h]
      · simp [localStats,hp,hr,he] at h

structure FamilyAlignment (w : Nat) (ac : Word → Bool) : Prop where
  checks : ∀ s, alignmentCheck w ac s=true
  sectors : ∀ f, sectorCheck w f ac=true

private theorem fst_words {a b : Word} (h : a.length=b.length) : firstWord (a.zip b)=a :=
  List.map_fst_zip (by omega)
private theorem snd_words {a b : Word} (h : a.length=b.length) : secondWord (a.zip b)=b :=
  List.map_snd_zip (by omega)

private theorem pole_good (n : Bool) (v : Word) (p : Tile) (hp : p∈poleTiles n v) :
    PoleFilling n v p.offset := by
  apply (poleOffsets_spec _ _ _).mp
  rw [← poleTiles_offsets]
  exact List.mem_map.mpr ⟨p,hp,rfl⟩

private theorem pole_align {n : Bool} {a b : Word} {p q : Tile} {x : PairCounts}
    (len : a.length=b.length) (hp : p∈poleTiles n a) (hq : q∈poleTiles n b)
    (H : localProperties (.pole n) ⟨a,p⟩ ⟨b,q⟩ x) : PairedPole n (a.zip b) x := by
  refine ⟨⟨(p.seed,q.seed),?_⟩,?_,?_⟩
  · exact localRun_of_stats H.1
  · rw [fst_words len,H.2.1]; exact pole_good _ _ _ hp
  · rw [snd_words len,H.2.2.1]; exact pole_good _ _ _ hq

private theorem belt_align {f : Bool} {a b : Word} {p q : Tile} {x : PairCounts}
    (len : a.length=b.length) (hp : p∈beltTiles f a) (hq : q∈beltTiles f b)
    (H : localProperties (.belt f) ⟨a,p⟩ ⟨b,q⟩ x) :
    PairedBelt f (p.upper.zip q.upper) (a.zip b) x := by
  have a' := tile_belt _ _ _ hp
  have b' := tile_belt _ _ _ hq
  have upper := a'.length_eq.trans (len.trans b'.length_eq.symm)
  refine ⟨⟨(p.seed,q.seed),localRun_of_stats H.1⟩,?_,?_⟩
  · rw [fst_words len,fst_words upper,H.2.1]; exact a'
  · rw [snd_words len,snd_words upper,H.2.2.1]; exact b'

structure CountsFor (x y : Code) (cost : PairCounts) : Prop where
  first : residueOf cost.positiveA = residue x
  second : residueOf cost.positiveB = residue y
  zeroIfFixed : ∀ c, agree c x y=true → cost.branches=0

private theorem countsCons {x y : Code} {p q : Tile} {a b : PairCounts} {f : Shape} {u v : Word}
    (one : CountsFor x y a) (two : localProperties f ⟨u,p⟩ ⟨v,q⟩ b) :
    CountsFor (p::x) (q::y) (a.plus b) := by
  refine ⟨?_,?_,?_⟩
  · simp only [PairCounts.plus,residueOf_add,residue,one.first,two.2.1]
  · simp only [PairCounts.plus,residueOf_add,residue,one.second,two.2.2.1]
  · intro c hc
    simp only [agree,Bool.and_eq_true,beq_iff_eq] at hc
    simp only [PairCounts.plus,one.zeroIfFixed c hc.2,two.2.2.2 c hc.1]

theorem alignCap (w L : Nat) (ac : Word → Bool) (family : FamilyAlignment w ac)
    (a b : Word) (wa : a.length=w) (wb : b.length=w) (aa : ac a=true) (ab : ac b=true)
    (x y : Code) (hx : x∈codes L a) (hy : y∈codes L b) :
    ∃ cost, replayCap L a b x y=some cost ∧ PairedCap w L (a.zip b) cost ∧ CountsFor x y cost := by
  induction L generalizing a b x y with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    obtain ⟨d,H⟩ := alignmentCheck_sound (family.checks (.pole true))
      (mem_frames wa aa hp) (mem_frames wb ab hq)
    refine ⟨d,H.1,.north (by simp [wa,wb]) (pole_align (wa.trans wb.symm) hp hq H),?_⟩
    refine ⟨by simpa [residue] using H.2.1,by simpa [residue] using H.2.2.1,?_⟩
    intro c hh
    exact H.2.2.2 c (by simpa [agree] using hh)
  | succ L ih =>
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp hx
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp ht
    obtain ⟨q,hq,ht⟩ := List.mem_flatMap.mp hy
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp ht
    obtain ⟨d,H⟩ := alignmentCheck_sound (family.checks (.belt (L%2==0)))
      (mem_frames wa aa hp) (mem_frames wb ab hq)
    obtain ⟨pre,preRun,cap,stats⟩ := ih _ _
      ((tile_belt _ _ _ hp).length_eq.trans wa) ((tile_belt _ _ _ hq).length_eq.trans wb)
      (sectorCheck_sound (family.sectors _) wa aa hp) (sectorCheck_sound (family.sectors _) wb ab hq)
      _ _ hxs hys
    exact ⟨pre.plus d,by simp [replayCap,preRun,H.1],
      .belt cap (belt_align (wa.trans wb.symm) hp hq H),countsCons stats H⟩

/-- Simultaneously replay any two given codes, preserving their actual seeds
and ordered seams, and translate the resulting counts into the paired model. -/
theorem alignClosed (w L : Nat) (ac : Word → Bool) (family : FamilyAlignment w ac)
    (s t : Sector) {x y : Code} (hx : x∈closedCodes w L s.accepts) (hy : y∈closedCodes w L t.accepts)
    (acceptA : ∀ p∈ends w s.accepts, ac p.upper=true)
    (acceptB : ∀ q∈ends w t.accepts, ac q.upper=true) :
    ∃ cost, replayClosed L x y=some cost ∧ PairedTube w L s t cost ∧ CountsFor x y cost := by
  obtain ⟨p,ep,hpx⟩ := List.mem_flatMap.mp hx
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hpx
  obtain ⟨q,eq,hqy⟩ := List.mem_flatMap.mp hy
  obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hqy
  obtain ⟨wa,sa⟩ := ends_good ep
  obtain ⟨wb,sb⟩ := ends_good eq
  have ha := poleEnd_image ep
  have hb := poleEnd_image eq
  obtain ⟨d,H⟩ := alignmentCheck_sound (family.checks (.pole false))
    (mem_frames wa (acceptA _ ep) ha) (mem_frames wb (acceptB _ eq) hb)
  obtain ⟨pre,preRun,cap,stats⟩ := alignCap w L ac family _ _ wa wb (acceptA _ ep) (acceptB _ eq)
    _ _ hxs hys
  have len := wa.trans wb.symm
  exact ⟨pre.plus d,by simp [replayClosed,preRun,H.1],
    ⟨p.upper.zip q.upper,pre,d,by rwa [fst_words len],by rwa [snd_words len],
     cap,pole_align len ha hb H,rfl⟩,countsCons stats H⟩

end Tait.Nanotube.Connectivity
