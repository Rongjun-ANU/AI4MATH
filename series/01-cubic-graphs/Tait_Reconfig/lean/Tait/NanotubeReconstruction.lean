import Tait.NanotubeAlign5Checks
import Tait.NanotubeAlign6Checks

namespace Tait.Nanotube.Connectivity
open Tait.Nanotube

abbrev SinglePort := Color × Bool
def coord (left : Bool) (x : EdgePair) := if left then x.1 else x.2
def wordCoord (left : Bool) (x : PairedWord) : Word := x.map (coord left)
def portCoord (left : Bool) (p : Port) : SinglePort := (coord left p.1,p.2)
def signsCoord (left : Bool) (x : PairCounts) := if left then x.positiveA else x.positiveB

def runOne : List SinglePort → Color → Option (Color × Nat)
  | [], i => some (i,0)
  | (s,reverse)::tail, i => do
    let j ← third s i
    let (last,count) ← runOne tail j
    pure (last,(positive s i j != reverse).toNat+count)

theorem project_run (left : Bool) (ps : List Port) (seed last : EdgePair) (cost : PairCounts)
    (run : runRing ps seed=some (last,cost)) :
    runOne (ps.map (portCoord left)) (coord left seed) = some (coord left last,signsCoord left cost) := by
  induction ps generalizing seed last cost with
  | nil =>
    simp [runRing] at run
    obtain ⟨rfl,rfl⟩ := run
    cases left <;> rfl
  | cons sr ss ih =>
    obtain ⟨sp,rev⟩ := sr
    cases ha : third sp.1 seed.1 with
    | none => simp [runRing,ha] at run
    | some a =>
      cases hb : third sp.2 seed.2 with
      | none => simp [runRing,ha,hb] at run
      | some b =>
        cases ht : runRing ss (a,b) with
        | none => simp [runRing,ha,hb,ht] at run
        | some z =>
          obtain ⟨l,d⟩ := z
          simp [runRing,ha,hb,ht] at run
          obtain ⟨rfl,rfl⟩ := run
          have h := ih _ _ _ ht
          cases left <;> simp_all [List.map,portCoord,coord,signsCoord,runOne,PairCounts.plus,vertexCounts]

def weaveOne (forward : Bool) : Word → Word → Option (List SinglePort)
  | [],[] => some []
  | a::as,b::bs => (weaveOne forward as bs).map fun tail => (a,!forward)::(b,forward)::tail
  | _,_ => none

private theorem orient_coord (s f : Bool) (v : PairedWord) :
    wordCoord s (pairOrient f v) = orient f (wordCoord s v) := by
  cases v <;> cases f <;> simp [wordCoord,pairOrient,orient]

private theorem rotate_coord (s : Bool) (v : PairedWord) :
    wordCoord s (pairRotate v) = rotate (wordCoord s v) := by
  cases v <;> simp [wordCoord,pairRotate,rotate]

theorem project_weave (s f : Bool) (u v : PairedWord) :
    (Tait.Nanotube.weave f u v).map (List.map (portCoord s)) = weaveOne f (wordCoord s u) (wordCoord s v) := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a us ih =>
    cases v with
    | nil => rfl
    | cons b vs =>
      have h := ih vs
      cases H : Tait.Nanotube.weave f us vs with
      | none => simp [H,wordCoord] at h; simp [Tait.Nanotube.weave,wordCoord,weaveOne,H,←h, Option.map]
      | some t =>
        simp [H,wordCoord] at h
        simp [Tait.Nanotube.weave,wordCoord,weaveOne,H,←h,Option.map,portCoord]

def singlePorts : Shape → Word → Word → Option (List SinglePort)
  | .pole n, _, v => some (v.map fun a => (a,n))
  | .belt f, u, v => weaveOne f (orient f u) (rotate (orient f v))

def opened (sh : Shape) (u v : PairedWord) : Option (List Port) :=
  match sh with
  | .pole n => some (polePorts n v)
  | .belt f => beltPorts f u v

theorem project_open (s : Bool) (sh : Shape) (u v : PairedWord) :
    (opened sh u v).map (List.map (portCoord s)) = singlePorts sh (wordCoord s u) (wordCoord s v) := by
  cases sh with
  | pole n => simp [opened,singlePorts,polePorts,wordCoord,portCoord,List.map_map,Function.comp_def]
  | belt f => simp [opened,singlePorts,beltPorts,project_weave,rotate_coord,orient_coord]

def singleStats (s : Shape) (u v : Word) (seed : Color) : Option Nat := do
  let ps ← singlePorts s u v
  let (last,n) ← runOne ps seed
  if last=seed then some n else none

theorem selected_seed {sh : Shape} {u v : PairedWord} {seed : EdgePair} {d : PairCounts}
    (h : ((opened sh u v).bind fun ports => runRing ports seed)=some (seed,d)) (s : Bool) :
    singleStats sh (wordCoord s u) (wordCoord s v) (coord s seed) = some (signsCoord s d) := by
  cases H : opened sh u v with
  | none => simp [H] at h
  | some ps =>
    simp [H] at h
    have hp := project_open s sh u v
    simp [H] at hp
    simp [singleStats,← hp,project_run s ps seed seed d h]

def reconstructCheck (w : Nat) (ac : Word → Bool) (s : Shape) : Bool :=
  (frames w ac s).all fun f => colors.all fun seed =>
    match singleStats s f.part.upper f.lower seed with
    | none => true
    | some n => (s.tiles f.lower).any fun p => decide (p.upper=f.part.upper) &&
        decide (p.seed=seed) && decide (p.offset=residueOf n)

private theorem reconstruct_sound {w : Nat} {ac : Word → Bool} {s : Shape}
    (checked : reconstructCheck w ac s=true) {v : Word} (width : v.length=w) (ok : ac v=true)
    {f : Tile} (hf : f∈s.tiles v) {seed : Color} {n : Nat} (one : singleStats s f.upper v seed=some n) :
    ∃ p∈s.tiles v, p.upper=f.upper ∧ p.seed=seed ∧ p.offset=residueOf n := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked _ (mem_frames width ok hf)) _ (mem_colors seed)
  simp only [one,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  exact h

private theorem from_pole {n : Bool} {v : Word} {r : Residue} (h : PoleFilling n v r) :
    ∃ p∈poleTiles n v, p.upper=v ∧ p.offset=r := by
  have o := (poleOffsets_spec _ _ _).mpr h
  rw [←poleTiles_offsets] at o
  obtain ⟨p,hp,hr⟩ := List.mem_map.mp o
  refine ⟨p,hp,?_,hr⟩
  obtain ⟨seed,_,ht⟩ := List.mem_filterMap.mp hp
  cases h : polePath n v seed with
  | none => simp [h] at ht
  | some out =>
    obtain ⟨last,o⟩ := out
    by_cases same : last=seed
    · simp [h,same] at ht; subst p; rfl
    · simp [h,same] at ht

private theorem from_belt {f : Bool} {u v : Word} {r : Residue} (h : BeltFilling f u v r) :
    ∃ p∈beltTiles f v, p.upper=u ∧ p.offset=r := by
  have o := (predecessors_spec _ _ ⟨u,r⟩).mpr h
  rw [←beltTiles_moves] at o
  obtain ⟨p,hp,hh⟩ := List.mem_map.mp o
  exact ⟨p,hp,congrArg Move.upper hh,congrArg Move.offset hh⟩

private theorem zip_coords (v : PairedWord) : (firstWord v).zip (secondWord v)=v := by
  induction v with
  | nil => rfl
  | cons a xs ih => obtain ⟨a,b⟩ := a; simp_all [firstWord,secondWord]

private theorem one_coord {s : Shape} {u v : PairedWord} {seed : EdgePair} {d : PairCounts}
    (h : ((opened s u v).bind fun ports => runRing ports seed)=some (seed,d)) :
    singleStats s (firstWord u) (firstWord v) seed.1=some d.positiveA ∧
    singleStats s (secondWord u) (secondWord v) seed.2=some d.positiveB := by
  constructor
  · simpa [wordCoord,show coord true = Prod.fst by funext x; rfl,signsCoord,firstWord] using (selected_seed h true)
  · simpa [wordCoord,show coord false = Prod.snd by funext x; rfl,signsCoord,secondWord] using (selected_seed h false)

private theorem stats_of_run {s : Shape} {a b : Frame} {d : PairCounts}
    (h : ((s.ports a b).bind fun ps => runRing ps (a.part.seed,b.part.seed)) =
      some ((a.part.seed,b.part.seed),d)) : localStats s a b=some d := by
  cases hp : s.ports a b with
  | none => simp [hp] at h
  | some ps => simp [hp] at h; simp [localStats,hp,h]

private theorem select_both {w : Nat} {ac : Word → Bool} {s : Shape}
    (checked : reconstructCheck w ac s=true) {u v : PairedWord} (width : v.length=w)
    (okA : ac (firstWord v)=true) (okB : ac (secondWord v)=true) {d : PairCounts}
    (a_exists : ∃ a∈s.tiles (firstWord v), a.upper=firstWord u ∧ a.offset=residueOf d.positiveA)
    (b_exists : ∃ b∈s.tiles (secondWord v), b.upper=secondWord u ∧ b.offset=residueOf d.positiveB)
    (run : ∃ seed, ((opened s u v).bind fun ps => runRing ps seed)=some (seed,d)) :
    ∃ p∈s.tiles (firstWord v), ∃ q∈s.tiles (secondWord v), p.upper=firstWord u ∧ q.upper=secondWord u ∧
      localStats s ⟨firstWord v,p⟩ ⟨secondWord v,q⟩=some d := by
  obtain ⟨seed,h⟩ := run
  obtain ⟨left,right⟩ := one_coord h
  obtain ⟨a,ha,au,_⟩ := a_exists
  obtain ⟨b,hb,bu,_⟩ := b_exists
  obtain ⟨p,hp,pu,ps,_⟩ := reconstruct_sound checked (v:=firstWord v) (by simpa [firstWord] using width)
    okA ha (au ▸ left)
  obtain ⟨q,hq,qu,qs,_⟩ := reconstruct_sound checked (v:=secondWord v) (by simpa [secondWord] using width)
    okB hb (bu ▸ right)
  have pU := pu.trans au
  have qU := qu.trans bu
  refine ⟨p,hp,q,hq,pU,qU,stats_of_run ?_⟩
  cases s with
  | pole n => simpa [Shape.ports,opened,ps,qs,zip_coords] using h
  | belt f => simpa [Shape.ports,opened,pU,qU,ps,qs,zip_coords] using h

structure FamilyReconstruction (w : Nat) (ac : Word → Bool) : Prop where
  checks : ∀ s, reconstructCheck w ac s=true
  sectors : ∀ f, sectorCheck w f ac=true

theorem extractCap {w L : Nat} {ac : Word → Bool} (family : FamilyReconstruction w ac)
    {v : PairedWord} {cost : PairCounts} (cap : PairedCap w L v cost)
    (aOK : ac (firstWord v)=true) (bOK : ac (secondWord v)=true) :
    ∃ x∈codes L (firstWord v), ∃ y∈codes L (secondWord v),
      replayCap L (firstWord v) (secondWord v) x y=some cost := by
  induction cap with
  | @north v d width pole =>
    have run : ∃ seed, ((opened (.pole true) v v).bind fun ps => runRing ps seed)=some (seed,d) := pole.walk
    obtain ⟨p,hp,q,hq,_,_,hr⟩ := select_both (family.checks (.pole true)) width aOK bOK
      (from_pole pole.first) (from_pole pole.second) run
    exact ⟨[p],List.mem_map.mpr ⟨p,hp,rfl⟩,[q],List.mem_map.mpr ⟨q,hq,rfl⟩,hr⟩
  | @belt L u v x d cap strip ih =>
    have widthA := strip.first.length_eq.symm.trans cap.projections.1.width
    have widthB := strip.second.length_eq.symm.trans cap.projections.2.width
    have width : v.length=w := by simpa [firstWord] using widthA
    obtain ⟨p,hp,q,hq,pu,qu,hr⟩ := select_both (family.checks (.belt (L%2==0))) width aOK bOK
      (from_belt strip.first) (from_belt strip.second) strip.walk
    have ao := sectorCheck_sound (family.sectors _) widthA aOK hp
    have bo := sectorCheck_sound (family.sectors _) widthB bOK hq
    obtain ⟨xs,hxs,ys,hys,hpre⟩ := ih (pu ▸ ao) (qu ▸ bo)
    refine ⟨p::xs,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨xs,pu ▸ hxs,rfl⟩⟩,
      q::ys,List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨ys,qu ▸ hys,rfl⟩⟩,?_⟩
    simp [replayCap,pu,qu,hpre,hr]

theorem extractClosed {w L : Nat} {ac : Word → Bool} (family : FamilyReconstruction w ac)
    {s t : Sector} {cost : PairCounts} (tube : PairedTube w L s t cost)
    (acceptA : ∀ p∈ends w s.accepts, ac p.upper=true) (acceptB : ∀ q∈ends w t.accepts, ac q.upper=true) :
    ∃ x∈closedCodes w L s.accepts, ∃ y∈closedCodes w L t.accepts, replayClosed L x y=some cost := by
  obtain ⟨v,x,d,sa,sb,cap,south,rfl⟩ := tube
  have wa := cap.projections.1.width
  have wb := cap.projections.2.width
  have width : v.length=w := by simpa [firstWord] using wa
  obtain ⟨a,ha,au,ar⟩ := from_pole south.first
  obtain ⟨b,hb,bu,br⟩ := from_pole south.second
  have mkA : ∀ p∈poleTiles false (firstWord v), p∈ends w s.accepts :=
    fun p h => List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨(mem_words _ _).mpr wa,sa⟩,h⟩
  have mkB : ∀ p∈poleTiles false (secondWord v), p∈ends w t.accepts :=
    fun p h => List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨(mem_words _ _).mpr wb,sb⟩,h⟩
  have okA := au ▸ acceptA a (mkA a ha)
  have okB := bu ▸ acceptB b (mkB b hb)
  obtain ⟨p,hp,q,hq,pu,qu,hr⟩ := select_both (family.checks (.pole false)) width okA okB
    ⟨a,ha,au,ar⟩ ⟨b,hb,bu,br⟩ south.walk
  obtain ⟨xs,hxs,ys,hys,hpre⟩ := extractCap family cap okA okB
  exact ⟨p::xs,List.mem_flatMap.mpr ⟨p,mkA _ hp,List.mem_map.mpr ⟨xs,pu ▸ hxs,rfl⟩⟩,
    q::ys,List.mem_flatMap.mpr ⟨q,mkB _ hq,List.mem_map.mpr ⟨ys,qu ▸ hys,rfl⟩⟩,
    by simp [replayClosed,pu,qu,hpre,hr]⟩

private theorem recFive (s : Shape) : reconstructCheck 5 fiveAdmissible s=true := by
  cases s with
  | pole n => cases n <;> native_decide
  | belt f => cases f <;> native_decide
private theorem recSix (s : Shape) : reconstructCheck 6 allSix s=true := by
  cases s with
  | pole n => cases n <;> native_decide
  | belt f => cases f <;> native_decide

theorem extractClosed5 {L : Nat} {s t : Sector} {cost : PairCounts} (h : PairedTube 5 L s t cost) :
    ∃ x∈closedCodes 5 L s.accepts, ∃ y∈closedCodes 5 L t.accepts, replayClosed L x y=some cost :=
  extractClosed (ac:=fiveAdmissible) ⟨recFive,family5.sectors⟩ h
    (fun _ => endsPermitted5 s) (fun _ => endsPermitted5 t)

theorem extractClosed6 {L : Nat} {s t : Sector} {cost : PairCounts} (h : PairedTube 6 L s t cost) :
    ∃ x∈closedCodes 6 L s.accepts, ∃ y∈closedCodes 6 L t.accepts, replayClosed L x y=some cost :=
  extractClosed (ac:=allSix) ⟨recSix,family6.sectors⟩ h
    (fun _ => endsPermitted6 s) (fun _ => endsPermitted6 t)

end Tait.Nanotube.Connectivity
