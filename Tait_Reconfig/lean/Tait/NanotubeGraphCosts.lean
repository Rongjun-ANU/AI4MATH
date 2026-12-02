import Tait.NanotubeGraphColorings
import Tait.TubeTheorems

namespace Tait.Nanotube.GraphRows
open Tait.Nanotube Tait.Nanotube.Connectivity

/-- Read the two supplied circuit-edge lists at every vertex, beginning
with the closing edge of each circuit. No edge colour is reconstructed. -/
def countVertices : List Port → EdgePair → Word → Word → PairCounts
  | (spoke,rev)::tail, i, a::xs,b::ys =>
    (vertexCounts rev spoke i (a,b)).plus (countVertices tail (a,b) xs ys)
  | _,_,_,_ => ⟨0,0,0,0⟩

private theorem run_counts (ps : List Port) (i j last other : Color) (a b : Word)
    (x : Walk (ps.map (fun p => p.1.1)) i a last)
    (y : Walk (ps.map (fun p => p.1.2)) j b other) :
    runRing ps (i,j) = some ((last,other),countVertices ps (i,j) a b) := by
  induction ps generalizing i j a b with
  | nil => cases x; cases y; rfl
  | cons p ps ih =>
    obtain ⟨s,rev⟩ := p
    cases x with
    | @cons _ _ a _ _ as' ha rest =>
      cases y with
      | @cons _ _ b _ _ bs' hb tail =>
        simp [runRing,countVertices,(third_eq_some_iff _ _ _).mpr ha,
          (third_eq_some_iff _ _ _).mpr hb,ih _ _ _ _ rest tail]

def partSpokes : Shape → Word → Word → Word
  | .pole _, _, v => v
  | .belt f, u, v => stripSpokes f u v

def partEdges : Shape → Word → Tile → Word
  | .pole _, v, p => ringEdges v.length p
  | .belt _, v, p => ringEdges (p.upper.length+v.length) p

private theorem part_walk {v : Word} {p : Tile} (s : Shape) (hp : p∈s.tiles v) :
    Walk (partSpokes s p.upper v) p.seed (partEdges s v p) p.seed := by
  cases s with
  | pole n => exact (pole_local hp).2
  | belt f => exact (belt_local hp).2

private theorem part_width {v : Word} {p : Tile} (s : Shape) (hp : p∈s.tiles v) :
    p.upper.length=v.length := by
  cases s with
  | pole n => rw [(pole_local hp).1]
  | belt f => exact (belt_local hp).1

private theorem project_single (f : Bool) (u v : Word) (ps : List SinglePort)
    (h : weaveOne f u v=some ps) : ps.map Prod.fst = Connectivity.weave u v := by
  induction u generalizing v ps with
  | nil => cases v <;> simp_all [weaveOne,Connectivity.weave]
  | cons x xs ih =>
    cases v with
    | nil => simp [weaveOne] at h
    | cons y ys =>
      cases ht : weaveOne f xs ys with
      | none => simp [weaveOne,ht] at h
      | some tail =>
        simp [weaveOne,ht] at h
        subst ps
        simp [Connectivity.weave,ih _ _ ht]

private theorem project_spokes (s : Shape) {u v : PairedWord} {ps : List Port}
    (h : opened s u v = some ps) (left : Bool) :
    ps.map (fun p => coord left p.1) = partSpokes s (wordCoord left u) (wordCoord left v) := by
  have proj := project_open left s u v
  rw [h] at proj
  cases s with
  | pole n =>
    simp [opened,polePorts] at h
    subst ps
    simp [partSpokes,wordCoord,List.map_map,Function.comp_def]
  | belt f =>
    have eq := project_single f _ _ _ (show weaveOne f (orient f (wordCoord left u))
      (rotate (orient f (wordCoord left v))) = some (ps.map (portCoord left)) from proj.symm)
    simpa [partSpokes,stripSpokes,portCoord,List.map_map,Function.comp_def] using eq

private theorem last_ring {v : Word} {p : Tile} (s : Shape) (hp : p∈s.tiles v) (nz : 0<v.length) :
    (partEdges s v p).getLast?=some p.seed := by
  have walk := part_walk s hp
  have pos : 0<(partSpokes s p.upper v).length := by
    cases s with
    | pole => exact nz
    | belt f => change 0<(stripSpokes f p.upper v).length
                rw [stripSpokes_length f p.upper v (part_width (.belt f) hp)]
                omega
  cases q : partEdges s v p with
  | nil =>
    have e := walk.length_eq
    rw [q] at e
    change (partSpokes s p.upper v).length=0 at e
    omega
  | cons c cs => simpa [q] using walk.last_edge

/-- Statistics of a physical circuit read from its stored spoke and circuit edges. -/
def circuitCounts (s : Shape) (u v : PairedWord) (a b : Word) : Option PairCounts := do
  let ps ← opened s u v
  let i ← a.getLast?
  let j ← b.getLast?
  return countVertices ps (i,j) a b

private theorem local_counts (s : Shape) {va vb : Word} {p q : Tile}
    (hp : p∈s.tiles va) (hq : q∈s.tiles vb) (width : va.length=vb.length) (pos : 0<va.length)
    {cost : PairCounts} (run : localStats s ⟨va,p⟩ ⟨vb,q⟩=some cost) :
    circuitCounts s (p.upper.zip q.upper) (va.zip vb) (partEdges s va p) (partEdges s vb q)=some cost := by
  have rule := localRun_of_stats run
  have op : s.ports ⟨va,p⟩ ⟨vb,q⟩ = opened s (p.upper.zip q.upper) (va.zip vb) := by cases s <;> rfl
  rw [op] at rule
  cases e : opened s (p.upper.zip q.upper) (va.zip vb) with
  | none => simp [e] at rule
  | some ps =>
    simp [e] at rule
    have up := (part_width s hp).trans (width.trans (part_width s hq).symm)
    have wa := part_walk s hp
    have wb := part_walk s hq
    have a := project_spokes s e true
    have b := project_spokes s e false
    change ps.map (fun p => p.1.1) = partSpokes s ((p.upper.zip q.upper).map Prod.fst) ((va.zip vb).map Prod.fst) at a
    change ps.map (fun p => p.1.2) = partSpokes s ((p.upper.zip q.upper).map Prod.snd) ((va.zip vb).map Prod.snd) at b
    rw [List.map_fst_zip (by omega),List.map_fst_zip (by omega)] at a
    rw [List.map_snd_zip (by omega),List.map_snd_zip (by omega)] at b
    rw [←a] at wa
    rw [←b] at wb
    have eq := (Option.some.inj (rule.symm.trans (run_counts ps _ _ _ _ _ _ wa wb)))
    simpa [circuitCounts,e,last_ring s hp pos,last_ring s hq (by omega)] using (congrArg Prod.snd eq).symm

def capCounts : Nat → CapEdges → CapEdges → Option PairCounts
  | 0,.north a e,.north b f => circuitCounts (.pole true) [] (a.zip b) e f
  | L+1,.belt g a e,.belt h b f => do
    let before ← capCounts L g h
    let now ← circuitCounts (.belt (L%2==0)) (g.boundary.zip h.boundary) (a.zip b) e f
    return before.plus now
  | _,_,_ => none

/-- Positive vertices, branching vertices and changed ends, on two edge
assignments with no transfer records, offsets, or starting colours. -/
def counts (L : Nat) (x y : EdgeColoring) : Option PairCounts := do
  let a ← capCounts L x.cap y.cap
  let b ← circuitCounts (.pole false) [] (x.cap.boundary.zip y.cap.boundary) x.south y.south
  return a.plus b

private theorem cap_counts_agree (w L : Nat) (hw : 0<w) {a b : Word}
    (aw : a.length=w) (bw : b.length=w) {x y : Code}
    (hx : x∈codes L a) (hy : y∈codes L b) {c : PairCounts} (run : replayCap L a b x y=some c) :
    ∃ g h, decodeCap L a x=some g ∧ decodeCap L b y=some h ∧
      g.boundary=a ∧ h.boundary=b ∧ capCounts L g h=some c := by
  induction L generalizing a b x y c with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    have h := local_counts (.pole true) hp hq (aw.trans bw.symm) (by omega) run
    exact ⟨_,_,rfl,rfl,rfl,rfl,h⟩
  | succ L ih =>
    obtain ⟨p,hp,hs⟩ := List.mem_flatMap.mp hx
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hs
    obtain ⟨q,hq,ht⟩ := List.mem_flatMap.mp hy
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp ht
    cases prior : replayCap L p.upper q.upper xs ys with
    | none => simp [replayCap,prior] at run
    | some pre =>
      cases now : localStats (.belt (L%2==0)) ⟨a,p⟩ ⟨b,q⟩ with
      | none => simp [replayCap,prior,now] at run
      | some cost =>
        simp [replayCap,prior,now] at run
        subst c
        have localH := local_counts (.belt (L%2==0)) hp hq (aw.trans bw.symm) (by omega) now
        obtain ⟨g,h,eqA,eqB,topA,topB,prefixH⟩ := ih ((belt_local hp).1.trans aw)
          ((belt_local hq).1.trans bw) hxs hys prior
        refine ⟨.belt g a (partEdges (.belt (L%2==0)) a p),.belt h b (partEdges (.belt (L%2==0)) b q),
          by simp [decodeCap,eqA,partEdges],by simp [decodeCap,eqB,partEdges],rfl,rfl,?_⟩
        simp [capCounts,prefixH,topA,topB,localH]

/-- For an arbitrary pair at any positive width and any length, a successful
paired transfer returns exactly the counts read from the decoded graph edges. -/
theorem decoded_counts (w L : Nat) (hw : 0<w) {x y : Code}
    (hx : Thresholds.Member w L x) (hy : Thresholds.Member w L y) {c : PairCounts}
    (run : replayClosed L x y=some c) :
    ∃ g h, decode L x=some g ∧ decode L y=some h ∧ counts L g h=some c := by
  obtain ⟨p,hp,hs⟩ := List.mem_flatMap.mp hx
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hs
  obtain ⟨q,hq,ht⟩ := List.mem_flatMap.mp hy
  obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp ht
  obtain ⟨aw,_⟩ := ends_good hp
  obtain ⟨bw,_⟩ := ends_good hq
  cases prior : replayCap L p.upper q.upper xs ys with
  | none => simp [replayClosed,prior] at run
  | some pre =>
    cases now : localStats (.pole false) ⟨p.upper,p⟩ ⟨q.upper,q⟩ with
    | none => simp [replayClosed,prior,now] at run
    | some cost =>
      simp [replayClosed,prior,now] at run
      subst c
      have localH := local_counts (.pole false) (poleEnd_image hp) (poleEnd_image hq)
        (aw.trans bw.symm) (by omega) now
      obtain ⟨g,h,eqA,eqB,topA,topB,prefixH⟩ := cap_counts_agree w L hw aw bw hxs hys prior
      have south : circuitCounts (.pole false) [] (p.upper.zip q.upper)
          (partEdges (.pole false) p.upper p) (partEdges (.pole false) q.upper q)=some cost := localH
      refine ⟨⟨g,partEdges (.pole false) p.upper p⟩,⟨h,partEdges (.pole false) q.upper q⟩,
        by simp [decode,eqA,partEdges],by simp [decode,eqB,partEdges],?_⟩
      simp [counts,prefixH,topA,topB,south]

end Tait.Nanotube.GraphRows
