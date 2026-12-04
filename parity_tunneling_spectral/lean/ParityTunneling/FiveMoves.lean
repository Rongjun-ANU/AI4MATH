import ParityTunneling.FivePolar
import ParityTunneling.WidthRows
import ParityTunneling.MarkedCuts

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Single-cycle Kempe adjacency on five-fold color orbits. The finite list
of possible changes of the cap event gives a uniform crossing bound. -/
namespace ParityTunneling.FiveMoves
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open PhysicalMoves WidthMoves FiveFoldQuotient BlockSwitches FivePolar

private def asVertex {L} (x : Source 5 L) : Vertex L := ⟨x.val,(end_spec.mp x.property).1⟩
def graph (L : Nat) : SimpleGraph (QuotientColoring L) where
  Adj q z := q≠z ∧ ∃ a b : Vertex L, Quotient.mk _ a=q ∧ Quotient.mk _ b=z ∧
    SingleAt 5 L (FivePolar.physical a) (FivePolar.physical b)
  symm := ⟨by rintro _ _ ⟨ne,a,b,aq,bz,h⟩; exact ⟨ne.symm,b,a,bz,aq,symmetric h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem interior_adjacent {L q z} (h : FiveVolume.Interior (L:=L) q z) : (graph L).Adj q z := by
  obtain ⟨x,rfl,neq,y,rfl,_,_,_,pos,⟨off,n,position,depth⟩,pre,l,t,b,c,xs,len,cx,cy,_,o,vs,cert⟩ := h
  have pc := InteriorSwitch.physical_certificate cert
  obtain ⟨a,cycle⟩ := WidthPatch.sound pc.2
  have np : pre≠[] := by intro e; simp [e] at len; omega
  have layout := WidthRows.closed_layout (Or.inl rfl) pre n x y np (by omega) cx cy pc.1
  have move := WidthPatch.embed (Or.inl rfl) (by omega : (2*n)%2=0) (by omega : 2*n+2≤L)
    cycle layout.reads (layout.changes cycle)
  have eq (u : Source 5 L) : FivePolar.physical (asVertex u)=(WidthRows.physical u).val :=
    Option.some.inj ((FivePolar.decoded (asVertex u)).symm.trans (WidthRows.decoded u))
  exact ⟨neq.symm,asVertex x,asVertex y,rfl,rfl,by rwa [eq,eq]⟩

theorem interior_residue {L q z} (h : FiveVolume.Interior (L:=L) q z) (len : 2≤L+1) :
    quotientResidue (L+1) len q=quotientResidue (L+1) len z := by
  obtain ⟨x,rfl,_,y,rfl,_,_,same,_⟩ := h
  exact same.symm

noncomputable def candidate {L} (x : Vertex L) (o : Color) (e : Key) : QuotientColoring L := by
  classical
  exact if h : ∃ y : Vertex L, ∀ k, read (FivePolar.physical y) k=switched 5 L (FivePolar.physical x) o e k
    then Quotient.mk _ h.choose else Quotient.mk _ x

theorem changed_target {L} (x y : Vertex L) (o : Color) (root e : Key)
    (moves : ∀ k, read (FivePolar.physical y) k=switched 5 L (FivePolar.physical x) o root k)
    (diff : read (FivePolar.physical x) e≠read (FivePolar.physical y) e) : candidate x o e=Quotient.mk _ y := by
  classical
  have path : Path (Related 5 L (FivePolar.physical x) o) root e := by
    by_contra h
    exact diff (by simpa [switched,h] using (moves e).symm)
  have ex : ∃ z : Vertex L, ∀ k, read (FivePolar.physical z) k=switched 5 L (FivePolar.physical x) o e k := by
    refine ⟨y,fun k => ?_⟩
    have iff : Path (Related 5 L (FivePolar.physical x) o) root k ↔ Path (Related 5 L (FivePolar.physical x) o) e k :=
      ⟨fun h => .trans (.symm path) h,fun h => .trans path h⟩
    simpa only [switched,propext iff] using moves k
  rw [candidate,dif_pos ex]
  have agrees (k) : read (FivePolar.physical ex.choose) k=read (FivePolar.physical y) k := by
    rw [ex.choose_spec k,moves k]
    have iff : Path (Related 5 L (FivePolar.physical x) o) root k ↔ Path (Related 5 L (FivePolar.physical x) o) e k :=
      ⟨fun h => .trans (.symm path) h,fun h => .trans path h⟩
    simp only [switched,propext iff]
  have same := read_ext _ _ (FivePolar.proper ex.choose).1 (FivePolar.proper y).1 agrees
  exact congrArg (Quotient.mk _) (Subtype.ext (GraphRows.injective 5 L (by decide) _ ex.choose.property y.property
    ((FivePolar.decoded _).trans ((congrArg some same).trans (FivePolar.decoded _).symm))))

theorem crossing_targets {L} (q : QuotientColoring L) :
    ∃ zs : List (QuotientColoring L), zs.length=108 ∧
      ∀ z, (graph L).Adj q z → FiveVolume.polar z≠FiveVolume.polar q → z∈zs := by
  induction q using Quotient.inductionOn with
  | _ x =>
    let lift (s : Perm) : Vertex L := ⟨rename L s x.val,valid_rename x.property s⟩
    let options (s : Perm) := (observedKeys L).flatMap (fun e => colors.map (fun o => candidate (lift s) o e))
    refine ⟨(List.finRange 6).flatMap options,?_,?_⟩
    · simp [options,observedKeys,List.length_flatMap,colors,Function.comp_def,
        show List.range 5=[0,1,2,3,4] from by decide]
    · rintro _ ⟨_,a,b,orig,rfl,o,root,_,moves⟩ across
      obtain ⟨s,hs⟩ := (Quotient.exact orig.symm : Orbit L x.val a.val)
      have eq : lift s=a := Subtype.ext hs
      have opposite : event (Quotient.mk _ a)≠event (Quotient.mk _ b) := by
        rw [← FivePolar.projected,← FivePolar.projected,orig]; exact across.symm
      obtain ⟨e,within,diff⟩ := cap_change a b opposite
      exact List.mem_flatMap.mpr ⟨s,List.mem_finRange s,List.mem_flatMap.mpr ⟨e,within,
        List.mem_map.mpr ⟨o,mem_colors o,eq ▸ changed_target a b o root e moves diff⟩⟩⟩
private def allKeys (L : Nat) := (List.range (L+2)).flatMap (fun i =>
  (List.range 10).map (Key.cut i) ++ (List.range 10).map (Key.ring i))

private theorem root_key {L} (x : Vertex L) {o e} (onEdge : active o (read (FivePolar.physical x) e)=true) :
    e∈allKeys L := by
  let p : WidthRows.Proper 5 L Sector.all.accepts := ⟨FivePolar.physical x,FivePolar.proper x⟩
  have live : read p.val e≠none := by intro h; simp [active,show read (FivePolar.physical x) e=none from h] at onEdge
  have bound {ws : List Word} {i j} (h : entry ws i j≠none) : i<ws.length := by
    by_contra! bad; exact h (by simp [entry,List.getElem?_eq_none bad])
  have rowsL := rows_length p.property.1
  cases e with
  | cut i j =>
    have v : i<L+2 := by have sz := bound live; simp only [cuts,List.length_map,List.length_reverse,rowsL] at sz; omega
    have c : j<10 := by by_contra! bad; exact live ((WidthRows.outside_width p i j).1 (by omega))
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr v,List.mem_append_left _
      (List.mem_map.mpr ⟨j,List.mem_range.mpr c,rfl⟩)⟩
  | ring i j =>
    have v := bound live
    have boundRow : i≤L+1 := by simpa [rings,rowsL] using v
    have vi : i<L+2 := by omega
    have c : j<10 := by by_contra! bad; exact live ((WidthRows.outside_width p i j).2 bad)
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr vi,List.mem_append_right _
      (List.mem_map.mpr ⟨j,List.mem_range.mpr c,rfl⟩)⟩

/-- A uniform linear bound on the number of distinct neighboring orbits.
The list allows repetitions of port/color choices. -/
theorem all_targets {L} (q : QuotientColoring L) :
    ∃ zs : List (QuotientColoring L), zs.length=360*(L+2) ∧ ∀ z, (graph L).Adj q z → z∈zs := by
  induction q using Quotient.inductionOn with
  | _ x =>
    let lift (s : Perm) : Vertex L := ⟨rename L s x.val,valid_rename x.property s⟩
    let targets (s : Perm) := (allKeys L).flatMap (fun e => colors.map (fun o => candidate (lift s) o e))
    have length : (allKeys L).length=(L+2)*20 := by
      simp [allKeys,List.length_flatMap,List.map_const',Function.comp_def,List.sum_replicate]
    have per (s) : (targets s).length=(L+2)*20*3 := by
      simp [targets,List.length_flatMap,List.map_const',Function.comp_def,List.sum_replicate,length,colors]
    refine ⟨(List.finRange 6).flatMap targets,?_,?_⟩
    · simp only [List.length_flatMap,List.map_congr_left (fun s _ => per s),List.map_const',
        List.length_finRange,List.sum_replicate,smul_eq_mul]; ring
    · rintro _ ⟨_,a,b,orig,rfl,o,root,act,moves⟩
      obtain ⟨s,hs⟩ := (Quotient.exact orig.symm : Orbit L x.val a.val)
      have eq : lift s=a := Subtype.ext hs
      have atRoot := moves root
      have self : Path (Related 5 L (FivePolar.physical a) o) root root := .refl _
      rw [switched,if_pos self] at atRoot
      have diff : read (FivePolar.physical a) root≠read (FivePolar.physical b) root := by
        rw [atRoot]
        exact (by decide : ∀ c : Color, ∀ v : Option Color, active c v=true → v≠v.map (flip c)) o _ act
      exact List.mem_flatMap.mpr ⟨s,List.mem_finRange s,List.mem_flatMap.mpr ⟨root,root_key a act,
        List.mem_map.mpr ⟨o,mem_colors o,eq ▸ changed_target a b o root root moves diff⟩⟩⟩
end ParityTunneling.FiveMoves
