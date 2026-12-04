import ParityTunneling.MatchingPaths
import ParityTunneling.CodeMatching
import ParityTunneling.PortGluing
import ParityTunneling.Diameter
import ParityTunneling.OddGap

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Pass from Paper I's shared matchings to paths of physical single-cycle
switches. Transfer the resulting paths and their residue to color orbits. -/
namespace ParityTunneling.TubeConnectivity
open Asymptotics
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open MatchingPaths WidthMoves PhysicalMoves

noncomputable def record {w L} (x : Full w L) : {v // Thresholds.Member w L v} :=
  ⟨(GraphRows.complete x.property).choose,(GraphRows.complete x.property).choose_spec.1⟩
theorem decoded {w L} (x : Full w L) : decode L (record x).val=some x.val :=
  (GraphRows.complete x.property).choose_spec.2
noncomputable abbrev phase {w L} (x : Full w L) := residue (record x).val
private theorem record_unique {w L} (pos : 0<w) {v} (x : Full w L) (h : Thresholds.Member w L v)
    (dv : decode L v=some x.val) : (record x).val=v :=
  GraphRows.injective w L pos _ (record x).property h ((decoded x).trans dv.symm)

theorem one_fixed {w L} {x y : Full w L} (h : One x y) : ∃ o, Fixed o x.val y.val := by
  obtain ⟨o,r,_,moves⟩ := h
  refine ⟨o,fun k => ?_⟩
  rw [moves k,switched]
  split
  · exact (by decide : ∀ (o : Color) (v : Option Color), v=some o ↔ v.map (flip o)=some o) o _
  · rfl
theorem one_phase {w} (width : w=5 ∨ w=6) {L} {x y : Full w L} (h : One x y) : phase x=phase y := by
  obtain ⟨o,fix⟩ := one_fixed h
  have hx := (record x).property
  have hy := (record y).property
  have ok := (CodeMatching.agree_iff width o hx hy (decoded x) (decoded y)).mpr fix
  have align : Thresholds.AlignAll w L := by
    rcases width with rfl|rfl
    · exact fun a b => alignClosed5 L .all .all a b
    · exact fun a b => alignClosed6 L .all .all a b
  obtain ⟨c,replay,_,stats⟩ := align hx hy
  have zero : Thresholds.MoveAt w L 0 (record x).val (record y).val :=
    ⟨hx,hy,c,replay,(stats.zeroIfFixed o ok).le⟩
  rcases width with rfl|rfl
  · exact Thresholds.five_limited L 0 (by decide) _ _ zero
  · exact Thresholds.six_limited L 0 (by decide) _ _ zero

private theorem invariant {X : Type} {R : X → X → Prop} {D : X → Prop}
    (keep : ∀ {x y}, R x y → (D x ↔ D y)) {x y} (p : Path R x y) : D x ↔ D y := by
  induction p with
  | refl => rfl
  | edge e => exact keep e
  | symm _ h => exact h.symm
  | trans _ _ a b => exact a.trans b

theorem transport {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop} {D : X → Prop}
    (f : ∀ x, D x → Y) (keep : ∀ {x y}, R x y → (D x ↔ D y))
    (step : ∀ {x y} (e : R x y) (h : D x) (j : D y), Path S (f x h) (f y j))
    {x y} (p : Path R x y) (hx : D x) (hy : D y) : Path S (f x hx) (f y hy) := by
  induction p with
  | refl => exact .refl _
  | edge e => exact step e hx hy
  | symm _ ih => exact .symm (ih hy hx)
  | trans left _ a b =>
    have middle := (invariant (R:=R) (D:=D) (fun e => keep e) left).mp hx
    exact .trans (a hx middle) (b middle hy)

theorem from_matched {w} (width : w=5 ∨ w=6) {L} {D : Code → Prop}
    (within : ∀ x, D x → Thresholds.Member w L x) {a b : Full w L}
    (p : Joined D (record a).val (record b).val) : Path One a b := by
  let f (v) (hv : Thresholds.Member w L v) := WidthRows.physical ⟨v,hv⟩
  have chain := transport (R:=fun x y => D x ∧ D y ∧ swap x y=true) (S:=One) f
    (fun e => ⟨fun _ => within _ e.2.1,fun _ => within _ e.1⟩) (fun {x y} e hx hy => by
      obtain ⟨o,_,mat⟩ := List.any_eq_true.mp e.2.2
      exact decompose width (f x hx) (f y hy) o ((CodeMatching.agree_iff width o hx hy
        (WidthRows.decoded ⟨x,hx⟩) (WidthRows.decoded ⟨y,hy⟩)).mp mat)) p (record a).property (record b).property
  have lift (x : Full w L) : f (record x).val (record x).property=x :=
    Subtype.ext (Option.some.inj ((WidthRows.decoded (record x)).symm.trans (decoded x)))
  rwa [lift,lift] at chain

theorem toReach {V : Type} {G : SimpleGraph V} {x y} (p : Path G.Adj x y) : G.Reachable x y := by
  induction p with
  | refl => exact .refl _
  | edge e => exact e.reachable
  | symm _ h => exact h.symm
  | trans _ _ a b => exact a.trans b
theorem orbitStep {V : Type} {G : SimpleGraph V} {a b : V} (h : a≠b → G.Adj a b) : Path G.Adj a b := by
  by_cases eq : a=b
  · subst b; exact .refl _
  · exact .edge (h eq)

section Five
open FiveFoldQuotient
private def fiveRaw {L} (x : Vertex L) : Full 5 L := ⟨FivePolar.physical x,FivePolar.proper x⟩
private theorem five_record {L} (x : Vertex L) : (record (fiveRaw x)).val=x.val :=
  record_unique (by decide) _ x.property (FivePolar.decoded x)
private noncomputable abbrev fiveOrbit {L} (x : Full 5 L) : QuotientColoring L := Quotient.mk _ (record x)
private theorem fiveDecode {L} (x : Full 5 L) : FivePolar.physical (record x)=x.val :=
  Option.some.inj ((FivePolar.decoded (record x)).symm.trans (decoded x))
private theorem five_orbit_raw {L} (x : Vertex L) : fiveOrbit (fiveRaw x)=Quotient.mk _ x :=
  congrArg (Quotient.mk _) (Subtype.ext (five_record x))
private theorem fiveEdge {L} {a b : Full 5 L} (e : One a b) {neq : fiveOrbit a≠fiveOrbit b} :
    (FiveMoves.graph L).Adj (fiveOrbit a) (fiveOrbit b) :=
  ⟨neq,record a,record b,rfl,rfl,by rwa [fiveDecode,fiveDecode]⟩
theorem five_edge_residue {L} (h : 2≤L+1) {p q} (e : (FiveMoves.graph L).Adj p q) :
    quotientResidue (L+1) h p=quotientResidue (L+1) h q := by
  obtain ⟨_,a,b,rfl,rfl,one⟩ := e
  have t := one_phase (Or.inl rfl) (x:=fiveRaw a) (y:=fiveRaw b) one
  change residue a.val=residue b.val
  simpa only [phase,five_record] using t
private theorem five_path {L} (len : 4≤L) {a b : Full 5 L} (eq : phase a=phase b) : Path One a b :=
  from_matched (Or.inl rfl) (fun _ h => h.1)
    (fivefold_closed_all (L+1) (by omega) (phase a) (record a).val (record b).val
      ⟨(record a).property,rfl⟩ ⟨(record b).property,eq.symm⟩)
theorem five_reachable_iff (L : Nat) (len : 4≤L) (q t : QuotientColoring L) :
    (FiveMoves.graph L).Reachable q t ↔ quotientResidue (L+1) (by omega) q=quotientResidue (L+1) (by omega) t := by
  constructor
  · rintro ⟨walk⟩
    induction walk with
    | nil => rfl
    | cons a _ ih => exact (five_edge_residue (by omega) a).trans ih
  · induction q using Quotient.inductionOn with | _ a =>
      induction t using Quotient.inductionOn with | _ b =>
        intro eq
        change residue a.val=residue b.val at eq
        have t : phase (fiveRaw a)=phase (fiveRaw b) := by simpa only [phase,five_record] using eq
        have p := five_path len t
        have image := PortGluing.map_path (W:=(FiveMoves.graph L).Adj) fiveOrbit (fun e => orbitStep (fun h => fiveEdge e (neq:=h))) p
        exact toReach (by simpa only [five_orbit_raw] using image)

theorem five_sector_connected (L : Nat) (len : 4≤L) (high : Bool) :
    (FiveGap.graph L (by omega) (CapEvents.fiveResidue L high)).Connected := by
  let r := CapEvents.fiveResidue L high
  let h : 2≤L+1 := by omega
  let S := FiveGap.Part L h r
  have count := FiveGap.order L len high
  have nonempty : Nonempty S := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0<2) count)
  rw [SimpleGraph.connected_iff]
  refine ⟨?_,nonempty⟩
  intro a b
  obtain ⟨x,hx⟩ := Quotient.exists_rep a.val
  obtain ⟨y,hy⟩ := Quotient.exists_rep b.val
  have px : phase (fiveRaw x)=r := by
    change residue (record (fiveRaw x)).val=r
    rw [five_record]; exact (congrArg (quotientResidue (L+1) h) hx).trans a.property
  have py : phase (fiveRaw y)=r := by
    change residue (record (fiveRaw y)).val=r
    rw [five_record]; exact (congrArg (quotientResidue (L+1) h) hy).trans b.property
  let proj (v : Full 5 L) (hv : phase v=r) : S := ⟨fiveOrbit v,hv⟩
  have path := transport (S:=(FiveGap.graph L h r).Adj) proj
    (fun e => by rw [one_phase (Or.inl rfl) e])
    (fun e ha hb => orbitStep (fun neq => fiveEdge e (neq:=fun eq => neq (Subtype.ext eq))))
    (five_path len (px.trans py.symm)) px py
  have ex : proj (fiveRaw x) px=a := Subtype.ext ((five_orbit_raw x).trans hx)
  have ey : proj (fiveRaw y) py=b := Subtype.ext ((five_orbit_raw y).trans hy)
  rw [ex,ey] at path
  exact toReach path

theorem five_largest (k : Nat) (hk : 5≤k) :
    ∃ a : QuotientColoring (k-1), ∀ b, ¬(FiveMoves.graph (k-1)).Reachable a b →
      Nat.card {z // (FiveMoves.graph (k-1)).Reachable b z} < Nat.card {z // (FiveMoves.graph (k-1)).Reachable a z} := by
  have iff (a b : QuotientColoring (k-1)) : (FiveMoves.graph (k-1)).Reachable a b ↔ Connected (k-1) a b := by
    rw [five_reachable_iff _ (by omega),connected_iff_residue k hk]
    cases k with | zero => omega | succ k => rfl
  have card (a : QuotientColoring (k-1)) : Nat.card {z // (FiveMoves.graph (k-1)).Reachable a z}=Nat.card (ComponentAt k a) :=
    Nat.card_congr (Equiv.subtypeEquivRight (iff a))
  obtain ⟨a,larger⟩ := unique_largest_component k hk
  refine ⟨a,fun b apart => ?_⟩
  rw [card,card]; exact larger b (fun h => apart ((iff a b).mpr h))

theorem five_diameter (L : Nat) (hl : 10≤L) :
    (Real.log 2/16)*((L+1:ℝ)/Real.log (L+1)) ≤
      (FiveGap.graph L (by omega) (CapEvents.fiveResidue L (Diameter.larger L (by omega)))).diam :=
  Diameter.connected_diameter L hl (five_sector_connected L (by omega) _)

/-- The length-dependent sector used by the spectral and diameter bounds
is precisely the largest full-graph component. -/
theorem five_selected_largest (L : Nat) (hl : 4≤L) :
    let h : 2≤L+1 := by omega
    let r := CapEvents.fiveResidue L (Diameter.larger L h)
    ∀ a : FiveGap.Part L h r, (∀ q, (FiveMoves.graph L).Reachable a.val q ↔ quotientResidue (L+1) h q=r) ∧
      ∀ b, ¬(FiveMoves.graph L).Reachable a.val b →
        Nat.card {z // (FiveMoves.graph L).Reachable b z}<Nat.card (FiveGap.Part L h r) := by
  dsimp only
  let h : 2≤L+1 := by omega
  let r := CapEvents.fiveResidue L (Diameter.larger L h)
  intro a
  have belongs (q) : (FiveMoves.graph L).Reachable a.val q ↔ quotientResidue (L+1) h q=r := by
    rw [five_reachable_iff L hl,a.property]; exact eq_comm
  refine ⟨belongs,fun b apart => ?_⟩
  have outside := mt (belongs b).mpr apart
  let low := lowResidue (L+1)
  let high := highResidue (L+1)
  have count : Nat.card {z // (FiveMoves.graph L).Reachable b z}=Nat.card (FiveGap.Part L h (quotientResidue (L+1) h b)) :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun z => (five_reachable_iff L hl b z).trans eq_comm))
  have different : Nat.card (FiveGap.Part L h low)≠Nat.card (FiveGap.Part L h high) := by
    have nonzero := FiveFold.difference_ne_zero (k:=L+1) (by omega)
    rw [component_size_difference (L+1) h] at nonzero
    exact fun eq => nonzero (sub_eq_zero.mpr (congrArg Int.ofNat eq))
  rw [count]
  change Nat.card (FiveGap.Part L h (quotientResidue (L+1) h b)) < Nat.card (FiveGap.Part L h r)
  by_cases lt : Nat.card (FiveGap.Part L h low)<Nat.card (FiveGap.Part L h high)
  · have selected : r=high := by
      change CapEvents.fiveResidue L (decide (_<_))=high
      rw [decide_eq_true lt]; rfl
    rcases alternatives (L+1) (by omega) b with lo|hi
    · rw [lo,selected]; exact lt
    · exact False.elim (outside (hi.trans selected.symm))
  · have selected : r=low := by
      change CapEvents.fiveResidue L (decide (_<_))=low
      rw [decide_eq_false lt]; rfl
    rcases alternatives (L+1) (by omega) b with lo|hi
    · exact False.elim (outside (lo.trans selected.symm))
    · rw [hi,selected]; exact lt_of_le_of_ne (le_of_not_gt lt) different.symm

theorem five_largest_gap_bigO :
    (fun t : Nat => Spectral.gap (FiveGap.graph (t+10) (by omega)
      (CapEvents.fiveResidue (t+10) (Diameter.larger (t+10) (by omega))))
      (FiveGap.order (t+10) (by omega) (Diameter.larger (t+10) (by omega)))) =O[Filter.atTop]
      (fun t : Nat => 1/((t+11:Nat):ℝ)) :=
  FiveGap.spectral_gap_bigO (fun t => Diameter.larger (t+10) (by omega))
end Five
end ParityTunneling.TubeConnectivity
