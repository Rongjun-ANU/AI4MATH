import ParityTunneling.MonoRings

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Count the distinct neighbors which stay in the monochromatic sector. -/
namespace ParityTunneling.MonoNeighbors
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open SixOrbits PhysicalMoves WidthMoves RowColorings MonoRings OddConductance OddSectorCut
private instance : Fintype Color := Fintype.ofList colors mem_colors

noncomputable def result {L} (x : State L) (o : Color) (k : Key) : State L :=
  let e := SwitchConstruction.exists_switch (Or.inr rfl) x.property o k
  ⟨e.choose,e.choose_spec.1⟩
theorem reads {L} (x : State L) (o : Color) (k e : Key) :
    read (result x o k).val e=switched 6 L x.val o k e :=
  (SwitchConstruction.exists_switch (Or.inr rfl) x.property o k).choose_spec.2 e
theorem from_source {L s} (x : Labeled L s) {q} (h : (graph L s).Adj (Quotient.mk _ x) q) :
    ∃ y : Labeled L s, Quotient.mk _ y=q ∧ Single L x.val y.val := by
  obtain ⟨_,a,b,ha,hb,move⟩ := h
  obtain ⟨σ,e⟩ := Quotient.exact ha
  change σ • x=a at e
  subst a
  refine ⟨σ⁻¹ • b,(Quotient.sound (show MulAction.orbitRel Names (Labeled L s) (σ⁻¹ • b) b from ⟨_,rfl⟩)).trans hb,?_⟩
  simpa using single_rename σ⁻¹ move
private theorem palette {L} {x y : State L} {c d o} (u : Uniform x c) (v : Uniform y d)
    (fixed : MatchingPaths.Fixed o x.val y.val) (diff : c≠o) : (Quotient.mk _ x : Orbits L .all)=Quotient.mk _ y := by
  classical
  have e := fixed (.cut 0 0)
  rw [u 0 (by omega) 0 (by decide),v 0 (by omega) 0 (by decide)] at e
  have dd : d≠o := by simpa using (mt e.mpr (fun h => diff (Option.some.inj h)))
  let σ : Names := Equiv.swap c d
  have table : ∀ (a b c d o : Color), c≠o → d≠o → a≠c → b≠d → (a=o ↔ b=o) → Equiv.swap c d a=b := by native_decide
  have eq : σ • x=y := by
    apply read_injective
    intro k
    rw [read_names]
    by_cases live : Live 6 L k
    · cases k with
      | cut r i => simp [u r live.1 i live.2,v r live.1 i live.2,σ]
      | ring r i =>
        obtain ⟨a,ha,ac⟩ := ring_read u live.1 live.2
        obtain ⟨b,hb,bd⟩ := ring_read v live.1 live.2
        have matchO := fixed (.ring r i)
        simp only [ha,hb,Option.some.injEq] at matchO
        rw [ha,hb]; exact congrArg some (table a b c d o diff dd ac bd matchO)
    · simp [absent x live,absent y live]
  exact Quotient.sound ⟨σ⁻¹,by rw [← eq]; simp⟩

abbrev Ring (L : Nat) := Fin (L+2)
private noncomputable def chooseRow {L} (x : State L) (c : Color) : Option (Ring L) → State L
  | none => x
  | some r => result x c (.ring r.val 0)
private theorem row_cuts {L} {x : State L} {c} (u : Uniform x c) (p : Option (Ring L)) :
    Uniform (chooseRow x c p) c := by
  cases p with
  | none => exact u
  | some r =>
    intro i hi j hj
    change read (result x c (.ring r.val 0)).val (.cut i j)=some c
    rw [reads,switched,if_neg (by simpa using (ring_component u (show r.val≤L+1 by omega) (.cut i j)).not.mpr (by simp))]
    exact u i hi j hj
private theorem row_entry {L} {x : State L} {c} (u : Uniform x c) (p : Option (Ring L)) (v : Ring L) :
    read (chooseRow x c p).val (.ring v.val 0)=
      if p=some v then (read x.val (.ring v.val 0)).map (flip c) else read x.val (.ring v.val 0) := by
  cases p with
  | none => rfl
  | some r =>
    have test : Path (Related 6 L x.val c) (.ring r.val 0) (.ring v.val 0) ↔ r=v := by
      rw [ring_component u (show r.val≤L+1 by omega)]
      constructor
      · rintro ⟨_,e,_⟩; exact Fin.ext (Key.ring.inj e).1.symm
      · rintro rfl; exact ⟨0,rfl,size_pos ..⟩
    simp only [chooseRow,reads,switched,test,Option.some.injEq]
private theorem spare {L} (le : 1≤L) (p q : Option (Ring L)) :
    ∃ t : Ring L, p≠some t ∧ q≠some t := by
  classical
  let a : Ring L := ⟨0,by omega⟩
  let b : Ring L := ⟨1,by omega⟩
  let c : Ring L := ⟨2,by omega⟩
  by_contra! no
  have cover (t : Ring L) : p=some t ∨ q=some t := by
    by_cases h : p=some t
    · exact .inl h
    · exact .inr (no t h)
  have ab : a≠b := fun eq => by have := congrArg Fin.val eq; contradiction
  have ac : a≠c := fun eq => by have := congrArg Fin.val eq; contradiction
  have bc : b≠c := fun eq => (by decide : (1:Nat)≠2) (congrArg Fin.val eq)
  have ha := cover a
  have hb := cover b
  have hc := cover c
  grind
private theorem row_injective {L} (le : 1≤L) {x : State L} {c} (u : Uniform x c) :
    Function.Injective (fun p : Option (Ring L) => (Quotient.mk _ (chooseRow x c p) : Orbits L .all)) := by
  intro p q eq
  obtain ⟨σ,rep⟩ := Quotient.exact eq
  change σ • chooseRow x c q=chooseRow x c p at rep
  have names (k : Key) : (read (chooseRow x c q).val k).map σ=read (chooseRow x c p).val k := by rw [← read_names,rep]
  have sc := names (.cut 0 0)
  rw [row_cuts u p 0 (by omega) 0 (by decide),row_cuts u q 0 (by omega) 0 (by decide)] at sc
  obtain ⟨t,tp,tq⟩ := spare le p q
  obtain ⟨d,rd,diff⟩ := ring_read u (r:=t.val) (by omega) (size_pos ..)
  have sd := names (.ring t.val 0)
  rw [row_entry u p t,row_entry u q t,if_neg tp,if_neg tq,rd] at sd
  have trivial : σ=1 := (by native_decide : ∀ (τ : Names) (a b : Color), a≠b → τ a=a → τ b=b → τ=1)
    σ d c diff (Option.some.inj sd) (Option.some.inj sc)
  have equal (v : Ring L) : p=some v ↔ q=some v := by
    obtain ⟨b,rb,bc⟩ := ring_read u (r:=v.val) (by omega) (size_pos ..)
    have xy := names (.ring v.val 0)
    rw [row_entry u p v,row_entry u q v,rb,trivial] at xy
    have moved : flip c b≠b := (by decide : ∀ (c b : Color), b≠c → flip c b≠b) c b bc
    constructor
    · intro hp
      by_contra hq
      rw [if_pos hp,if_neg hq] at xy
      exact moved (Option.some.inj xy).symm
    · intro hq
      by_contra hp
      rw [if_pos hq,if_neg hp] at xy
      exact moved (Option.some.inj xy)
  cases p with
  | none => cases q with | none => rfl | some v => exact (equal v).mpr rfl
  | some v => exact ((equal v).mp rfl).symm

private theorem enumerates {L} (le : 1≤L) {x : State L} {c} (u : Uniform x c) (q : Orbits L .all) :
    ((graph L .all).Adj (Quotient.mk _ x) q ∧ kind q=.mono) ↔
      ∃ r : Ring L, Quotient.mk _ (chooseRow x c (some r))=q := by
  constructor
  · rintro ⟨adj,mono⟩
    obtain ⟨y,rfl,switch⟩ := from_source x adj
    obtain ⟨d,v⟩ := (mono_iff y).mp mono
    obtain ⟨o,k,active,move⟩ := switch
    have fixed : MatchingPaths.Fixed o x.val y.val := by
      intro a
      rw [move,changed]
      split
      · exact (by decide : ∀ (j : Color) (v : Option Color), v=some j ↔ v.map (flip j)=some j) o _
      · rfl
    have same : c=o := Classical.byContradiction (fun ne => adj.1 (palette u v fixed ne))
    subst o
    obtain ⟨r,i,rfl,live⟩ := (active_iff u _).mp active
    let t : Ring L := ⟨r,by have := live.1; omega⟩
    have connected := (ring_component u live.1 (.ring r i)).mpr ⟨i,rfl,live.2⟩
    have paths (a : Key) : Path (Related 6 L x.val c) (.ring r 0) a ↔
        Path (Related 6 L x.val c) (.ring r i) a := ⟨fun h => .trans (.symm connected) h,fun h => .trans connected h⟩
    refine ⟨t,congrArg (Quotient.mk _) (read_injective _ _ (fun a => ?_))⟩
    change read (result x c (.ring r 0)).val a=read y.val a
    rw [reads,move]; change switched 6 L x.val c (.ring r 0) a=switched 6 L x.val c (.ring r i) a
    by_cases hit : Path (Related 6 L x.val c) (.ring r 0) a
    · simp [switched,hit,(paths a).mp hit]
    · simp [switched,hit,mt (paths a).mpr hit]
  · rintro ⟨r,rfl⟩
    have distinct : (Quotient.mk _ x : Orbits L .all)≠Quotient.mk _ (chooseRow x c (some r)) :=
      fun h => by have no := row_injective le u (a₁:=none) (a₂:=some r) h; contradiction
    have hr : r.val≤L+1 := by omega
    exact ⟨⟨distinct,x,chooseRow x c (some r),rfl,rfl,c,.ring r.val 0,
      (active_iff u _).mpr ⟨_,_,rfl,hr,size_pos ..⟩,reads x c _⟩,
      (mono_iff _).mpr ⟨c,row_cuts u (some r)⟩⟩

/-- Each of the k+1 horizontal rings gives exactly one distinct
monochromatic neighbor in the full global-color quotient. -/
theorem horizontal (L : Nat) (le : 1≤L) (q : Orbits L .all) (h : kind q=.mono) :
    neighbors (graph L .all) kind q .mono=L+2 := by
  classical
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  obtain ⟨c,u⟩ := (mono_iff x).mp h
  let S := {z : Orbits L .all // (graph L .all).Adj (Quotient.mk _ x) z ∧ kind z=.mono}
  let f (r : Ring L) : S := ⟨_,(enumerates le u _).mpr ⟨r,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq
      exact Option.some.inj (row_injective le u (a₁:=some a) (a₂:=some b) (congrArg Subtype.val eq))
    · intro s
      obtain ⟨r,er⟩ := (enumerates le u s.val).mp s.property
      exact ⟨r,Subtype.ext er⟩
  have count := Fintype.card_congr (Equiv.ofBijective f bij).symm
  simpa [neighbors,S,Fintype.card_subtype,Finset.sum_boole,Ring] using count

/-- The remaining count for the exact odd cut is confined to mixed sources. -/
theorem sharp_of_mixed (t : Nat)
    (mixed : ∀ v, kind v=.mixed → neighbors (graph (4+2*t) .all) kind v .mono=1 ∧
      neighbors (graph (4+2*t) .all) kind v .mixed=2 ∧ neighbors (graph (4+2*t) .all) kind v .balanced=1) :
    ∃ h : 2≤Fintype.card (Orbits (4+2*t) .all),
      Spectral.conductance (graph (4+2*t) .all) (atKind kind .mono)=3/((5+2*t:Nat)+4:ℝ) ∧
      Spectral.conductance (graph (4+2*t) .all) (nb kind)=3/((5+2*t:Nat)+16:ℝ) ∧
      Spectral.gap (graph (4+2*t) .all) h≤6/((5+2*t:Nat)+16:ℝ) := by
  apply sharp_of_neighbors t _ mixed
  intro v mono
  rw [horizontal _ (by omega) v mono]
  omega
end ParityTunneling.MonoNeighbors
