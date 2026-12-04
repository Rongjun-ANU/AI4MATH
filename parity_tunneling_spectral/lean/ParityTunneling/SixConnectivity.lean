import ParityTunneling.TubeConnectivity

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The full six-fold graph is connected at odd lengths. At even lengths its
balanced and nonbalanced sectors are the two components. -/
namespace ParityTunneling.SixConnectivity
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open SixOrbits PhysicalMoves MatchingPaths TubeConnectivity
private def balanced {L} (x : Full 6 L) := Sector.balanced.accepts x.val.cap.boundary=true
private def pack {L} (x : Full 6 L) (h : balanced x) : Labeled L .balanced :=
  ⟨x.val,x.property.1,x.property.2.1,h⟩
private theorem bal_code {L} (x : Full 6 L) : balanced x ↔ (record x).val∈closedCodes 6 L Sector.balanced.accepts := by
  constructor
  · intro h
    obtain ⟨xs,hx,run⟩ := GraphRows.complete (pack x h).property
    have eq := GraphRows.injective 6 L (by decide) Sector.all.accepts (record x).property (code_all hx)
      ((TubeConnectivity.decoded x).trans run.symm)
    rwa [eq]
  · intro codes
    obtain ⟨y,run,ok⟩ := GraphRows.sound 6 L _ codes
    have eq := Option.some.inj (run.symm.trans (TubeConnectivity.decoded x))
    change Sector.balanced.accepts x.val.cap.boundary=true
    rw [← eq]; exact ok.2.2
private theorem nonbal_code {L} (x : Full 6 L) (h : ¬balanced x) : (record x).val∈closedCodes 6 L nonbalanced :=
  ((sixfold_sector_split _ _).mp (record x).property).resolve_left (fun v => h ((bal_code x).mpr v))
private theorem even_phase {L} (le : 1≤L) (even : (L+1)%2=0) (x : Full 6 L) : balanced x ↔ phase x=0 := by
  constructor
  · intro h
    simpa [even] using sixfold_balanced_residue (L+1) (by omega) ((bal_code x).mp h)
  · intro h
    by_contra n
    have two := sixfold_nonbalanced_residue (L+1) (by omega) (nonbal_code x n)
    change (residue (record x).val)=0 at h
    rw [h] at two; contradiction
private theorem even_keep {L} (le : 1≤L) (even : (L+1)%2=0) {x y : Full 6 L} (e : One x y) : balanced x ↔ balanced y := by
  rw [even_phase le even,even_phase le even,one_phase (Or.inr rfl) e]
private theorem bal_path {L} (le : 1≤L) {a b : Full 6 L} (ha : balanced a) (hb : balanced b) : Path One a b :=
  from_matched (Or.inr rfl) (fun _ => code_all) (sixfold_balanced_connected (L+1) (by omega) _ _
    ((bal_code a).mp ha) ((bal_code b).mp hb))
private theorem nonbal_path {L} {a b : Full 6 L} (ha : ¬balanced a) (hb : ¬balanced b) : Path One a b :=
  from_matched (Or.inr rfl) (fun _ => code_all) (sixfold_nonbalanced_connected L _ _ (nonbal_code a ha) (nonbal_code b hb))
private theorem all_path {L} {x y : Full 6 L} (p : Path One x y) :
    (graph L .all).Reachable (Quotient.mk _ x) (Quotient.mk _ y) :=
  toReach (PortGluing.map_path (W:=(graph L .all).Adj) (fun x : Full 6 L => Quotient.mk _ x)
    (fun {u v} e => orbitStep (fun ne => ⟨ne,u,v,rfl,rfl,e⟩)) p)
private theorem range_iff {L} (x : Full 6 L) :
    (Quotient.mk _ x : Orbits L .all)∈Set.range (OddGap.inclusion L) ↔ balanced x := by
  constructor
  · rintro ⟨q,eq⟩
    obtain ⟨a,rfl⟩ := Quotient.exists_rep q
    obtain ⟨s,hs⟩ := (Quotient.exact eq : MulAction.orbitRel Names (Labeled L .all) (OddGap.allNames a) x)
    change s • x=OddGap.allNames a at hs
    have orig : OddGap.allNames (s⁻¹ • a)=x := by
      change s⁻¹ • OddGap.allNames a=x; rw [← hs]; simp
    rw [← orig]; exact (s⁻¹ • a).property.2.2
  · exact fun h => ⟨Quotient.mk _ (pack x h),rfl⟩
private theorem range_keep {L} (le : 1≤L) (even : (L+1)%2=0) {x y}
    (adj : (graph L .all).Adj x y) :
    x∈Set.range (OddGap.inclusion L) ↔ y∈Set.range (OddGap.inclusion L) := by
  obtain ⟨_,a,b,rfl,rfl,e⟩ := adj
  rw [range_iff,range_iff]; exact even_keep le even e

theorem balanced_adj {L} (a b : Orbits L .balanced) :
    (graph L .all).Adj (OddGap.inclusion L a) (OddGap.inclusion L b) ↔ (graph L .balanced).Adj a b := by
  refine ⟨?_,OddGap.preserves_adj⟩
  rintro ⟨ne,x,y,ex,ey,one⟩
  have lift (q : Orbits L .balanced) (v : Full 6 L) (eq : Quotient.mk _ v=OddGap.inclusion L q) :
      ∃ z : Labeled L .balanced, z.val=v.val ∧ Quotient.mk _ z=q := by
    have h := (range_iff v).mp ⟨q,eq.symm⟩
    exact ⟨pack v h,rfl,(OddGap.inclusion L).injective eq⟩
  obtain ⟨u,eu,ua⟩ := lift a x ex
  obtain ⟨v,ev,vb⟩ := lift b y ey
  exact ⟨fun eq => ne (congrArg _ eq),u,v,ua,vb,by rwa [eu,ev]⟩

noncomputable def balancedIso (L : Nat) : (graph L .balanced) ≃g
    (graph L .all).induce (Set.range (OddGap.inclusion L)) where
  toEquiv := Equiv.ofInjective _ (OddGap.inclusion L).injective
  map_rel_iff' := balanced_adj _ _

theorem even_components (L : Nat) (le : 1≤L) (even : (L+1)%2=0) (x y : Orbits L .all) :
    (graph L .all).Reachable x y ↔ (x∈Set.range (OddGap.inclusion L) ↔ y∈Set.range (OddGap.inclusion L)) := by
  constructor
  · rintro ⟨walk⟩
    induction walk with
    | nil => rfl
    | cons e _ ih => exact (range_keep le even e).trans ih
  · induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
        rw [range_iff,range_iff]
        intro same
        by_cases h : balanced a
        · exact all_path (bal_path le h (same.mp h))
        · exact all_path (nonbal_path h (fun v => h (same.mpr v)))

theorem balanced_connected (L : Nat) (len : 3≤L) (even : (L+1)%2=0) : (graph L .balanced).Connected := by
  have size := balanced_quotient_larger L len
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at size
  rw [SimpleGraph.connected_iff]
  refine ⟨?_,Fintype.card_pos_iff.mp (by omega)⟩
  intro x y
  induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
      let proj (z : Full 6 L) (hz : balanced z) : Orbits L .balanced := Quotient.mk _ (pack z hz)
      have p := transport (S:=(graph L .balanced).Adj) proj (even_keep (by omega) even)
        (fun {u v} e hu hv => orbitStep (fun ne => ⟨ne,pack u hu,pack v hv,rfl,rfl,e⟩))
        (bal_path (a:=OddGap.allNames a) (b:=OddGap.allNames b) (by omega) a.property.2.2 b.property.2.2)
        a.property.2.2 b.property.2.2
      exact toReach p

theorem even_largest (L : Nat) (len : 3≤L) (even : (L+1)%2=0) (a : Orbits L .balanced) :
    (∀ z, (graph L .all).Reachable (OddGap.inclusion L a) z ↔ z∈Set.range (OddGap.inclusion L)) ∧
    (∀ b, b∉Set.range (OddGap.inclusion L) →
      Nat.card {z // (graph L .all).Reachable b z} < Nat.card (Orbits L .balanced)) := by
  classical
  constructor
  · intro z
    simpa [even_components L (by omega) even,Set.mem_range_self]
  · intro b outside
    let inc := OddGap.inclusion L
    have embed : Nat.card {z // (graph L .all).Reachable b z} ≤ Nat.card {z // z∉Set.range inc} := by
      let f (t : {z // (graph L .all).Reachable b z}) : {z // z∉Set.range inc} :=
        ⟨t.val,fun h => outside (((even_components L (by omega) even b t.val).mp t.property).mpr h)⟩
      exact Nat.card_le_card_of_injective f (fun _ _ e => Subtype.ext
        (congrArg (fun z : {z // z∉Set.range inc} => z.val) e))
    have count := OddGap.all_count L
    have lt := balanced_quotient_larger L len
    have image : Fintype.card {z // z∈Set.range inc}=Fintype.card (Orbits L .balanced) :=
      Fintype.card_congr (Equiv.ofInjective inc inc.injective).symm
    simp only [Nat.card_eq_fintype_card] at embed lt ⊢
    rw [Fintype.card_subtype_compl,image] at embed
    omega

theorem odd_connected (L : Nat) (len : 2≤L) (odd : (L+1)%2=1) : (graph L .all).Connected := by
  obtain ⟨a,ab,b,bn,shared⟩ := sixfold_odd_shared_matching (L+1) (by omega) odd
  let v : Full 6 L := WidthRows.physical ⟨a,code_all ab⟩
  let z : Full 6 L := WidthRows.physical ⟨b,code_all bn⟩
  have va : decode L a=some v.val := WidthRows.decoded ⟨a,code_all ab⟩
  have zb : decode L b=some z.val := WidthRows.decoded ⟨b,code_all bn⟩
  have rv : (record v).val=a := GraphRows.injective 6 L (by decide) _ (record v).property (code_all ab)
    ((TubeConnectivity.decoded v).trans va.symm)
  have rz : (record z).val=b := GraphRows.injective 6 L (by decide) _ (record z).property (code_all bn)
    ((TubeConnectivity.decoded z).trans zb.symm)
  have cross := decompose (Or.inr rfl) v z .blue ((CodeMatching.agree_iff (Or.inr rfl) .blue (code_all ab)
    (code_all bn) va zb).mp shared)
  have toCenter (x : Full 6 L) : Path One x v := by
    by_cases bal : balanced x
    · exact bal_path (by omega) bal ((bal_code v).mpr (rv ▸ ab))
    · have other : Path One x z := from_matched (Or.inr rfl) (fun _ => code_all)
        (sixfold_nonbalanced_connected L _ _ (nonbal_code x bal) (rz ▸ bn))
      exact .trans other (.symm cross)
  rw [SimpleGraph.connected_iff]
  refine ⟨?_,⟨Quotient.mk _ v⟩⟩
  intro p q
  induction p using Quotient.inductionOn with | _ x =>
    induction q using Quotient.inductionOn with | _ y =>
      exact all_path (.trans (toCenter x) (.symm (toCenter y)))
end ParityTunneling.SixConnectivity
