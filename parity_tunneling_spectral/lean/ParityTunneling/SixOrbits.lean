import ParityTunneling.TubeCounts
import Tait.NanotubeCircuitVertices
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.NodupEquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The six-fold tube as actual edge colors modulo all permutations of the
three colors. Each orbit has six lifts, since the three incident edges at
a cap vertex use all three colors. -/
namespace ParityTunneling.SixOrbits
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows

private instance : Fintype Color := Fintype.ofList colors mem_colors
abbrev Names := Equiv.Perm Color
def mapCap (σ : Names) : CapEdges → CapEdges
  | .north u r => .north (u.map σ) (r.map σ)
  | .belt g u r => .belt (mapCap σ g) (u.map σ) (r.map σ)

def recolor (σ : Names) (x : EdgeColoring) : EdgeColoring :=
  ⟨mapCap σ x.cap,x.south.map σ⟩

private theorem mapped_boundary (σ : Names) (g : CapEdges) :
    (mapCap σ g).boundary=g.boundary.map σ := by cases g <;> rfl

private theorem map_ring {s e : Word} (σ : Names) (h : ProperCircuit s e) :
    ProperCircuit (s.map σ) (e.map σ) := by
  obtain ⟨seed,h⟩ := h
  refine ⟨σ seed,?_⟩
  have aux {u r i f} (w : Walk u i r f) : Walk (u.map σ) (σ i) (r.map σ) (σ f) := by
    induction w with
    | nil => exact .nil _
    | cons proper _ ih =>
      exact .cons ⟨σ.injective.ne proper.1,σ.injective.ne proper.2.1,σ.injective.ne proper.2.2⟩ ih
  exact aux h

private theorem map_strip (σ : Names) (f : Bool) (u v : Word) :
    stripSpokes f (u.map σ) (v.map σ) = (stripSpokes f u v).map σ := by
  have ornt (a : Word) : orient f (a.map σ) = (orient f a).map σ := by
    cases a <;> cases f <;> simp [orient]
  have rot (a : Word) : rotate (a.map σ)=(rotate a).map σ := by cases a <;> simp [rotate]
  have w (a b : Word) : weave (a.map σ) (b.map σ)=(weave a b).map σ := by
    induction a generalizing b with
    | nil => cases b <;> rfl
    | cons a as ih => cases b <;> simp [weave,ih]
  rw [stripSpokes,stripSpokes,ornt,ornt,rot,w]

private theorem map_cap_proper (σ : Names) {w L g} (h : ProperCap w L g) : ProperCap w L (mapCap σ g) := by
  induction h with
  | pole width ring => exact .pole (by simpa using width) (map_ring σ ring)
  | belt prior width ring ih =>
    apply ProperCap.belt ih (by simpa using width)
    rw [mapped_boundary,map_strip]
    exact map_ring σ ring

private theorem sector_rename (s : Sector) (σ : Names) (v : Word) (width : v.length=6) :
    s.accepts (v.map σ)=s.accepts v := by
  have test (c : Sector) : ∀ τ : Names, (words 6).all (fun u =>
      c.accepts (u.map τ) == c.accepts u)=true := by
    cases c <;> native_decide
  exact eq_of_beq (List.all_eq_true.mp (test s σ) v ((mem_words _ _).mpr width))

abbrev Labeled (L : Nat) (s : Sector) := {x : EdgeColoring // IsProper 6 L s.accepts x}

private def act (σ : Names) {L s} (x : Labeled L s) : Labeled L s :=
  ⟨recolor σ x.val,map_cap_proper σ x.property.1,
    by simpa [recolor,mapped_boundary] using map_ring σ x.property.2.1,
    by simpa [recolor,mapped_boundary,sector_rename s σ _ x.property.1.width] using x.property.2.2⟩

instance {L s} : MulAction Names (Labeled L s) where
  smul := fun σ x => act σ x
  one_smul x := by
    have h (g : CapEdges) : mapCap 1 g=g := by induction g <;> simp_all [mapCap]
    apply Subtype.ext
    change recolor 1 x.val = x.val
    cases x with | mk y _ => cases y; simp [recolor,h]
  mul_smul σ τ x := by
    have h (g : CapEdges) : mapCap (σ*τ) g=mapCap σ (mapCap τ g) := by
      induction g <;> simp_all [mapCap,List.map_map,Function.comp_def]
    apply Subtype.ext
    change recolor (σ*τ) x.val = recolor σ (recolor τ x.val)
    cases x with | mk y _ => cases y; simp [recolor,h,List.map_map,Function.comp_def]

private theorem names_at_pole {L s} (x : Labeled L s) (σ τ : Names)
    (lower : x.val.cap.boundary.map σ = x.val.cap.boundary.map τ)
    (ring : x.val.south.map σ = x.val.south.map τ) : σ=τ := by
  obtain ⟨a,b,c,ha,hb,hc,ab,bc,ca⟩ := (circuit_iff_vertices _ _).mp x.property.2.1 |>.2 0
    (by rw [x.property.1.width]; decide)
  have exhaustive : ∀ u v w t : Color, u≠v → v≠w → w≠u → t=u ∨ t=v ∨ t=w := by decide
  ext t
  rcases exhaustive a b c t ab bc ca with h|h|h
  · exact h ▸ List.map_inj_left.mp lower a (List.mem_of_getElem? ha)
  · exact h ▸ List.map_inj_left.mp ring b (List.mem_of_getLast? hb)
  · exact h ▸ List.map_inj_left.mp ring c (List.mem_of_getElem? hc)

/-- The physical edge labels at the first south-cap vertex distinguish
all six actions, inside every conserved sector. -/
theorem action_free {L s} (x : Labeled L s) : Function.Injective (fun σ : Names => σ • x) := by
  intro σ τ eq
  have fields := congrArg Subtype.val eq
  change recolor σ x.val = recolor τ x.val at fields
  exact names_at_pole x σ τ
    (by simpa only [recolor,mapped_boundary] using congrArg (fun a : EdgeColoring => a.cap.boundary) fields)
    (congrArg EdgeColoring.south fields)

abbrev Orbits (L : Nat) (s : Sector) := MulAction.orbitRel.Quotient Names (Labeled L s)

abbrev CodeAt (L : Nat) (s : Sector) := {x // x∈closedCodes 6 L s.accepts}
noncomputable def physical {L s} (x : CodeAt L s) : Labeled L s :=
  ⟨(sound 6 L s.accepts x.property).choose,(sound 6 L s.accepts x.property).choose_spec.2⟩
theorem decoded {L s} (x : CodeAt L s) : decode L x.val=some (physical x).val :=
  (sound 6 L s.accepts x.property).choose_spec.1
noncomputable def orbit {L s} (x : CodeAt L s) : Orbits L s := Quotient.mk _ (physical x)

def northCut : CapEdges → Word
  | .north u _ => u
  | .belt g _ _ => northCut g
def opposite (v : Word) := decide (v[0]?=v[3]?)
private theorem opposite_map (σ : Names) (v : Word) : opposite (v.map σ)=opposite v := by
  simp only [opposite,List.getElem?_map]
  cases h : v[0]? <;> cases e : v[3]? <;> simp [σ.injective.eq_iff]
private theorem north_map (σ : Names) (g : CapEdges) : northCut (mapCap σ g)=(northCut g).map σ := by
  induction g <;> simp_all [northCut,mapCap]

def polar {L s} : Orbits L s → Bool := Quotient.lift (fun x : Labeled L s => opposite (northCut x.val.cap)) (by
  rintro x y ⟨σ,h⟩
  change σ • y=x at h
  subst x
  change opposite (northCut (mapCap σ y.val.cap))=opposite (northCut y.val.cap)
  rw [north_map,opposite_map])

theorem read_relabel {L s} (σ : Names) (x : Labeled L s) : (σ • x).val=recolor σ x.val := rfl
theorem polar_at {L s} (x : Labeled L s) : polar (Quotient.mk _ x)=opposite (northCut x.val.cap) := rfl

private theorem decoded_north {L v xs g} (hx : xs∈codes L v) (d : decodeCap L v xs=some g) :
    xs.getLast?.map Tile.upper=some (northCut g) := by
  induction L generalizing v xs g with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp [decodeCap] at d
    subst g
    simpa [northCut] using (pole_local hp).1
  | succ L ih =>
    obtain ⟨p,_,tail⟩ := List.mem_flatMap.mp hx
    obtain ⟨ts,hts,rfl⟩ := List.mem_map.mp tail
    cases dd : decodeCap L p.upper ts with
    | none => simp [decodeCap,dd] at d
    | some lower =>
      simp [decodeCap,dd] at d
      subst g
      have ne : ts≠[] := by rintro rfl; cases L <;> simp [decodeCap] at dd
      simpa [northCut,List.getLast?_cons_of_ne_nil ne] using ih hts dd

theorem projected_polar {L s} (x : CodeAt L s) :
    polar (orbit x)=x.val.getLast?.any (fun p => opposite p.upper) := by
  obtain ⟨p,_,tail⟩ := List.mem_flatMap.mp x.property
  obtain ⟨xs,hxs,eq⟩ := List.mem_map.mp tail
  have d := decoded x
  rw [← eq] at d ⊢
  cases dd : decodeCap L p.upper xs with
  | none => simp [decode,dd] at d
  | some cap =>
    have h := decoded_north hxs dd
    have ne : xs≠[] := by rintro rfl; cases L <;> simp [decodeCap] at dd
    have fields := Option.some.inj (by simpa only [decode,dd,Option.map_some] using d)
    change opposite (northCut (physical x).val.cap)=_
    rw [← fields,List.getLast?_cons_of_ne_nil ne]
    cases e : xs.getLast? with
    | none => simp [e] at h
    | some t => simpa [e] using congrArg opposite (Option.some.inj (by simpa only [e,Option.map_some] using h)).symm

private theorem pole_fields {L s} (x : CodeAt L s) {p : Tile} (start : x.val.head?=some p) :
    (physical x).val.cap.boundary=p.upper ∧ (physical x).val.south=ringEdges p.upper.length p := by
  obtain ⟨q,hq,part⟩ := List.mem_flatMap.mp x.property
  obtain ⟨xs,hxs,eq⟩ := List.mem_map.mp part
  have qp : q=p := Option.some.inj (by simpa only [← eq,List.head?_cons] using start)
  subst q
  obtain ⟨g,dg,_,up⟩ := cap_sound 6 L (ends_good hq).1 hxs
  have dc := decoded x
  rw [← eq,decode,dg] at dc
  have ge := Option.some.inj dc
  exact ⟨(congrArg (fun t : EdgeColoring => t.cap.boundary) ge).symm.trans up,
    (congrArg EdgeColoring.south ge).symm⟩

/-- On any collection of physical codes with a fixed south pole, projection
to the genuine global-color quotient is injective. -/
theorem fixed_pole_injective {L s} (x y : CodeAt L s) (pole : x.val.head?=y.val.head?)
    (eq : orbit x=orbit y) : x=y := by
  obtain ⟨p,_,part⟩ := List.mem_flatMap.mp x.property
  obtain ⟨xs,_,start⟩ := List.mem_map.mp part
  have px : x.val.head?=some p := by rw [← start]; rfl
  have hx := pole_fields x px
  have hy := pole_fields y (pole.symm.trans px)
  obtain ⟨σ,hσ⟩ := Quotient.exact eq
  have fields := congrArg Subtype.val hσ
  change recolor σ (physical y).val=(physical x).val at fields
  have lo := congrArg (fun t : EdgeColoring => t.cap.boundary) fields
  have ri := congrArg EdgeColoring.south fields
  change (mapCap σ (physical y).val.cap).boundary=_ at lo
  change (physical y).val.south.map σ=_ at ri
  rw [mapped_boundary,hx.1,← hy.1] at lo
  rw [hx.2,← hy.2] at ri
  have idσ := names_at_pole (physical y) σ 1 (by simpa using lo) (by simpa using ri)
  change σ • physical y=physical x at hσ
  rw [idσ,one_smul] at hσ
  apply Subtype.ext
  exact GraphRows.injective 6 L (by decide) _ x.property y.property
    ((decoded x).trans ((congrArg (fun z => some z.val) hσ.symm).trans (decoded y).symm))

noncomputable def withNames {L s} : Labeled L s ≃ Orbits L s × Names := by
  classical
  have orb (q : Orbits L s) : Names ≃ q.orbit := by
    apply Classical.choice
    induction q using Quotient.inductionOn with
    | _ a =>
      change Nonempty (Names ≃ (MulAction.orbit Names a))
      exact ⟨Equiv.ofBijective (fun σ => ⟨σ • a,⟨σ,rfl⟩⟩)
        ⟨fun _ _ e => action_free a (congrArg Subtype.val e),fun ⟨_,σ,rfl⟩ => ⟨σ,rfl⟩⟩⟩
  exact ((MulAction.selfEquivSigmaOrbits' Names (Labeled L s)).trans
    (Equiv.sigmaCongrRight (fun q => (orb q).symm))).trans (Equiv.sigmaEquivProd _ Names)

theorem names_count : Nat.card Names=6 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_perm]
  have : Fintype.card Color=3 := by native_decide
  rw [this]; decide

theorem six_labels {L s} : Nat.card (Labeled L s) = 6*Nat.card (Orbits L s) := by
  rw [Nat.card_congr (withNames (L:=L) (s:=s)),Nat.card_prod,names_count,Nat.mul_comm]

private theorem join_nodup (ps : List Tile) (tails : Word → List Code) (nd : ps.Nodup)
    (rest : ∀ p∈ps, (tails p.upper).Nodup) :
    (ps.flatMap (fun p => (tails p.upper).map (p::·))).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro p hp
    exact List.pairwise_map.mpr ((rest p hp).imp (fun ne eq => ne (List.cons.inj eq).2))
  · apply nd.imp
    intro p q ne a ha b hb eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact ne (List.cons.inj eq).1

private theorem enumerated_once (L : Nat) (s : Sector) :
    (closedCodes 6 L s.accepts).Nodup := by
  have base : (words 6).all (fun v => decide (codes 0 v).Nodup)=true := by native_decide
  have localB : ∀ f : Bool, (words 6).all (fun v => decide (beltTiles f v).Nodup)=true := by native_decide
  have inner (t : Nat) (v : Word) (hv : v.length=6) : (codes t v).Nodup := by
    induction t generalizing v with
    | zero => exact of_decide_eq_true (List.all_eq_true.mp base v ((mem_words _ _).mpr hv))
    | succ t ih =>
      refine join_nodup _ _ (of_decide_eq_true (List.all_eq_true.mp (localB _) v ((mem_words _ _).mpr hv))) ?_
      exact fun p hp => ih _ ((tile_belt _ _ _ hp).length_eq.trans hv)
  have e : (ends 6 s.accepts).Nodup := by cases s <;> native_decide
  exact join_nodup _ _ e (fun p hp => inner L p.upper (ends_good hp).1)

noncomputable def physicalEquiv {L s} : CodeAt L s ≃ Labeled L s := Equiv.ofBijective physical (by
  constructor
  · intro x y eq
    exact Subtype.ext (injective 6 L (by decide) _ x.property y.property
      ((decoded x).trans ((congrArg (fun t => some t.val) eq).trans (decoded y).symm)))
  · intro y
    obtain ⟨x,hx,eq⟩ := GraphRows.complete y.property
    exact ⟨⟨x,hx⟩,Subtype.ext (Option.some.inj ((decoded ⟨x,hx⟩).symm.trans eq))⟩)

noncomputable def indexWithNames (L : Nat) (s : Sector) :
    Fin (closedCodes 6 L s.accepts).length ≃ Orbits L s × Names :=
  ((List.Nodup.getEquiv _ (enumerated_once L s)).trans physicalEquiv).trans withNames

theorem index_orbit (L : Nat) (s : Sector) (i : Fin (closedCodes 6 L s.accepts).length) :
    (indexWithNames L s i).1=orbit ⟨(closedCodes 6 L s.accepts)[i.val],List.getElem_mem i.isLt⟩ := rfl

theorem physical_card (L : Nat) (s : Sector) :
    Nat.card (Labeled L s) = (closedCodes 6 L s.accepts).length := by
  let e := (List.Nodup.getEquiv _ (enumerated_once L s)).trans physicalEquiv
  simpa using Nat.card_congr e.symm

theorem quotient_count (L : Nat) (s : Sector) :
    TubeCounts.closed 6 L s.accepts = 6*(Nat.card (Orbits L s):Int) := by
  unfold TubeCounts.closed
  rw [← physical_card,six_labels]
  rfl

/-- Both exact nonbalanced quotient sector sizes for k=L+1. -/
theorem nonbalanced_quotient_sizes (L : Nat) :
    Nat.card (Orbits L .monochromatic) = 2^(L+1) ∧ Nat.card (Orbits L .twoColors)=3*2^(L+1) := by
  obtain ⟨a,b⟩ := TubeCounts.nonbalanced_sizes L
  rw [quotient_count] at a b
  have m : (Nat.card (Orbits L .monochromatic) : Int) = 2^(L+1) := by rw [pow_succ]; omega
  have t : (Nat.card (Orbits L .twoColors) : Int) = 3*2^(L+1) := by rw [pow_succ]; omega
  exact ⟨by exact_mod_cast m,by exact_mod_cast t⟩

theorem balanced_quotient_larger (L : Nat) (hL : 3≤L) :
    Nat.card (Orbits L .monochromatic) + Nat.card (Orbits L .twoColors) <
      Nat.card (Orbits L .balanced) := by
  have h := TubeCounts.balanced_larger L hL
  simp only [quotient_count] at h
  omega

theorem balanced_quotient_growth (L : Nat) :
    20*Nat.card (Orbits L .balanced) ≤ Nat.card (Orbits (L+2) .balanced) := by
  have h := TubeCounts.balanced_growth L
  simp only [quotient_count] at h
  omega

/-- For every odd k=5+2t the balanced quotient alone already contains
more vertices than the proposed (k+16)2^k nonbalanced volume. -/
theorem odd_balanced_lower (t : Nat) :
    (5+2*t+16)*2^(5+2*t) < Nat.card (Orbits (4+2*t) .balanced) := by
  induction t with
  | zero =>
    have e : TubeCounts.closed 6 4 Sector.balanced.accepts = 72192 := by native_decide
    rw [quotient_count] at e
    change 672 < Nat.card (Orbits 4 .balanced)
    omega
  | succ t ih =>
    have grow := balanced_quotient_growth (4+2*t)
    have coeff : 4*(5+2*(t+1)+16) ≤ 20*(5+2*t+16) := by omega
    calc
      _ = (4*(5+2*(t+1)+16))*2^(5+2*t) := by rw [show 5+2*(t+1)=5+2*t+2 by omega,pow_add]; ring
      _ ≤ 20*((5+2*t+16)*2^(5+2*t)) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ coeff
      _ < 20*Nat.card (Orbits (4+2*t) .balanced) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ _ := by simpa only [show 4+2*(t+1)=4+2*t+2 by omega] using grow

end ParityTunneling.SixOrbits
