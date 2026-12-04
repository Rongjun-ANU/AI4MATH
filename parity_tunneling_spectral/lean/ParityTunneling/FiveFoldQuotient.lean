import ParityTunneling.FiveFold
import Tait.TubeTheorems
import Mathlib.Logic.Equiv.Basic

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The global colour action on all physical five-fold tube records and their
canonical representatives. A terminal cut fixes the majority name and then
the name of the first minority spoke. -/

namespace ParityTunneling.FiveFoldQuotient
open Tait.Nanotube Tait.Nanotube.Connectivity
abbrev Perm := Tait.Frame

private def number : Color → Fin 3 | .red => 0 | .green => 1 | .blue => 2
private def colour (i : Fin 3) : Color := (⟨.red,.green,.blue⟩ : Tait.Triple Color).get i
def paint (s : Perm) (c : Color) := colour ((Tait.colors s).get (number c))
private def inv (s : Perm) : Perm := ([0,1,2,4,3,5] : List Perm)[s.val]!
private def compose := Tait.permute
private def turn (s : Perm) (n r : Residue) := if Tait.positive s then r else n-r
private def masks (s : Perm) (m : Marks) : Marks :=
  ⟨m.atColor (paint (inv s) .red), m.atColor (paint (inv s) .green),
   m.atColor (paint (inv s) .blue)⟩

def renameTile (s : Perm) (n : Residue) (p : Tile) : Tile :=
  ⟨p.upper.map (paint s),paint s p.seed,turn s n p.offset,p.edgeColors.map (paint s),masks s p.marks⟩

private theorem paint_comp (s t : Perm) (c : Color) :
    paint s (paint t c) = paint (compose s t) c := by
  cases c <;> decide +revert

private theorem paint_id (c : Color) : paint 0 c = c := by cases c <;> rfl

private theorem tile_id (n : Residue) (p : Tile) : renameTile 0 n p = p := by
  obtain ⟨u,c,r,e,⟨a,b,d⟩⟩ := p
  have idp : paint 0 = id := funext paint_id
  simp [renameTile,idp,masks,inv,turn,Tait.positive,Marks.atColor]

private theorem tile_comp (s t : Perm) (n : Residue) (p : Tile) :
    renameTile s n (renameTile t n p) = renameTile (compose s t) n p := by
  have phase : ∀ a b : Perm, ∀ m r : Residue, turn a m (turn b m r) = turn (compose a b) m r := by decide
  have permMasks (m : Marks) : masks s (masks t m) = masks (compose s t) m := by
    have atC (a : Perm) (x : Marks) (c : Color) :
        (masks a x).atColor c = x.atColor (paint (inv a) c) := by cases c <;> rfl
    have inverse (c : Color) : paint (inv t) (paint (inv s) c) = paint (inv (compose s t)) c := by
      cases c <;> decide +revert
    change Marks.mk _ _ _ = Marks.mk _ _ _
    congr 1 <;> rw [atC,inverse]
  cases p
  simp only [renameTile,List.map_map,Function.comp_def,paint_comp,phase,permMasks]

def renameCap (s : Perm) : Nat → Code → Code
  | 0, xs => xs.map (renameTile s 1)
  | _+1, [] => []
  | L+1, p::xs => renameTile s 2 p :: renameCap s L xs

def rename (L : Nat) (s : Perm) : Code → Code
  | [] => []
  | p::xs => renameTile s 1 p :: renameCap s L xs

private theorem cap_id (L : Nat) (x : Code) : renameCap 0 L x = x := by
  induction L generalizing x with
  | zero =>
    have h : renameTile 0 1 = id := funext (tile_id 1)
    simp [renameCap,h]
  | succ L ih => cases x <;> simp [renameCap,tile_id,ih]

private theorem cap_comp (L : Nat) (s t : Perm) (x : Code) :
    renameCap s L (renameCap t L x) = renameCap (compose s t) L x := by
  induction L generalizing x with
  | zero => simp [renameCap,List.map_map,Function.comp_def,tile_comp]
  | succ L ih => cases x <;> simp [renameCap,tile_comp,ih]

theorem rename_id (L : Nat) (x : Code) : rename L 0 x = x := by
  cases x <;> simp [rename,tile_id,cap_id]
theorem rename_comp (L : Nat) (s t : Perm) (x : Code) :
    rename L s (rename L t x) = rename L (compose s t) x := by
  cases x <;> simp [rename,tile_comp,cap_comp]

def terminal : Code → Word | [] => [] | p::_ => p.upper
private theorem terminal_image (L : Nat) (s : Perm) (x : Code) :
    terminal (rename L s x) = (terminal x).map (paint s) := by cases x <;> rfl

private def ordered (v : Word) := decide (v.idxOf .green < v.idxOf .blue)
def canonicalCut (v : Word) := FiveFold.majorityRed v && ordered v

private def imageTest (f : Word → List Tile) (n : Residue) (s : Perm) :=
  (words 5).all fun v => (f v).all fun p => (f (v.map (paint s))).contains (renameTile s n p)

private theorem local_images :
    (∀ d : Bool, ∀ s : Perm, imageTest (poleTiles d) 1 s = true) ∧
    (∀ d : Bool, ∀ s : Perm, imageTest (beltTiles d) 2 s = true) := by native_decide

private theorem image_mem {f n s} (h : imageTest f n s = true) {v p}
    (w : v.length = 5) (hp : p ∈ f v) : renameTile s n p ∈ f (v.map (paint s)) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp h v
    ((mem_words _ _).mpr w)) p hp)

private theorem cap_mem {v : Word} (w : v.length=5) (L : Nat) (s : Perm) {x}
    (h : x ∈ codes L v) : renameCap s L x ∈ codes L (v.map (paint s)) := by
  induction L generalizing v x with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨_,image_mem (local_images.1 true s) w hp,rfl⟩
  | succ L ih =>
    obtain ⟨p,hp,tail⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp tail
    refine List.mem_flatMap.mpr ⟨_,image_mem (local_images.2 _ s) w hp,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
    exact ih ((GraphRows.belt_local hp).1.trans w) hy

abbrev Valid (L : Nat) (x : Code) := Thresholds.Member 5 L x

theorem end_spec {L : Nat} {f : Word → Bool} {x : Code} :
    x ∈ closedCodes 5 L f ↔ Valid L x ∧ f (terminal x) = true := by
  cases x with
  | nil => simp [Valid,Thresholds.Member,closedCodes,List.mem_flatMap]
  | cons p xs =>
    have h (g : Word → Bool) : p::xs ∈ closedCodes 5 L g ↔ p ∈ ends 5 g ∧ xs ∈ codes L p.upper := by
      simpa [EndValid,residue] using (end_cons (w:=5) (L:=L) (accept:=g) (r:=residue (p::xs)) (p:=p) (xs:=xs))
    rw [h]
    change _ ↔ (p::xs ∈ closedCodes 5 L Sector.all.accepts) ∧ _
    rw [h]
    constructor
    · rintro ⟨hp,t⟩
      obtain ⟨w,inc⟩ := ends_good hp
      exact ⟨⟨List.mem_flatMap.mpr ⟨p.upper,List.mem_filter.mpr ⟨(mem_words _ _).mpr w,rfl⟩,
        poleEnd_image hp⟩,t⟩,inc⟩
    · rintro ⟨⟨hp,t⟩,inc⟩
      exact ⟨List.mem_flatMap.mpr ⟨p.upper,List.mem_filter.mpr ⟨(mem_words _ _).mpr (ends_good hp).1,inc⟩,
        poleEnd_image hp⟩,t⟩

theorem valid_rename {L x} (h : Valid L x) (s : Perm) : Valid L (rename L s x) := by
  obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hx
  have w := (ends_good hp).1
  have wp : (p.upper.map (paint s)).length=5 := by simpa using w
  refine List.mem_flatMap.mpr ⟨renameTile s 1 p,?_,List.mem_map.mpr ⟨_,cap_mem w L s hxs,rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨p.upper.map (paint s),List.mem_filter.mpr ⟨(mem_words _ _).mpr wp,rfl⟩,
    image_mem (local_images.1 false s) w (poleEnd_image hp)⟩

private theorem turn_add : ∀ s : Perm, ∀ m n a b : Residue,
    turn s m a + turn s n b = turn s (m+n) (a+b) := by decide

private theorem cap_phase {L v x} (h : x ∈ codes L v) (s : Perm) :
    residue (renameCap s L x) = turn s (weight5 L) (residue x) := by
  induction L generalizing v x with
  | zero =>
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    simp [renameCap,renameTile,residue,weight5,natRes,Fin.zero_add]
  | succ L ih =>
    obtain ⟨p,_,ys⟩ := List.mem_flatMap.mp h
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp ys
    exact (congrArg (· + turn s 2 p.offset) (ih hxs)).trans (turn_add s _ _ _ _)

private theorem terminal_valid {L x} (h : Valid L x) :
    ∃ p ∈ ends 5 Sector.all.accepts, terminal x = p.upper := by
  obtain ⟨p,hp,xs⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp xs
  exact ⟨p,hp,rfl⟩

private theorem residue_parity {k x} (hk : 2≤k) (h : Valid (k-1) x) :
    (residue x).val%2=k%2 := by
  by_cases big : 4≤k
  · exact (fivefold_parity k big _).mp (EndValid.filling (s:=.all) (fun _ _ _ => rfl) ⟨h,rfl⟩)
  have small : k=2 ∨ k=3 := by omega
  rcases small with rfl|rfl
  all_goals exact of_decide_eq_true (List.all_eq_true.mp (by native_decide :
    (closedCodes 5 _ Sector.all.accepts).all (fun y => decide ((residue y).val%2 = _)) = true) x h)

theorem residue_rename {k x} (hk : 2≤k) (h : Valid (k-1) x) (s : Perm) :
    residue (rename (k-1) s x) = residue x := by
  have par := residue_parity hk h
  obtain ⟨p,_,tail⟩ := List.mem_flatMap.mp h
  obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp tail
  change residue (renameCap s (k-1) xs) + turn s 1 p.offset = _
  rw [cap_phase hx,turn_add]
  change turn s (weight5 (k-1)+1) (residue (p::xs)) = _
  unfold turn
  split
  · rfl
  · have e : weight5 (k-1)+1 = residue (p::xs) + residue (p::xs) := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_add,weight5_val]
      change ((_ %4)+1)%4 = _
      have lt := (residue (p::xs)).isLt
      omega
    rw [e]
    exact (by decide : ∀ a : Residue, a+a-a=a) _

private def EndsOK (p : Tile) : Prop :=
  (∃ s : Perm, canonicalCut (p.upper.map (paint s)) = true) ∧
  (canonicalCut p.upper = true → ∀ s : Perm, canonicalCut (p.upper.map (paint s)) = true → s=0) ∧
  (FiveFold.majorityRed p.upper = true →
    FiveFold.majorityRed (p.upper.map (paint 1)) = true ∧
    ordered (p.upper.map (paint 1)) = !(ordered p.upper))

private instance (p : Tile) : Decidable (EndsOK p) := by unfold EndsOK; infer_instance

private theorem ends_ok (p : Tile) (hp : p ∈ ends 5 Sector.all.accepts) : EndsOK p :=
  of_decide_eq_true (List.all_eq_true.mp (by native_decide :
    (ends 5 Sector.all.accepts).all (fun x => decide (EndsOK x)) = true) p hp)

def representatives (L : Nat) := (closedCodes 5 L FiveFold.majorityRed).filter (fun x => ordered (terminal x))
private theorem rep_spec {L x} :
    x ∈ representatives L ↔ Valid L x ∧ canonicalCut (terminal x) = true := by
  rw [representatives,List.mem_filter,end_spec (f:=FiveFold.majorityRed)]
  simp only [canonicalCut,Bool.and_eq_true,and_assoc]
abbrev Vertex (L : Nat) := {x : Code // Valid L x}
def Orbit (L : Nat) (x y : Code) := ∃ s : Perm, rename L s x = y

theorem orbit_refl (L : Nat) (x : Code) : Orbit L x x := ⟨0,rename_id L x⟩
theorem orbit_symm {L x y} (h : Orbit L x y) : Orbit L y x := by
  obtain ⟨s,rfl⟩ := h
  refine ⟨inv s,?_⟩
  rw [rename_comp,(by decide : ∀ a : Perm, compose (inv a) a=0) s,rename_id]
theorem orbit_trans {L x y z} (h : Orbit L x y) (j : Orbit L y z) : Orbit L x z := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := j
  exact ⟨compose t s,(rename_comp L t s x).symm⟩

def orbitSetoid (L : Nat) : Setoid (Vertex L) where
  r a b := Orbit L a.val b.val
  iseqv := ⟨fun _ => orbit_refl _ _,orbit_symm,orbit_trans⟩

abbrev QuotientColoring (L : Nat) := Quotient (orbitSetoid L)

theorem fixed_pole_injective {L} (x y : Vertex L) (pole : x.val.head?=y.val.head?)
    (eq : Quotient.mk (orbitSetoid L) x=Quotient.mk (orbitSetoid L) y) : x=y := by
  obtain ⟨s,hs⟩ := Quotient.exact eq
  have caps (u : Code) : terminal u = (u.head?.map Tile.upper).getD [] := by cases u <;> rfl
  have same : terminal x.val=terminal y.val := by rw [caps,caps,pole]
  have fixed := (terminal_image L s x.val).symm.trans ((congrArg terminal hs).trans same.symm)
  obtain ⟨p,hp,hcut⟩ := terminal_valid x.property
  rw [hcut] at fixed
  have test : (ends 5 Sector.all.accepts).all (fun t => decide
      (∀ σ : Perm, t.upper.map (paint σ)=t.upper → σ=0))=true := by native_decide
  have idσ := (of_decide_eq_true (List.all_eq_true.mp test p hp)) s fixed
  rw [idσ,rename_id] at hs
  exact Subtype.ext hs

theorem representative_exists {L x} (h : Valid L x) :
    ∃ y ∈ representatives L, Orbit L x y := by
  obtain ⟨p,hp,eq⟩ := terminal_valid h
  obtain ⟨s,hs⟩ := (ends_ok p hp).1
  refine ⟨rename L s x,rep_spec.mpr ⟨valid_rename h s,?_⟩,s,rfl⟩
  rw [terminal_image,eq]
  exact hs

theorem representative_unique {L x y} (hx : x ∈ representatives L) (hy : y ∈ representatives L)
    (orb : Orbit L x y) : x=y := by
  obtain ⟨s,rfl⟩ := orb
  obtain ⟨valid,c⟩ := rep_spec.mp hx
  obtain ⟨p,hp,eq⟩ := terminal_valid valid
  have d := (rep_spec.mp hy).2
  rw [terminal_image,eq] at d
  rw [eq] at c
  have zero := (ends_ok p hp).2.1 c s d
  rw [zero,rename_id]

def componentList (L : Nat) (r : Residue) :=
  (representatives L).filter (fun x => residue x == r)

abbrev RedLift (L : Nat) := {x // x∈closedCodes 5 L FiveFold.majorityRed}

def redOrbit {L} (x : RedLift L) : QuotientColoring L :=
  Quotient.mk (orbitSetoid L) ⟨x.val,(end_spec.mp x.property).1⟩

private theorem swap_red {L x} (hx : x∈closedCodes 5 L FiveFold.majorityRed) :
    rename L 1 x∈closedCodes 5 L FiveFold.majorityRed ∧
    ordered (terminal (rename L 1 x))= !(ordered (terminal x)) := by
  obtain ⟨valid,red⟩ := end_spec.mp hx
  obtain ⟨p,hp,eq⟩ := terminal_valid valid
  rw [eq] at red
  obtain ⟨red',order'⟩ := (ends_ok p hp).2.2 red
  exact ⟨end_spec.mpr ⟨valid_rename valid 1,by simpa only [terminal_image,eq] using red'⟩,
    by simpa only [terminal_image,eq] using order'⟩

private def swapRed {L} (x : RedLift L) : RedLift L := ⟨rename L 1 x.val,(swap_red x.property).1⟩

private theorem swap_orbit {L} (x : RedLift L) : redOrbit (swapRed x)=redOrbit x :=
  Quotient.sound (orbit_symm ⟨1,rfl⟩)

private def liftIndex {L} (x : RedLift L) : QuotientColoring L × Bool :=
  (redOrbit x,ordered (terminal x.val))

/-- A color orbit together with the relative ordering of its two minority
names identifies exactly one red-majority coloring, including its caps. -/
noncomputable def red_lift_equiv (L : Nat) : RedLift L ≃ QuotientColoring L × Bool := by
  apply Equiv.ofBijective liftIndex
  constructor
  · intro x y h
    obtain ⟨orb,ord⟩ := Prod.mk.inj h
    have canonical (a b : RedLift L) (oa : ordered (terminal a.val)=true)
        (ob : ordered (terminal b.val)=true) (same : redOrbit a=redOrbit b) : a=b :=
      Subtype.ext (representative_unique (List.mem_filter.mpr ⟨a.property,oa⟩)
        (List.mem_filter.mpr ⟨b.property,ob⟩) (Quotient.exact same))
    cases yes : ordered (terminal x.val) with
    | true => exact canonical x y yes (ord.symm.trans yes) orb
    | false =>
      have same := canonical (swapRed x) (swapRed y) ((swap_red x.property).2.trans (by rw [yes]; rfl))
        ((swap_red y.property).2.trans (by rw [← ord,yes]; rfl)) ((swap_orbit x).trans (orb.trans (swap_orbit y).symm))
      have inv (a : RedLift L) : rename L 1 (swapRed a).val=a.val :=
        (rename_comp L 1 1 a.val).trans (rename_id L a.val)
      exact Subtype.ext ((inv x).symm.trans ((congrArg (fun a : RedLift L => rename L 1 a.val) same).trans (inv y)))
  · rintro ⟨q,b⟩
    induction q using Quotient.inductionOn with
    | _ a =>
      obtain ⟨x,rep,hx⟩ := representative_exists a.property
      obtain ⟨red,ord⟩ := List.mem_filter.mp rep
      let v : RedLift L := ⟨x,red⟩
      have orb : redOrbit v=Quotient.mk _ a := Quotient.sound (orbit_symm hx)
      cases b with
      | true => exact ⟨v,Prod.ext orb ord⟩
      | false => exact ⟨swapRed v,Prod.ext ((swap_orbit v).trans orb) ((swap_red red).2.trans (by rw [ord]; rfl))⟩

theorem red_lift_projection {L} (x : RedLift L) : (red_lift_equiv L x).1=redOrbit x := rfl

theorem red_observable {L} (f : Code → Bool)
    (fixed : ∀ x : RedLift L, f (rename L 1 x.val)=f x.val) (x : RedLift L) :
    f ((red_lift_equiv L).symm (redOrbit x,true)).val=f x.val := by
  let e := red_lift_equiv L
  have index (v : RedLift L) : e v=(redOrbit v,ordered (terminal v.val)) := rfl
  cases h : ordered (terminal x.val) with
  | true =>
    have iden : (redOrbit x,true)=e x := by rw [index,h]
    change f (e.symm _).val=f x.val
    rw [iden,e.symm_apply_apply]
  | false =>
    have iden : (redOrbit x,true)=e (swapRed x) := by
      rw [index,swap_orbit]
      exact Prod.ext rfl ((swap_red x.property).2.trans (by rw [h]; rfl)).symm
    change f (e.symm _).val=f x.val
    rw [iden,e.symm_apply_apply]; exact fixed x

private def redList (L : Nat) (r : Residue) :=
  (closedCodes 5 L FiveFold.majorityRed).filter (fun x => residue x == r)

private theorem component_filter (L : Nat) (r : Residue) :
    (componentList L r).Perm ((redList L r).filter (fun x => ordered (terminal x))) := by
  apply (List.perm_ext_iff_of_nodup
    (((FiveFold.labelled_coverage L).1.sublist List.filter_sublist).sublist List.filter_sublist)
    (((FiveFold.labelled_coverage L).1.sublist List.filter_sublist).sublist List.filter_sublist)).mpr
  intro x
  simp only [List.mem_filter]
  grind

theorem two_labels_per_orbit {k : Nat} (hk : 2≤k) (r : Residue) :
    FiveFold.labelledResidueCount (k-1) r = 2*(componentList (k-1) r).length := by
  let L := k-1
  let xs := redList L r
  let first := fun x => ordered (terminal x)
  let a := xs.filter first
  let b := xs.filter (fun x => !(first x))
  let f := rename L 1
  have invf (x) : f (f x) = x := (rename_comp L 1 1 x).trans (rename_id L x)
  have permutes {x} (hx : x ∈ xs) : f x ∈ xs ∧ first (f x) = !(first x) := by
    obtain ⟨h,rval⟩ := List.mem_filter.mp hx
    obtain ⟨valid,red⟩ := end_spec.mp h
    obtain ⟨p,hp,eq⟩ := terminal_valid valid
    rw [eq] at red
    obtain ⟨red',other⟩ := (ends_ok p hp).2.2 red
    refine ⟨List.mem_filter.mpr ⟨end_spec.mpr ⟨valid_rename valid 1,?_⟩,?_⟩,?_⟩
    · simpa only [f,terminal_image,eq] using red'
    · change (residue (rename (k-1) 1 x) == r) = true
      rwa [residue_rename hk valid]
    · simpa only [first,f,terminal_image,eq] using other
  have nd : xs.Nodup := (FiveFold.labelled_coverage L).1.sublist List.filter_sublist
  have equiv : (a.map f).Perm b := by
    apply (List.perm_ext_iff_of_nodup (List.pairwise_map.mpr
      ((nd.sublist (List.filter_sublist (p:=first))).imp (fun ne e => ne
        ((invf _).symm.trans ((congrArg f e).trans (invf _)))))) (nd.sublist List.filter_sublist)).mpr
    intro x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      obtain ⟨hy,hit⟩ := List.mem_filter.mp hy
      obtain ⟨mem,op⟩ := permutes hy
      exact List.mem_filter.mpr ⟨mem,by simp [op,hit]⟩
    · intro h
      obtain ⟨hy,miss⟩ := List.mem_filter.mp h
      obtain ⟨mem,op⟩ := permutes hy
      exact List.mem_map.mpr ⟨f x,List.mem_filter.mpr ⟨mem,op.trans miss⟩,invf x⟩
  have split (ys : List Code) :
      (ys.filter first).length + (ys.filter (fun x => !(first x))).length = ys.length := by
    induction ys with
    | nil => rfl
    | cons x ys ih => cases h : first x <;> simp [h] <;> omega
  have lengths : a.length=b.length := by simpa using equiv.length_eq
  have main : (componentList L r).length=a.length := (component_filter L r).length_eq
  have sums : a.length + b.length = xs.length := split xs
  change xs.length = 2 * (componentList L r).length
  omega

theorem quotient_difference (t : Nat) :
    FiveFold.closedDifference (2+2*t) =
      Int.ofNat (componentList (2*t+1) 0).length - Int.ofNat (componentList (2*t+1) 2).length ∧
    FiveFold.closedDifference (3+2*t) =
      Int.ofNat (componentList (2*t+2) 1).length - Int.ofNat (componentList (2*t+2) 3).length := by
  obtain ⟨e,o⟩ := FiveFold.labelled_difference t
  have even (r) := two_labels_per_orbit (k:=2+2*t) (by omega) r
  have odd (r) := two_labels_per_orbit (k:=3+2*t) (by omega) r
  simp only [show 2+2*t-1=2*t+1 by omega] at even
  simp only [show 3+2*t-1=2*t+2 by omega] at odd
  rw [even,even] at e
  rw [odd,odd] at o
  change 2 * FiveFold.closedDifference (2+2*t) =
    2 * Int.ofNat (componentList (2*t+1) 0).length - 2 * Int.ofNat (componentList (2*t+1) 2).length at e
  change 2 * FiveFold.closedDifference (3+2*t) =
    2 * Int.ofNat (componentList (2*t+2) 1).length - 2 * Int.ofNat (componentList (2*t+2) 3).length at o
  omega

theorem list_spec {L x r} : x ∈ componentList L r ↔
    x ∈ representatives L ∧ residue x = r := by simp [componentList]

theorem representatives_valid {L x} (hx : x ∈ representatives L) : Valid L x := (rep_spec.mp hx).1

theorem componentList_nodup (L r) : (componentList L r).Nodup :=
  ((FiveFold.labelled_coverage L).1.sublist List.filter_sublist).sublist List.filter_sublist

def quotientResidue (k : Nat) (hk : 2≤k) : QuotientColoring (k-1) → Residue :=
  Quotient.lift (fun a => residue a.val) (by
    intro a b ⟨s,hs⟩
    exact (residue_rename hk a.property s).symm.trans (congrArg residue hs))

/-- Projected reachability in Paper I's zero-branch characterization of
Kempe classes. This relation is used for components, never as a degree. -/
def Connected (L : Nat) (q t : QuotientColoring L) : Prop :=
  ∃ a b : Vertex L, Quotient.mk (orbitSetoid L) a = q ∧ Quotient.mk (orbitSetoid L) b = t ∧
    Thresholds.Reach 5 L 0 a.val b.val

theorem connected_iff_residue (k : Nat) (hk : 5≤k) (q t : QuotientColoring (k-1)) :
    Connected (k-1) q t ↔ quotientResidue k (by omega) q = quotientResidue k (by omega) t := by
  have H := Thresholds.five_classified k hk
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact (H _ _ a.property b.property).mp h
  · induction q using Quotient.inductionOn with
    | _ a =>
      induction t using Quotient.inductionOn with
      | _ b =>
        intro h
        exact ⟨a,b,rfl,rfl,(H _ _ a.property b.property).mpr h⟩

end ParityTunneling.FiveFoldQuotient
