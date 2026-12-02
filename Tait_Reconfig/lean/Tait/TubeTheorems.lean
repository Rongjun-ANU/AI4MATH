import Tait.Core
import Tait.TubeLower
import Tait.NanotubeReconstruction
import Tait.NanotubeClosedConnectivity
import Tait.NanotubeNonbalanced
import Tait.NanotubeSectors
import Tait.NanotubeOddMatching

namespace Tait.Nanotube.Thresholds
open Connectivity

abbrev Member (w L : Nat) (x : Code) := x ∈ closedCodes w L Sector.all.accepts

/-- A single move in the undirected graded reconfiguration graph. Each physical
vertex is replayed from the two specified edge-colourings. -/
def MoveAt (w L budget : Nat) (x y : Code) : Prop :=
  Member w L x ∧ Member w L y ∧ ∃ c, replayClosed L x y = some c ∧ c.branches ≤ budget

abbrev Reach (w L budget : Nat) := Path (MoveAt w L budget)
def Connected (w L budget : Nat) := ∀ x y, Member w L x → Member w L y → Reach w L budget x y
def Crosses (w L budget : Nat) := Connected w L 0 ∨ ∃ x y, MoveAt w L budget x y ∧ ¬Reach w L 0 x y
def Both (w L budget : Nat) := LeastAt (Crosses w L) budget ∧ LeastAt (Connected w L) budget

private theorem path_map {R S : X → X → Prop} (incl : ∀ x y, R x y → S x y) {x y} (p : Path R x y) :
    Path S x y := by
  induction p with
  | refl => exact .refl _
  | edge h => exact .edge (incl _ _ h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

private theorem path_inv {R : X → X → Prop} (f : X → Residue)
    (same : ∀ x y, R x y → f x=f y) {x y} (p : Path R x y) : f x=f y := by
  induction p with
  | refl => rfl
  | edge h => exact same _ _ h
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

def limited (w L : Nat) := ∀ k, k<4 → ∀ x y, MoveAt w L k x y → residue x = residue y
abbrev AlignAll (w L : Nat) := ∀ {x y : Code}, Member w L x → Member w L y →
  ∃ c, replayClosed L x y = some c ∧ PairedTube w L .all .all c ∧ CountsFor x y c

private theorem limited_from {w L} (align : AlignAll w L)
    (bound : ∀ c, PairedTube w L .all .all c → c.branches<4 → residueOf c.positiveA=residueOf c.positiveB) :
    limited w L := by
  rintro k hk x y ⟨hx,hy,c,p,small⟩
  obtain ⟨d,p',valid,stats⟩ := align hx hy
  have eq := Option.some.inj (p.symm.trans p'); subst d
  exact stats.first.symm.trans ((bound c valid (by omega)).trans stats.second)

theorem five_limited (L : Nat) : limited 5 L :=
  limited_from (fun a b => alignClosed5 L .all .all a b) (fun _ => Bounds.five_small_preserves)
theorem six_limited (L : Nat) : limited 6 L :=
  limited_from (fun a b => alignClosed6 L .all .all a b) (fun _ => Bounds.six_small_preserves)

private theorem matched_path {w L} (align : AlignAll w L) {D : Code → Prop} (inc : ∀ x, D x → Member w L x)
    {x y} (p : Joined D x y) : Reach w L 0 x y := by
  apply path_map _ p
  rintro a b ⟨ha,hb,agree⟩
  have va := inc a ha; have vb := inc b hb
  obtain ⟨c,r,_,count⟩ := align va vb
  obtain ⟨j,_,one⟩ := List.any_eq_true.mp agree
  exact ⟨va,vb,c,r,Nat.le_of_eq (count.zeroIfFixed j one)⟩

private theorem from_zero {w L k x y} (p : Reach w L 0 x y) : Reach w L k x y :=
  path_map (fun _ _ ⟨a,b,c,r,e⟩ => ⟨a,b,c,r,by omega⟩) p

private theorem memb {w L s x} (h : x ∈ closedCodes w L s) : Member w L x :=
  (end_mono (b := Sector.all.accepts) (fun _ _ => rfl) (show EndValid w L s (residue x) x from ⟨h,rfl⟩)).1

def Classified (w L : Nat) := ∀ x y, Member w L x → Member w L y →
    (Reach w L 0 x y ↔ residue x = residue y)

def TwoClasses (w L : Nat) := ∃ x y, Member w L x ∧ Member w L y ∧ ¬Reach w L 0 x y ∧
    ∀ z, Member w L z → Reach w L 0 z x ∨ Reach w L 0 z y

private theorem exact_four {w L} (limit : limited w L) (classes : Classified w L)
    {a b} (bridge : MoveAt w L 4 a b) (ne : residue a ≠ residue b)
    (cover : ∀ x, Member w L x → residue x=residue a ∨ residue x=residue b) :
    Both w L 4 ∧ TwoClasses w L := by
  have cls (x) (hx : Member w L x) : Reach w L 0 x a ∨ Reach w L 0 x b :=
    (cover x hx).imp ((classes x a hx bridge.1).mpr) ((classes x b hx bridge.2.1).mpr)
  have sep : ¬Reach w L 0 a b := fun p => ne ((classes _ _ bridge.1 bridge.2.1).mp p)
  have disconnected {k} (hk : k<4) : ¬Connected w L k := fun h =>
    ne (path_inv _ (limit k hk) (h a b bridge.1 bridge.2.1))
  have conn4 : Connected w L 4 := by
    intro x y hx hy
    rcases cls x hx with px|px <;> rcases cls y hy with py|py
    · exact .trans (from_zero px) (.symm (from_zero py))
    · exact .trans (from_zero px) (.trans (.edge bridge) (.symm (from_zero py)))
    · exact .trans (from_zero px) (.trans (.symm (.edge bridge)) (.symm (from_zero py)))
    · exact .trans (from_zero px) (.symm (from_zero py))
  refine ⟨⟨⟨.inr ⟨a,b,bridge,sep⟩,?_⟩,conn4,fun _ => disconnected⟩,a,b,bridge.1,bridge.2.1,sep,cls⟩
  rintro k lo (c|⟨x,y,e,h⟩)
  · exact disconnected (by decide : 0<4) c
  · exact h ((classes x y e.1 e.2.1).mpr (limit _ lo x y e))

def fiveResidues (k : Nat) := ∀ x, Member 5 (k-1) x → (residue x).val%2 = k%2

private theorem five_residues (k : Nat) (hk : 4≤k) : fiveResidues k := by
  intro x hx
  apply (fivefold_parity k hk _).mp
  exact EndValid.filling (s:=.all) (fun _ _ h => h) (show EndValid 5 (k-1) Sector.all.accepts (residue x) x from ⟨hx,rfl⟩)

theorem five_classified (k : Nat) (hk : 5≤k) : Classified 5 (k-1) := by
  intro x y hx hy
  refine ⟨path_inv _ (five_limited _ _ (by decide)),?_⟩
  intro eq
  have p := fivefold_closed_all k hk (residue x) x y ⟨hx,rfl⟩ ⟨hy,eq.symm⟩
  exact matched_path (fun a b => alignClosed5 _ .all .all a b) (fun _ z => z.1) p

/-- The unbounded part of the fivefold theorem on complete edge-colouring records.
The two classes are exactly the two admissible residues; both thresholds are four. -/
theorem fivefold (k : Nat) (hk : 5≤k) : Both 5 (k-1) 4 ∧ TwoClasses 5 (k-1) ∧ Classified 5 (k-1) ∧ fiveResidues k := by
  have h4 : 4≤k := by omega
  obtain ⟨c,tube,count,_,ne⟩ := fivefold_eighteen_edge_bridge k h4
  obtain ⟨a,ha,b,hb,p⟩ := extractClosed5 tube
  obtain ⟨d,p',_,stats⟩ := alignClosed5 _ .all .all ha hb
  have eq := Option.some.inj (p.symm.trans p'); subst d
  have different : residue a ≠ residue b := by rwa [←stats.first,←stats.second]
  have cover (x) (hx : Member 5 (k-1) x) : residue x=residue a ∨ residue x=residue b := by
    have all := five_residues k h4
    have tiny : ∀ x a b : Residue, x.val%2=a.val%2 → a.val%2=b.val%2 → a≠b → x=a ∨ x=b := by decide
    exact tiny _ _ _ ((all _ hx).trans (all _ ha).symm) ((all _ ha).trans (all _ hb).symm) different
  have cls := five_classified k hk
  have ⟨bounds,two⟩ := exact_four (five_limited _) cls ⟨ha,hb,c,p,Nat.le_of_eq count⟩ different cover
  exact ⟨bounds,two,cls,five_residues k h4⟩

private theorem balanced_zero (k : Nat) (hk : 2≤k) {x y}
    (hx : x∈closedCodes 6 (k-1) Sector.balanced.accepts) (hy : y∈closedCodes 6 (k-1) Sector.balanced.accepts) :
    Reach 6 (k-1) 0 x y :=
  matched_path (fun a b => alignClosed6 _ .all .all a b) (fun _ => memb) (sixfold_balanced_connected k hk x y hx hy)

private theorem nonbalanced_zero (L : Nat) {x y} (hx : x∈closedCodes 6 L nonbalanced)
    (hy : y∈closedCodes 6 L nonbalanced) : Reach 6 L 0 x y :=
  matched_path (fun a b => alignClosed6 _ .all .all a b) (fun _ => memb) (sixfold_nonbalanced_connected _ _ _ hx hy)

theorem six_even_classified (k : Nat) (hk : 2≤k) (even : k%2=0) : Classified 6 (k-1) := by
  intro x y hx hy
  refine ⟨path_inv _ (six_limited _ _ (by decide)),?_⟩
  intro same
  rcases (sixfold_sector_split _ _).mp hx with xB|xN <;> rcases (sixfold_sector_split _ _).mp hy with yB|yN
  · exact balanced_zero _ hk xB yB
  · have a := sixfold_balanced_residue k hk xB
    have b := sixfold_nonbalanced_residue k hk yN
    rw [a,b,ite_eq_left even] at same; contradiction
  · have a := sixfold_nonbalanced_residue k hk xN
    have b := sixfold_balanced_residue k hk yB
    rw [a,b,ite_eq_left even] at same; contradiction
  · exact nonbalanced_zero _ xN yN

/-- Every even sixfold tube including the smallest one has exactly two Kempe
classes, one at each of residues zero and two. Both branching thresholds equal four. -/
theorem sixfold_even (k : Nat) (hk : 2≤k) (even : k%2=0) :
    Both 6 (k-1) 4 ∧ TwoClasses 6 (k-1) ∧ Classified 6 (k-1) ∧
    ∀ x, Member 6 (k-1) x → residue x=0 ∨ residue x=2 := by
  obtain ⟨c,tube,bcount,ra,rb⟩ := sixfold_even_bridge k hk even
  obtain ⟨a,hab,b,hbm,p⟩ := extractClosed6 tube
  have ha := code_all hab; have hb := code_all hbm
  obtain ⟨d,p',_,stats⟩ := alignClosed6 _ .all .all ha hb
  have eq := Option.some.inj (p.symm.trans p'); subst d
  have aa := stats.first.symm.trans ra; have bb := stats.second.symm.trans rb
  have different : residue a ≠ residue b := by rw [aa,bb]; decide
  have residues (x) (hx : Member 6 (k-1) x) : residue x=0 ∨ residue x=2 := by
    rcases (sixfold_sector_split _ _).mp hx with bal|other
    · exact .inl (by simpa [even] using sixfold_balanced_residue k hk bal)
    · exact .inr (sixfold_nonbalanced_residue _ hk other)
  have cover x (hx : Member 6 (k-1) x) : residue x=residue a ∨ residue x=residue b := by
    simpa [aa,bb] using residues x hx
  have cls := six_even_classified k hk even
  have ⟨thresholds,two⟩ := exact_four (six_limited _) cls ⟨ha,hb,c,p,Nat.le_of_eq bcount⟩ different cover
  exact ⟨thresholds,two,cls,residues⟩

/-- At every odd length the even-sector and balanced-sector colourings belong
to a single zero-branch class. The witness also makes that class nonempty. -/
theorem sixfold_odd (k : Nat) (hk : 3≤k) (odd : k%2=1) :
    Both 6 (k-1) 0 ∧ Connected 6 (k-1) 0 ∧ (∃ x, Member 6 (k-1) x) ∧
    ∀ x, Member 6 (k-1) x → residue x=2 := by
  obtain ⟨a,ha,b,hb,blue⟩ := sixfold_odd_shared_matching k hk odd
  have aAll := code_all ha; have bAll := code_all hb
  obtain ⟨c,p,_,stats⟩ := alignClosed6 _ .all .all aAll bAll
  have join : Reach 6 (k-1) 0 a b := .edge ⟨aAll,bAll,c,p,Nat.le_of_eq (stats.zeroIfFixed .blue blue)⟩
  have toA (x) (hx : Member 6 (k-1) x) : Reach 6 (k-1) 0 x a := by
    rcases (sixfold_sector_split _ _).mp hx with bal|other
    · exact balanced_zero k (by omega) bal ha
    · exact .trans (nonbalanced_zero _ other hb) (.symm join)
  have conn : Connected 6 (k-1) 0 := fun x y hx hy => .trans (toA x hx) (.symm (toA y hy))
  refine ⟨⟨⟨.inl conn,by omega⟩,conn,by omega⟩,conn,⟨a,aAll⟩,?_⟩
  intro x hx
  rcases (sixfold_sector_split _ _).mp hx with bal|other
  · simpa [odd] using sixfold_balanced_residue k (by omega) bal
  · exact sixfold_nonbalanced_residue k (by omega) other

end Tait.Nanotube.Thresholds
