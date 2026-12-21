import ParityTunneling.SixConnectivity
import ParityTunneling.OddConductance

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Realize the exact odd-cut reduction on the full graph of global color
orbits. Its sector cardinalities and the smaller-volume comparison follow
from the actual colorings and physical graph connectivity. -/
namespace ParityTunneling.OddSectorCut
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open SixOrbits PhysicalMoves Spectral OddConductance
def sector : Kind → Sector
  | .mono => .monochromatic
  | .mixed => .twoColors
  | .balanced => .balanced
def tag (u : Word) : Kind := if Sector.monochromatic.accepts u then .mono else
  if Sector.twoColors.accepts u then .mixed else .balanced
private instance : Fintype Color := Fintype.ofList colors mem_colors
private theorem names_tag (u : Word) (len : u.length=6) (σ : Names) : tag (u.map σ)=tag u := by
  have check : ∀ τ : Names, (words 6).all (fun v => decide (tag (v.map τ)=tag v))=true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp (check σ) u ((mem_words ..).mpr len))
def kind {L} : Orbits L .all → Kind := Quotient.lift (fun a : Labeled L .all => tag a.val.cap.boundary)
  (by
    rintro a b ⟨σ,h⟩; change σ • b=a at h; subst a
    change tag (mapCap σ b.val.cap).boundary=tag b.val.cap.boundary
    have eq : (mapCap σ b.val.cap).boundary=b.val.cap.boundary.map σ := by cases b.val.cap <;> rfl
    rw [eq]; exact names_tag _ b.property.1.width σ)
theorem raw_kind {L} (x : Labeled L .all) (k : Kind) :
    kind (Quotient.mk _ x)=k ↔ (sector k).accepts x.val.cap.boundary=true := by
  have cert : (ends 6 Sector.all.accepts).all (fun p => [.mono,.mixed,.balanced].all (fun j =>
      decide (tag p.upper=j ↔ (sector j).accepts p.upper=true)))=true := by native_decide
  obtain ⟨p,hp,eq,_⟩ := encode_pole false x.property.2.1
  have mem : p∈ends 6 Sector.all.accepts := List.mem_flatMap.mpr ⟨x.val.cap.boundary,
    List.mem_filter.mpr ⟨(mem_words ..).mpr x.property.1.width,rfl⟩,hp⟩
  rw [show kind (Quotient.mk _ x)=tag x.val.cap.boundary from rfl,← eq]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cert p mem) k (by cases k <;> simp))
private def allNames {L k} (x : Labeled L (sector k)) : Labeled L .all :=
  ⟨x.val,x.property.1,x.property.2.1,rfl⟩
private def lift {L} (k : Kind) : Orbits L (sector k) → {q : Orbits L .all // kind q=k} :=
  Quotient.lift (fun x : Labeled L (sector k) => ⟨Quotient.mk _ (allNames x),(raw_kind (allNames x) k).mpr x.property.2.2⟩)
    (by rintro x y ⟨s,hs⟩; exact Subtype.ext (Quotient.sound ⟨s,Subtype.ext
      (congrArg (fun v : Labeled L (sector k) => v.val) hs)⟩))
noncomputable def sectorEquiv (L : Nat) (k : Kind) : Orbits L (sector k) ≃ {q : Orbits L .all // kind q=k} := by
  apply Equiv.ofBijective (lift k)
  constructor
  · intro q t
    induction q using Quotient.inductionOn with | _ x =>
      induction t using Quotient.inductionOn with | _ y =>
        intro eq
        obtain ⟨s,hs⟩ := (Quotient.exact (congrArg Subtype.val eq) :
          MulAction.orbitRel Names (Labeled L .all) (allNames x) (allNames y))
        exact Quotient.sound ⟨s,Subtype.ext (congrArg (fun v : Labeled L .all => v.val) hs)⟩
  · rintro ⟨q,hq⟩
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk _ ⟨x.val,x.property.1,x.property.2.1,(raw_kind x k).mp hq⟩,rfl⟩
theorem size (L : Nat) (k : Kind) : sideSize (atKind (kind (L:=L)) k)=Nat.card (Orbits L (sector k)) := by
  classical
  rw [Nat.card_congr (sectorEquiv L k),Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [sideSize,atKind,Finset.sum_boole]
private theorem no_edge {L q t} (m : kind q=.mono) (b : kind t=.balanced) : ¬(graph L .all).Adj q t := by
  rintro ⟨_,x,y,rfl,rfl,h⟩
  obtain ⟨o,fix⟩ := TubeConnectivity.one_fixed (x:=x) (y:=y) h
  have same := CodeMatching.fixed_boundary (Or.inr rfl) o x y fix
  have tst : ((words 6).filter Sector.monochromatic.accepts).all (fun u =>
      ((words 6).filter Sector.balanced.accepts).all (fun v => colors.all (fun j =>
        decide (u.map (fun c => decide (c=j))≠v.map (fun c => decide (c=j))))))=true := by native_decide
  have src := List.mem_filter.mpr ⟨(mem_words ..).mpr x.property.1.width,(raw_kind x .mono).mp m⟩
  have dst := List.mem_filter.mpr ⟨(mem_words ..).mpr y.property.1.width,(raw_kind y .balanced).mp b⟩
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tst _ src) _ dst) o
    (mem_colors o))) same
theorem mono_balanced (L : Nat) (q : Orbits L .all) (m : kind q=.mono) :
    neighbors (graph L .all) kind q .balanced=0 := by
  apply Finset.sum_eq_zero
  intro t _
  exact if_neg (fun e => no_edge m e.2 e.1)
theorem complement_volume (t : Nat) :
    ((5+2*t)+16)*2^(5+2*t)≤volumeNat (graph (4+2*t) .all) (atKind kind .balanced) := by
  let L := 4+2*t
  have big := odd_balanced_lower t
  have n := nonbalanced_quotient_sizes L
  have card := OddGap.all_count L
  simp only [Nat.card_eq_fintype_card] at n
  have two : 2≤Fintype.card (Orbits L .all) := by
    have p := Nat.two_pow_pos L
    rw [pow_succ] at n
    omega
  haveI : Nontrivial (Orbits L .all) := Fintype.one_lt_card_iff_nontrivial.mp two
  have conn := SixConnectivity.odd_connected L (by dsimp [L]; omega) (by dsimp [L]; omega)
  have pos := conn.preconnected.degree_pos_of_nontrivial
  apply big.le.trans
  change Nat.card (Orbits L (sector .balanced))≤volumeNat (graph L .all) (atKind kind .balanced)
  rw [← size L .balanced]
  apply Finset.sum_le_sum
  intro x _
  by_cases yes : atKind kind .balanced x=true
  · simp only [yes,ite_true]
    exact Nat.succ_le_of_lt (pos x)
  · simp [yes]

/-- On the paper's physical odd graph, only the distinct-neighbor
profiles remain as hypotheses for the sharp constants at k=5+2t. -/
theorem sharp_of_neighbors (t : Nat)
    (horizontal : ∀ v, kind v=.mono → neighbors (graph (4+2*t) .all) kind v .mono=(5+2*t)+1)
    (mixed : ∀ v, kind v=.mixed → neighbors (graph (4+2*t) .all) kind v .mono=1 ∧
      neighbors (graph (4+2*t) .all) kind v .mixed=2 ∧ neighbors (graph (4+2*t) .all) kind v .balanced=1) :
    ∃ h : 2≤Fintype.card (Orbits (4+2*t) .all),
      conductance (graph (4+2*t) .all) (atKind kind .mono)=3/((5+2*t:Nat)+4:ℝ) ∧
      conductance (graph (4+2*t) .all) (nb kind)=3/((5+2*t:Nat)+16:ℝ) ∧
      gap (graph (4+2*t) .all) h≤6/((5+2*t:Nat)+16:ℝ) := by
  let L := 4+2*t
  have n := nonbalanced_quotient_sizes L
  have order : 2≤Fintype.card (Orbits L .all) := by
    have card := OddGap.all_count L
    rw [Nat.card_eq_fintype_card,pow_succ] at n
    have p := Nat.two_pow_pos L
    omega
  refine ⟨order,exact_of_profiles (graph L .all) kind (5+2*t) order ?_ ?_ horizontal (mono_balanced L) mixed (complement_volume t)⟩
  · rw [size]; exact (show L+1=5+2*t by dsimp [L]; omega) ▸ n.1
  · rw [size]; exact (show L+1=5+2*t by dsimp [L]; omega) ▸ n.2
end ParityTunneling.OddSectorCut
