import ParityTunneling.MarkedCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Convert the horizontal-ring and mixed-sector neighbor counts into both
exact odd conductances, counting each undirected crossing once. -/
namespace ParityTunneling.OddConductance
open Spectral
inductive Kind where | mono | mixed | balanced deriving DecidableEq
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (kind : V → Kind)
def atKind (s : Kind) (v : V) := decide (kind v=s)
def nb (v : V) := decide (kind v≠.balanced)
def neighbors (v : V) (s : Kind) : Nat := ∑ w, if G.Adj v w ∧ kind w=s then 1 else 0
private def between (a b : Kind) : Nat := ∑ v, if kind v=a then neighbors G kind v b else 0
private theorem pair_sum (v : V) (a b : Kind) :
    (if kind v=a then neighbors G kind v b else 0)=∑ w, if G.Adj v w ∧ kind v=a ∧ kind w=b then 1 else 0 := by
  by_cases e : kind v=a <;> simp [neighbors,e]
private theorem reverse (a b : Kind) : between G kind a b=between G kind b a := by
  simp only [between,pair_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  simp only [G.adj_comm w v,and_left_comm,and_comm,and_assoc]
private theorem uniform {a b : Kind} (n : Nat) (h : ∀ v, kind v=a → neighbors G kind v b=n) :
    between G kind a b=n*sideSize (atKind kind a) := by
  unfold between sideSize
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases e : kind v=a <;> simp [atKind,e,h v]
private theorem degree_sum (v : V) : G.degree v=neighbors G kind v .mono + neighbors G kind v .mixed+
    neighbors G kind v .balanced := by
  classical
  have c : (∑ w : V, if G.Adj v w then 1 else 0)=G.degree v := by
    rw [Finset.sum_boole]
    have eq : Finset.univ.filter (G.Adj v)=G.neighborFinset v := by ext w; simp
    simp [eq]
  rw [← c]
  unfold neighbors
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  cases eq : kind w <;> by_cases e : G.Adj v w <;> simp [eq,e]
private theorem component_vol (a : Kind) : volumeNat G (atKind kind a)=
    between G kind a .mono+between G kind a .mixed+between G kind a .balanced := by
  simp only [volumeNat,between,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases e : kind v=a
  · simpa [atKind,e] using degree_sum G kind v
  · simp [atKind,e]
private theorem two_vol : volumeNat G (nb kind)=volumeNat G (atKind kind .mono)+volumeNat G (atKind kind .mixed) ∧
    volumeNat G (fun v => !(atKind kind .mono v))=volumeNat G (atKind kind .mixed)+volumeNat G (atKind kind .balanced) ∧
    volumeNat G (fun v => !(nb kind v))=volumeNat G (atKind kind .balanced) := by
  simp only [volumeNat,← Finset.sum_add_distrib]
  refine ⟨Finset.sum_congr rfl ?_,Finset.sum_congr rfl ?_,Finset.sum_congr rfl ?_⟩ <;>
    intro v _ <;> cases h : kind v <;> simp [nb,atKind,h]
private theorem directed (cut : V → Bool) : crossingArcs G cut =
    2*(∑ v,∑ w, if G.Adj v w ∧ cut v=true ∧ cut w=false then 1 else 0) := by
  let arc (v w : V) : Nat := if G.Adj v w ∧ cut v=true ∧ cut w=false then 1 else 0
  have each (v w : V) : (if G.Adj v w ∧ cut v≠cut w then 1 else 0)=arc v w+arc w v := by
    cases a : cut v <;> cases b : cut w <;> simp [arc,a,b,G.adj_comm w v]
  unfold crossingArcs
  simp_rw [each,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun v w => arc w v),two_mul]
private theorem counts_crossing :
    crossingArcs G (atKind kind .mono)=2*(between G kind .mono .mixed + between G kind .mono .balanced) ∧
    crossingArcs G (nb kind)=2*(between G kind .mono .balanced + between G kind .mixed .balanced) := by
  constructor <;> rw [directed] <;> congr 1 <;> simp only [between,pair_sum,← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro v _ <;> apply Finset.sum_congr rfl <;> intro w _ <;>
    cases a : kind v <;> cases b : kind w <;> by_cases e : G.Adj v w <;> simp [atKind,nb,a,b,e]

/-- Only the mixed-sector profile, the horizontal-ring count in the
monochromatic sector, and the absence of direct mono-balanced edges
are needed. Symmetry supplies the total number of vertical switches. -/
theorem counts_of_profiles (k : Nat)
    (monoSize : sideSize (atKind kind .mono)=2^k) (mixedSize : sideSize (atKind kind .mixed)=3*2^k)
    (horizontal : ∀ v, kind v=.mono → neighbors G kind v .mono=k+1)
    (disjoint : ∀ v, kind v=.mono → neighbors G kind v .balanced=0)
    (mixed : ∀ v, kind v=.mixed → neighbors G kind v .mono=1 ∧ neighbors G kind v .mixed=2 ∧
      neighbors G kind v .balanced=1) :
    volumeNat G (atKind kind .mono)=(k+4)*2^k ∧ volumeNat G (atKind kind .mixed)=12*2^k ∧
    volumeNat G (nb kind)=(k+16)*2^k ∧ crossingArcs G (atKind kind .mono)=2*(3*2^k) ∧
    crossingArcs G (nb kind)=2*(3*2^k) := by
  have mm := uniform G kind _ horizontal
  have mb := uniform G kind _ disjoint
  have xm := uniform G kind _ (fun v hv => (mixed v hv).1)
  have xx := uniform G kind _ (fun v hv => (mixed v hv).2.1)
  have xb := uniform G kind _ (fun v hv => (mixed v hv).2.2)
  simp only [monoSize,mixedSize,one_mul,zero_mul] at mm mb xm xx xb
  have mx := (reverse G kind .mono .mixed).trans xm
  have vM : volumeNat G (atKind kind .mono)=(k+4)*2^k := by rw [component_vol,mm,mb,mx]; ring
  have vX : volumeNat G (atKind kind .mixed)=12*2^k := by rw [component_vol,xm,xx,xb]; ring
  have vN := (two_vol G kind).1
  rw [vM,vX] at vN
  have vn : volumeNat G (nb kind)=(k+16)*2^k := by rw [vN]; ring
  have cross := counts_crossing G kind
  rw [mx,mb,xb,zero_add,add_zero] at cross
  exact ⟨vM,vX,vn,cross⟩

theorem exact_of_profiles (k : Nat) (order : 2≤Fintype.card V)
    (monoSize : sideSize (atKind kind .mono)=2^k) (mixedSize : sideSize (atKind kind .mixed)=3*2^k)
    (horizontal : ∀ v, kind v=.mono → neighbors G kind v .mono=k+1)
    (disjoint : ∀ v, kind v=.mono → neighbors G kind v .balanced=0)
    (mixed : ∀ v, kind v=.mixed → neighbors G kind v .mono=1 ∧ neighbors G kind v .mixed=2 ∧
      neighbors G kind v .balanced=1)
    (complement : (k+16)*2^k≤volumeNat G (atKind kind .balanced)) :
    conductance G (atKind kind .mono)=3/((k:ℝ)+4) ∧ conductance G (nb kind)=3/((k:ℝ)+16) ∧
      gap G order ≤ 6/((k:ℝ)+16) := by
  obtain ⟨vM,vX,vn,cross⟩ := counts_of_profiles G kind k monoSize mixedSize horizontal disjoint mixed
  obtain ⟨vMc,vNc⟩ := (two_vol G kind).2
  rw [vX] at vMc
  have monoLe : volumeNat G (atKind kind .mono)≤volumeNat G (fun v => !(atKind kind .mono v)) := by
    rw [vM,vMc]
    exact (Nat.mul_le_mul_right _ (by omega : k+4≤k+16)).trans (by omega)
  have nbLe : volumeNat G (nb kind)≤volumeNat G (fun v => !(nb kind v)) := by rwa [vn,vNc]
  have finish (s : V → Bool) (a : Nat) (vol : volumeNat G s=a*2^k) (pos : 0<a)
      (small : volumeNat G s≤volumeNat G (fun v => !(s v))) (arcs : crossingArcs G s=2*(3*2^k)) :
      conductance G s=3/(a:ℝ) ∧ gap G order≤6/(a:ℝ) := by
    have smallR : volume G s≤volume G (fun v => !(s v)) := by rw [volume_eq_nat,volume_eq_nat]; exact_mod_cast small
    have volR : volume G s=(a:ℝ)*2^k := by rw [volume_eq_nat]; exact_mod_cast vol
    have crossR := twice_boundary G s
    rw [arcs] at crossR
    push_cast at crossR
    have boundaryR : boundary G s=3*2^k := by linarith
    have volPos : 0<volume G s := volR ▸ mul_pos (Nat.cast_pos.mpr pos) (by positivity)
    have cut : conductance G s=3/(a:ℝ) := by
      rw [conductance,min_eq_left smallR,boundaryR,volR]
      field_simp
    have g := gap_le_cut_volumes G order s volPos (volPos.trans_le smallR)
    refine ⟨cut,?_⟩
    rw [mul_div_assoc,← conductance,cut] at g
    linarith only [g,show (6:ℝ)/a=2*(3/a) by ring]
  obtain ⟨m,_⟩ := finish _ (k+4) vM (by omega) monoLe cross.1
  obtain ⟨nbPhi,gapNB⟩ := finish _ (k+16) vn (by omega) nbLe cross.2
  exact_mod_cast And.intro m (And.intro nbPhi gapNB)
end ParityTunneling.OddConductance
