import ParityTunneling.FiveRotation

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Exact degree-weighted sector proportions in each of the two physical components. -/
namespace ParityTunneling.FiveSectorVolumes
open Tait.Nanotube Tait.Nanotube.Connectivity FiveFoldQuotient FiveCrossing
open FiveRotation TubeConnectivity

private theorem invariant {L} (hl : 4≤L) (d : Fin 5) (q : QuotientColoring L) :
    quotientResidue (L+1) (by omega) (iso L d q)=quotientResidue (L+1) (by omega) q := by
  let h : 2≤L+1 := by omega
  let G := FiveMoves.graph L
  let e := iso L d
  let res := quotientResidue (L+1) h
  have size (v : QuotientColoring L) :
      Nat.card {z // G.Reachable v z}=Nat.card (FiveGap.Part L h (res v)) :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun z => (five_reachable_iff L hl v z).trans eq_comm))
  have E : {z // G.Reachable q z} ≃ {z // G.Reachable (e q) z} :=
    e.toEquiv.subtypeEquiv (fun z => (SimpleGraph.Iso.reachable_iff (φ:=e) (u:=q) (v:=z)).symm)
  have same := (size q).symm.trans ((Nat.card_congr E).trans (size (e q)))
  have distinct : Nat.card (FiveGap.Part L h (lowResidue (L+1)))≠Nat.card (FiveGap.Part L h (highResidue (L+1))) := by
    intro bad
    apply FiveFold.difference_ne_zero (k:=L+1) h
    rw [component_size_difference (L+1) h,bad,sub_self]
  change res (e q)=res q
  rcases alternatives (L+1) (by omega) q with a|a <;> rcases alternatives (L+1) (by omega) (e q) with b|b <;>
    change res q=_ at a <;> change res (e q)=_ at b <;> rw [a,b] at same ⊢ <;> tauto

noncomputable def sectorIso {L} (hl : 4≤L) (r : Residue) (d : Fin 5) :
    FiveGap.graph L (by omega) r ≃g FiveGap.graph L (by omega) r where
  toEquiv := (iso L d).toEquiv.subtypeEquiv (fun q => by
    change _ ↔ quotientResidue (L+1) (by omega) (iso L d q)=r
    rw [invariant hl d q])
  map_rel_iff' := (iso L d).map_rel_iff

private theorem occurrences {L} (q : QuotientColoring L) (c : Fin 3) :
    (∑ j : Fin 5, if port j q=c then 1 else 0 : Nat)=(if c=0 then 3 else 1) := by
  induction q using Quotient.inductionOn with
  | _ x =>
    have t : ∀ c : Fin 3, FivePolar.profiles.all (fun p => decide
        ((∑ j : Fin 5, if FivePolar.sector p j.val=c then 1 else 0 : Nat)=if c=0 then 3 else 1))=true := by native_decide
    exact of_decide_eq_true (List.all_eq_true.mp (t c) _ (FivePolar.north_valid (FivePolar.proper x).1))

theorem weighted {L} (hl : 4≤L) (r : Residue) (c : Fin 3)
    (w : FiveGap.Part L (by omega) r → Nat)
    (fixed : ∀ d x, w (sectorIso hl r d x)=w x) :
    5*(∑ x, if port 0 x.val=c then w x else 0)=(if c=0 then 3 else 1)*(∑ x, w x) := by
  let S := FiveGap.Part L (by omega) r
  let atPort (j : Fin 5) (x : S) := if port j x.val=c then w x else 0
  have per (j : Fin 5) : (∑ x, atPort j x)=∑ x, atPort 0 x := by
    have perm := (sectorIso hl r j).toEquiv.sum_comp (atPort 0)
    convert perm using 1
    apply Finset.sum_congr rfl; intro x _
    change _ = if port 0 (iso L j x.val)=c then w (sectorIso hl r j x) else 0
    rw [port_image,fixed]
  have each (x : S) : (∑ j, atPort j x)=(if c=0 then 3 else 1)*w x := by
    rw [← occurrences x.val c,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _; by_cases e : port j x.val=c <;> simp [atPort,e]
  calc
    _ = ∑ j : Fin 5, ∑ x, atPort j x := by simp only [per,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; rfl
    _ = ∑ x, ∑ j : Fin 5, atPort j x := Finset.sum_comm
    _ = _ := by simp only [each,Finset.mul_sum]; rfl

noncomputable def volume {L} (h : 2≤L+1) (r : Residue) (c : Fin 3) :=
  ∑ q : FiveGap.Part L h r, if port 0 q.val=c then (FiveGap.graph L h r).degree q else 0

/-- The ratios hold at every length k≥5, before taking a limit. -/
theorem exact_volumes {L} (hl : 4≤L) (r : Residue) :
    volume (L:=L) (by omega) r 0=3*volume (L:=L) (by omega) r 1 ∧
    volume (L:=L) (by omega) r 1=volume (L:=L) (by omega) r 2 := by
  let w (x : FiveGap.Part L (by omega) r) := (FiveGap.graph L (by omega) r).degree x
  have counts (c : Fin 3) : 5*volume (L:=L) (by omega) r c=(if c=0 then 3 else 1)*∑ x, w x :=
    weighted hl r c w (fun d x => (sectorIso hl r d).degree_eq x)
  have a := counts 0; have b := counts 1; have c := counts 2
  norm_num at a b c
  omega
end ParityTunneling.FiveSectorVolumes
