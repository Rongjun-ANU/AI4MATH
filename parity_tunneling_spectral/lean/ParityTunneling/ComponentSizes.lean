import ParityTunneling.FiveFoldQuotient
import Mathlib.Data.List.NodupEquivFin
import Mathlib.SetTheory.Cardinal.Finite

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Cardinalities of the components themselves, by a bijection with canonical
proper representatives. -/

namespace ParityTunneling.FiveFoldQuotient
open Tait.Nanotube Tait.Nanotube.Connectivity

abbrev SectorAt (k : Nat) (hk : 2≤k) (r : Residue) :=
  {q : QuotientColoring (k-1) // quotientResidue k hk q = r}

private def sendRep (k : Nat) (hk : 2≤k) (r : Residue) :
    {x // x ∈ componentList (k-1) r} → SectorAt k hk r := fun x =>
  ⟨Quotient.mk (orbitSetoid _) ⟨x.val,representatives_valid (list_spec.mp x.property).1⟩,
    (list_spec.mp x.property).2⟩

private theorem bijective_rep (k : Nat) (hk : 2≤k) (r : Residue) :
    Function.Bijective (sendRep k hk r) := by
  constructor
  · intro x y eq
    apply Subtype.ext
    exact representative_unique (list_spec.mp x.property).1 (list_spec.mp y.property).1
      (Quotient.exact (congrArg Subtype.val eq))
  · rintro ⟨q,hq⟩
    induction q using Quotient.inductionOn with
    | _ a =>
      obtain ⟨y,hy,orb⟩ := representative_exists a.property
      obtain ⟨s,hs⟩ := orb
      have eq : residue y = r := (congrArg residue hs).symm.trans ((residue_rename hk a.property s).trans hq)
      refine ⟨⟨y,list_spec.mpr ⟨hy,eq⟩⟩,Subtype.ext (Quotient.sound ?_)⟩
      exact orbit_symm ⟨s,hs⟩

theorem sector_card (k : Nat) (hk : 2≤k) (r : Residue) :
    Nat.card (SectorAt k hk r) = (componentList (k-1) r).length := by
  let e := (List.Nodup.getEquiv _ (componentList_nodup (k-1) r)).trans
    (Equiv.ofBijective _ (bijective_rep k hk r))
  simpa using Nat.card_congr e.symm

def ComponentAt (k : Nat) (q : QuotientColoring (k-1)) :=
  {t // Connected (k-1) q t}

theorem component_card (k : Nat) (hk : 5≤k) (q : QuotientColoring (k-1)) :
    Nat.card (ComponentAt k q) = Nat.card (SectorAt k (by omega) (quotientResidue k (by omega) q)) := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun _ => (connected_iff_residue k hk q _).trans eq_comm)

def lowResidue (k : Nat) : Residue := ⟨k%2,by omega⟩
def highResidue (k : Nat) : Residue := ⟨k%2+2,by omega⟩

theorem component_size_difference (k : Nat) (hk : 2≤k) :
    FiveFold.closedDifference k = Int.ofNat (Nat.card (SectorAt k hk (lowResidue k))) -
      Int.ofNat (Nat.card (SectorAt k hk (highResidue k))) := by
  rw [sector_card,sector_card]
  let t := (k-2)/2
  by_cases even : k%2=0
  · have kk : k=2+2*t := by dsimp [t]; omega
    have lo : lowResidue k=0 := Fin.ext even
    have hi : highResidue k=2 := Fin.ext (by change k%2+2=2; omega)
    rw [lo,hi,show k-1=2*t+1 by omega,kk]
    exact (quotient_difference t).1
  · have kk : k=3+2*t := by dsimp [t]; omega
    have lo : lowResidue k=1 := Fin.ext (by change k%2=1; omega)
    have hi : highResidue k=3 := Fin.ext (by change k%2+2=3; omega)
    rw [lo,hi,show k-1=2*t+2 by omega,kk]
    exact (quotient_difference t).2

theorem alternatives (k : Nat) (hk : 5≤k) (q : QuotientColoring (k-1)) :
    quotientResidue k (by omega) q = lowResidue k ∨ quotientResidue k (by omega) q = highResidue k := by
  induction q using Quotient.inductionOn with
  | _ x =>
    change residue x.val = _ ∨ residue x.val = _
    have h := (Tait.Nanotube.Thresholds.fivefold k hk).2.2.2 x.val x.property
    have b := (residue x.val).isLt
    by_cases e : (residue x.val).val = k%2
    · exact .inl (Fin.ext e)
    · exact .inr (Fin.ext (by change (residue x.val).val=k%2+2; omega))

private theorem both_sectors (k : Nat) (hk : 5≤k) :
    (∃ q, quotientResidue k (by omega) q = lowResidue k) ∧
    (∃ q, quotientResidue k (by omega) q = highResidue k) := by
  obtain ⟨x,y,hx,hy,apart,_⟩ := (Thresholds.fivefold k hk).2.1
  let a := Quotient.mk (orbitSetoid _) (⟨x,hx⟩ : Vertex (k-1))
  let b := Quotient.mk (orbitSetoid _) (⟨y,hy⟩ : Vertex (k-1))
  have dif : quotientResidue k (by omega) a ≠ quotientResidue k (by omega) b :=
    fun eq => apart ((Thresholds.five_classified k hk x y hx hy).mpr eq)
  rcases alternatives k hk a with h|h <;> rcases alternatives k hk b with j|j
  · exact False.elim (dif (h.trans j.symm))
  · exact ⟨⟨a,h⟩,⟨b,j⟩⟩
  · exact ⟨⟨b,j⟩,⟨a,h⟩⟩
  · exact False.elim (dif (h.trans j.symm))

/-- There is a component strictly larger than every other component of
the five-fold tube. All largest vertices belong to that same component. -/
theorem unique_largest_component (k : Nat) (hk : 5≤k) :
    ∃ q : QuotientColoring (k-1), ∀ t : QuotientColoring (k-1),
      ¬ Connected (k-1) q t → Nat.card (ComponentAt k t) < Nat.card (ComponentAt k q) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := both_sectors k hk
  have ne := FiveFold.difference_ne_zero (k:=k) (by omega)
  rw [component_size_difference k (by omega)] at ne
  by_cases large : Nat.card (SectorAt k (by omega) (lowResidue k)) <
      Nat.card (SectorAt k (by omega) (highResidue k))
  · refine ⟨b,fun t apart => ?_⟩
    rw [component_card k hk t,component_card k hk b,hb]
    rcases alternatives k hk t with j|j
    · rwa [j]
    · exact False.elim (apart ((connected_iff_residue k hk b t).mpr (hb.trans j.symm)))
  · refine ⟨a,fun t apart => ?_⟩
    rw [component_card k hk t,component_card k hk a,ha]
    rcases alternatives k hk t with j|j
    · exact False.elim (apart ((connected_iff_residue k hk a t).mpr (ha.trans j.symm)))
    · rw [j]
      exact lt_of_le_of_ne (Nat.le_of_not_gt large) (fun eq => ne (by rw [eq,sub_self]))

end ParityTunneling.FiveFoldQuotient
