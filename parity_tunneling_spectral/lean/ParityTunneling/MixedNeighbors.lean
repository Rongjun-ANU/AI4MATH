import ParityTunneling.MatchingCube
import ParityTunneling.MixedCounts

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Recover individual, distinct Kempe neighbors from labeled matching
fibers and prove the exact degree profile of every mixed source. -/
namespace ParityTunneling.MixedNeighbors
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open SixOrbits PhysicalMoves MatchingPaths OddConductance OddSectorCut MixedCounts
open MatchingCube (Fiber)
private theorem card_sum {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] :
    Nat.card {v // p v}=∑ v, if p v then 1 else 0 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; simp [Finset.sum_boole]
private theorem few {n xs} {x : State (2*n)}
    (ok : xs∈closedCodes 6 (2*n) (OddPairings.fixedNames false)) (dec : decode (2*n) xs=some x.val) (o : Color) :
    Nat.card (Fiber x o)<16 := by
  classical
  have bound (s : Kind) := (Finset.single_le_sum (f:=fun j => Nat.card (Restricted x j s))
    (fun j _ => Nat.zero_le _) (Finset.mem_univ o)).trans_eq (physical_counts ok dec s)
  have split : Nat.card (Fiber x o)=Nat.card (Restricted x o .mono)+Nat.card (Restricted x o .mixed)+Nat.card (Restricted x o .balanced) := by
    unfold Fiber Restricted
    rw [card_sum,card_sum,card_sum,card_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    cases h : kind (Quotient.mk _ y) <;> by_cases f : Fixed o x.val y.val <;> simp [h,f]
  have a : Nat.card (Restricted x o .mono)≤2 := bound .mono
  have b : Nat.card (Restricted x o .mixed)≤10 := bound .mixed
  have c : Nat.card (Restricted x o .balanced)≤2 := bound .balanced
  omega

private theorem occurs {L} (x : State L) (c : Color) : ∃ k, read x.val k=some c := by
  obtain ⟨f,eq⟩ := RowColorings.exists_build x.val x.property
  have ok := (RowColorings.build_iff (Or.inr rfl) L f).mp (eq ▸ x.property)
  have v := ok 0 (by omega) 0 (MonoRings.size_pos L 0)
  change vertexProper (some (f (.cut 0 0))) (some (f (.ring 0 5))) (some (f (.ring 0 0))) at v
  simp only [vertexProper,Option.some.injEq] at v
  obtain ⟨_,_,_,rfl,rfl,rfl,dist⟩ := v
  have all := (by decide : ∀ (a b d u : Color), a≠b ∧ b≠d ∧ d≠a → a=u ∨ b=u ∨ d=u) _ _ _ c dist
  have found (k : Key) (live : RowColorings.Live 6 L k) (hc : f k=c) : ∃ j, read x.val j=some c :=
    ⟨k,by rw [← eq,RowColorings.read_build,if_pos live,hc]⟩
  rcases all with h|h|h
  · exact found (.cut 0 0) ⟨by omega,by decide⟩ h
  · exact found (.ring 0 5) ⟨by omega,by simp [RowColorings.rowSize]⟩ h
  · exact found (.ring 0 0) ⟨by omega,MonoRings.size_pos ..⟩ h
private def share {L} (x y : State L) (o p : Color) := ∀ k, read x.val k=some o ↔ read y.val k=some p
private theorem unique_right {L} {x y : State L} {o p q} (a : share x y o p) (b : share x y o q) : p=q := by
  obtain ⟨k,h⟩ := occurs x o
  exact Option.some.inj (((a k).mp h).symm.trans ((b k).mp h))
private theorem share_names {L} (x y : State L) (o : Color) (σ : Names) :
    Fixed o x.val (σ • y).val ↔ share x y o (σ.symm o) := by
  unfold Fixed share
  apply forall_congr'; intro k
  rw [read_names]
  cases e : read y.val k <;> simp [σ.eq_symm_apply]
private theorem mk_names {L} (y : State L) (σ : Names) :
    (Quotient.mk _ (σ • y) : Orbits L .all)=Quotient.mk _ y := Quotient.sound ⟨σ,rfl⟩
private theorem two_matches {L} {x y : State L} {o p a b} (h : share x y o p) (g : share x y a b)
    (distinct : o≠a) : (Quotient.mk _ x : Orbits L .all)=Quotient.mk _ y := by
  have targets : p≠b := fun eq => distinct (unique_right (x:=y) (y:=x) (fun k => (h k).symm)
    (fun k => eq ▸ (g k).symm))
  obtain ⟨τ,ot,at'⟩ := (by native_decide : ∀ (o a p b : Color), o≠a → p≠b →
    ∃ τ : Names, τ o=p ∧ τ a=b) o a p b distinct targets
  have ren : τ • x=y := by
    apply read_injective; intro k
    rw [read_names]
    have domain := (MonoRings.present x k).trans (MonoRings.present y k).symm
    have mapped (i : Color) : (read x.val k).map τ=some (τ i) ↔ read x.val k=some i := by
      cases e : read x.val k <;> simp [τ.injective.eq_iff]
    apply (by decide : ∀ (u v : Option Color) (o a : Color), o≠a →
      (u.isSome=true ↔ v.isSome=true) → (u=some o ↔ v=some o) → (u=some a ↔ v=some a) → u=v)
      _ _ (τ o) (τ a) (fun eq => distinct (τ.injective eq)) (by simpa using domain)
    · exact (mapped o).trans (ot ▸ h k)
    · exact (mapped a).trans (at' ▸ g k)
  exact (mk_names x τ).symm.trans (congrArg (Quotient.mk _) ren)

private noncomputable def mass {L} (x y : State L) : Nat :=
  open Classical in ∑ o : Color, ∑ σ : Names, if Fixed o x.val (σ • y).val then 1 else 0
private theorem self_mass {L} (x y : State L) (same : (Quotient.mk _ y : Orbits L .all)=Quotient.mk _ x) :
    mass x y=6 := by
  classical
  obtain ⟨τ,h⟩ := Quotient.exact same
  change τ • x=y at h
  subst y
  have iff (o : Color) (σ : Names) : Fixed o x.val (σ • τ • x).val ↔ (σ*τ) o=o := by
    rw [← mul_smul,share_names]
    constructor
    · intro t
      have e := unique_right (x:=x) (y:=x) (o:=o) (p:=o) (fun _ => Iff.rfl) t
      exact (σ*τ).apply_eq_iff_eq_symm_apply.mpr e
    · intro e
      have rev : (σ*τ).symm o=o := ((σ*τ).apply_eq_iff_eq_symm_apply.mp e).symm
      rw [rev]; exact fun _ => Iff.rfl
  unfold mass
  simp_rw [iff]
  exact (by native_decide : ∀ t : Names, (∑ a : Color, ∑ s : Names, if (s*t) a=a then 1 else 0 : Nat)=6) τ
private theorem outside_mass {L} (x y : State L)
    (apart : (Quotient.mk _ x : Orbits L .all)≠Quotient.mk _ y) (small : ∀ o, Nat.card (Fiber x o)<16) :
    mass x y=(if (graph L .all).Adj (Quotient.mk _ x) (Quotient.mk _ y) then 2 else 0) := by
  classical
  by_cases e : (graph L .all).Adj (Quotient.mk _ x) (Quotient.mk _ y)
  · rw [if_pos e]
    obtain ⟨z,eq,step⟩ := MonoNeighbors.from_source x e
    obtain ⟨o,h⟩ := TubeConnectivity.one_fixed (x:=x) (y:=z) step
    obtain ⟨σ,r⟩ := Quotient.exact eq
    change σ • y=z at r
    rw [← r] at h
    let p := σ.symm o
    have one : share x y o p := (share_names x y o σ).mp h
    have iff (a : Color) (s : Names) : Fixed a x.val (s • y).val ↔ a=o ∧ s.symm a=p := by
      rw [share_names]
      constructor
      · intro g
        obtain rfl : a=o := Classical.byContradiction (fun ne => apart (two_matches g one ne))
        exact ⟨rfl,unique_right g one⟩
      · rintro ⟨rfl,eq⟩; rwa [eq]
    unfold mass
    simp_rw [iff]
    exact (by native_decide : ∀ (o p : Color), (∑ a : Color, ∑ s : Names,
      if a=o ∧ s.symm a=p then 1 else 0 : Nat)=2) o p
  · rw [if_neg e]
    apply Finset.sum_eq_zero
    intro o _
    apply Finset.sum_eq_zero
    intro s _
    apply if_neg
    intro f
    have rep := mk_names y s
    let target : Fiber x o := ⟨s • y,f⟩
    have edge := MatchingCube.adjacent_of_small target (small o) (fun eq => apart (eq.trans rep))
    exact e (rep ▸ edge)

private noncomputable def labeled {L} : (Orbits L .all × Names) ≃ State L := by
  let f (v : Orbits L .all × Names) := v.2 • v.1.out
  have atOrbit (q : Orbits L .all) (s : Names) : Quotient.mk _ (f (q,s))=q := (mk_names q.out s).trans (Quotient.out_eq q)
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨p,t⟩ ⟨q,s⟩ h
    have eq := (atOrbit p t).symm.trans ((congrArg (Quotient.mk _) h).trans (atOrbit q s))
    subst q
    exact Prod.ext rfl (action_free p.out h)
  · intro x
    let q : Orbits L .all := Quotient.mk _ x
    obtain ⟨s,hs⟩ := Quotient.exact (Quotient.out_eq q).symm
    exact ⟨(q,s),hs⟩
private theorem counted {L} (x : State L) (small : ∀ o, Nat.card (Fiber x o)<16) (k : Kind) :
    (∑ o, Nat.card (Restricted x o k))=2*neighbors (graph L .all) kind (Quotient.mk _ x) k+
      (if kind (Quotient.mk _ x)=k then 6 else 0) := by
  classical
  let q : Orbits L .all := Quotient.mk _ x
  let F (o : Color) (y : State L) := if Fixed o x.val y.val ∧ kind (Quotient.mk _ y)=k then 1 else 0
  have per (o : Color) : Nat.card (Restricted x o k)=∑ t : Orbits L .all, ∑ σ : Names, F o (σ • t.out) := by
    unfold Restricted; rw [card_sum]
    change (∑ y, F o y)=_
    rw [← (labeled (L:=L)).sum_comp (F o),Fintype.sum_prod_type]
    rfl
  simp_rw [per]
  rw [Finset.sum_comm]
  have grouped (t : Orbits L .all) :
      (∑ o : Color, ∑ σ : Names, F o (σ • t.out))=(if kind t=k then mass x t.out else 0) := by
    have rep (σ : Names) : Quotient.mk _ (σ • t.out)=t := (mk_names t.out σ).trans (Quotient.out_eq t)
    by_cases h : kind t=k <;> simp [F,rep,h,mass]
  simp_rw [grouped]
  have value (t : Orbits L .all) : (if kind t=k then mass x t.out else 0)=
      2*(if (graph L .all).Adj q t ∧ kind t=k then 1 else 0)+(if t=q ∧ kind q=k then 6 else 0) := by
    by_cases h : t=q
    · subst t
      rw [self_mass x q.out (Quotient.out_eq q)]; simp
    · have apart : (Quotient.mk _ x : Orbits L .all)≠Quotient.mk _ t.out :=
        fun eq => h (eq.trans (Quotient.out_eq t)).symm
      rw [outside_mass x _ apart small,Quotient.out_eq]
      change (if kind t=k then (if (graph L .all).Adj q t then 2 else 0) else 0)=_
      by_cases hit : (graph L .all).Adj q t <;> by_cases side : kind t=k <;> simp [h,hit,side]
  simp_rw [value,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold neighbors
  congr 1
  by_cases yes : kind q=k <;> simp [yes,q] at *

/-- The physical single-switch graph has the exact profile (1,2,1)
at every mixed coloring, at every odd length. -/
theorem profile (n : Nat) (q : Orbits (2*n) .all) (hm : kind q=.mixed) :
    neighbors (graph (2*n) .all) kind q .mono=1 ∧ neighbors (graph (2*n) .all) kind q .mixed=2 ∧
      neighbors (graph (2*n) .all) kind q .balanced=1 := by
  obtain ⟨x,xs,rfl,ok,dec⟩ := MixedCounts.representative q hm
  have num (k : Kind) := (counted x (few ok dec) k).symm.trans (physical_counts ok dec k)
  have a := num .mono
  have b := num .mixed
  have c := num .balanced
  simp [hm,sector,MixedFibers.expected] at a b c
  omega

/-- The two cut conductances and sharp gap bound for odd k=5+2t. -/
theorem exact_odd (t : Nat) : ∃ h : 2≤Fintype.card (Orbits (4+2*t) .all),
    Spectral.conductance (graph (4+2*t) .all) (atKind kind .mono)=3/((5+2*t:Nat)+4:ℝ) ∧
    Spectral.conductance (graph (4+2*t) .all) (nb kind)=3/((5+2*t:Nat)+16:ℝ) ∧
    Spectral.gap (graph (4+2*t) .all) h≤6/((5+2*t:Nat)+16:ℝ) := by
  apply MonoNeighbors.sharp_of_mixed
  rw [show 4+2*t=2*(t+2) by omega]
  exact profile (t+2)
end ParityTunneling.MixedNeighbors
