import ParityTunneling.MixedFibers
import ParityTunneling.OddSectorCut

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Transport the mixed-source transfer counts onto the actual labeled
perfect-matching fibers, sector by sector. -/
namespace ParityTunneling.MixedCounts
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open SixOrbits MatchingPaths OddConductance OddSectorCut MixedFibers
abbrev State (L : Nat) := Labeled L .all
instance : Fintype Color := Fintype.ofList colors mem_colors
theorem color_sum (f : Color → Nat) : (colors.map f).sum=∑ o, f o := by
  have eq : (Finset.univ : Finset Color)={.red,.green,.blue} := by decide
  rw [eq]; simp [colors,add_assoc]
def Restricted {L} (x : State L) (o : Color) (s : Kind) :=
  {y : State L // Fixed o x.val y.val ∧ kind (Quotient.mk _ y)=s}
private noncomputable def restrictEquiv {L} (x : State L) (o : Color) (s : Kind) :
    {y : Labeled L (sector s) // Fixed o x.val y.val} ≃ Restricted x o s where
  toFun y := ⟨⟨y.val.val,y.val.property.1,y.val.property.2.1,rfl⟩,y.property,
    (raw_kind _ s).mpr y.val.property.2.2⟩
  invFun y := ⟨⟨y.val.val,y.val.property.1,y.val.property.2.1,(raw_kind _ s).mp y.property.2⟩,y.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
private theorem list_count (xs : List α) (p : α → Bool) :
    (xs.filter p).length=∑ i : Fin xs.length, if p xs[i.val] then 1 else 0 := by
  have count (ys : List α) : (ys.filter p).length=(ys.map (fun y => if p y then 1 else 0)).sum := by
    induction ys with
    | nil => rfl
    | cons y ys ih => cases ey : p y <;> simp [ey,ih,Nat.add_comm]
  have e := congrArg (fun ys : List α => (ys.map (fun y => if p y then 1 else 0)).sum) (List.ofFn_getElem (xs:=xs))
  exact (count xs).trans (by simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_apply] using e.symm)
private theorem filtered {L xs} {x : State L} (ok : xs∈closedCodes 6 L Sector.all.accepts)
    (dec : decode L xs=some x.val) (o : Color) (s : Kind) :
    Nat.card (Restricted x o s)=((closedCodes 6 L (sector s).accepts).filter (agree o xs)).length := by
  classical
  rw [← Nat.card_congr (restrictEquiv x o s),Nat.card_eq_fintype_card,Fintype.card_subtype,list_count]
  let F (y : Labeled L (sector s)) := if Fixed o x.val y.val then 1 else 0
  have count : (Finset.univ.filter fun y : Labeled L (sector s) => Fixed o x.val y.val).card=∑ y, F y := by
    simp [F,Finset.sum_boole]
  rw [count,← (namedIndex L (sector s)).sum_comp F]
  apply Finset.sum_congr rfl
  intro i _
  let y : CodeAt L (sector s) := ⟨_,List.getElem_mem i.isLt⟩
  have eq := CodeMatching.agree_iff (Or.inr rfl) o ok (code_all y.property) dec (decoded y)
  unfold F
  rw [namedIndex_at]
  change (if Fixed o x.val (physical y).val then 1 else 0)=(if agree o xs y.val then 1 else 0)
  change agree o xs y.val=true ↔ Fixed o x.val (physical y).val at eq
  by_cases h : agree o xs y.val=true
  · simp [h,eq.mp h]
  · simp [h,mt eq.mpr h]

theorem representative {L} (q : Orbits L .all) (hm : kind q=.mixed) :
    ∃ (x : State L) (xs : Code), Quotient.mk _ x=q ∧ xs∈closedCodes 6 L (OddPairings.fixedNames false) ∧
      decode L xs=some x.val := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep q
  have raw := (raw_kind a .mixed).mp hm
  have cert : ((words 6).filter Sector.twoColors.accepts).all (fun u => decide
      (∃ τ : Names, OddPairings.fixedNames false (u.map τ)=true))=true := by native_decide
  obtain ⟨τ,ren⟩ := of_decide_eq_true (List.all_eq_true.mp cert a.val.cap.boundary
    (List.mem_filter.mpr ⟨(mem_words ..).mpr a.property.1.width,raw⟩))
  let x := τ • a
  have boundary : x.val.cap.boundary=a.val.cap.boundary.map τ := by
    change (mapCap τ a.val.cap).boundary=_; cases a.val.cap <;> rfl
  have fits : IsProper 6 L (OddPairings.fixedNames false) x.val :=
    ⟨x.property.1,x.property.2.1,boundary ▸ ren⟩
  obtain ⟨xs,ok,dec⟩ := GraphRows.complete fits
  exact ⟨x,xs,Quotient.sound ⟨τ,rfl⟩,ok,dec⟩

theorem physical_counts {n xs} {x : State (2*n)}
    (ok : xs∈closedCodes 6 (2*n) (OddPairings.fixedNames false)) (dec : decode (2*n) xs=some x.val) (s : Kind) :
    (∑ o, Nat.card (Restricted x o s))=expected (sector s) := by
  rw [← color_sum]
  have eq := counts ok (sector s) (by cases s <;> simp [allowed,sector])
  rw [← eq]
  exact congrArg List.sum (List.map_congr_left (fun o _ => filtered (code_all ok) dec o s))
end ParityTunneling.MixedCounts
