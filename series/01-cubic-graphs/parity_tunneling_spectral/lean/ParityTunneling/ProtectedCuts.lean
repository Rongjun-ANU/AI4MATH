import ParityTunneling.ProtectedFamily

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Every newly inserted triangle gives a three-edge cut with cycles on
both sides, in the actual simple graph of the protected construction. -/
namespace ParityTunneling.ProtectedCuts
open Tait Tait.Truncation
open Truncation ProtectedIterates ProtectedRotation ProtectedFamily
def triangleOn (G : SimpleGraph V) (P : V → Prop) :=
  ∃ f : Port → V, Function.Injective f ∧ ∀ i, P (f i) ∧ G.Adj (f i) (f (i+1))
abbrev Boundary (G : SimpleGraph V) (P : V → Prop) := {e : V × V // P e.1 ∧ ¬P e.2 ∧ G.Adj e.1 e.2}
private theorem triangle {G : Graph V} (R : Rotation G) {s : V → Bool} (v : Selected s)
    (P : Point s → Prop) (belongs : ∀ i, P (attach s v.val i)) : triangleOn (graph (growRotation R s)) P :=
  ⟨attach s v.val,corner_inj v.property,fun i => ⟨belongs i,1,2,Join.forward v.val v.property i⟩⟩
private def crossing {G : Graph V} (R : Rotation G) {s : V → Bool} (v : Selected s) (i : Port) :
    Boundary (graph (growRotation R s)) (fun p => p.1=v.val) :=
  let n := R.twin (v.val,i)
  ⟨(attach s v.val i,attach s n.1 n.2),attach_fst ..,
    fun eq => R.noLoop (v.val,i) ((attach_fst ..).symm.trans eq),
    _,_,Join.external ((R.joins (v.val,i) n).mpr rfl)⟩
private theorem cut_card {G : Graph V} (R : Rotation G) {s : V → Bool} (v : Selected s) :
    Nat.card (Boundary (graph (growRotation R s)) (fun p => p.1=v.val))=3 := by
  have inj : Function.Injective (crossing R v) := fun _ _ e =>
    corner_inj v.property (congrArg (fun t => t.val.1) e)
  have onto : Function.Surjective (crossing R v) := by
    rintro ⟨⟨a,b⟩,inA,outB,i,j,h⟩
    change Join G s a i b j at h
    cases h with
    | @external x l y r edge =>
      have xv : x=v.val := (attach_fst s x l).symm.trans inA
      subst x
      have eq := (R.joins (v.val,l) (y,r)).mp edge
      refine ⟨l,Subtype.ext ?_⟩
      change (attach s v.val l,attach s (R.twin (v.val,l)).1 (R.twin (v.val,l)).2)=_
      rw [eq]
    | forward x _ t => exact False.elim (outB ((attach_fst ..).trans ((attach_fst ..).symm.trans inA)))
    | backward x _ t => exact False.elim (outB ((attach_fst ..).trans ((attach_fst ..).symm.trans inA)))
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨inj,onto⟩)).symm.trans (Nat.card_fin 3)
private def child (A : Stage) (v : Selected A.active) : Selected (grow A).active :=
  ⟨attach A.active v.val 0,by change A.active (attach A.active v.val 0).1=true; rw [attach_fst]; exact v.property⟩
private theorem children_inj (A : Stage) : Function.Injective (child A) := by
  intro a b h
  exact Subtype.ext ((attach_fst _ _ _).symm.trans ((congrArg (fun t => t.val.1) h).trans (attach_fst _ _ _)))
private def descendant (v : Selected ProtectedSeed.stage.active) : (m : Nat) → Selected (iterate ProtectedSeed.stage m).active
  | 0 => v
  | m+1 => child _ (descendant v m)
private theorem descend_inj (m : Nat) : Function.Injective (fun v => descendant v m) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih => exact (children_inj _).comp ih
theorem cyclic_cut (m : Nat) (v : Selected (iterate ProtectedSeed.stage m).active) :
    let H := graph (atStage (m+1))
    let P := fun x : (iterate ProtectedSeed.stage (m+1)).V => x.1=v.val
    Nat.card (Boundary H P)=3 ∧ triangleOn H P ∧ triangleOn H (fun x => ¬P x) := by
  let a : Selected ProtectedSeed.stage.active := ⟨0,by decide⟩
  let b : Selected ProtectedSeed.stage.active := ⟨1,by decide⟩
  have diff : descendant a m≠descendant b m :=
    fun e => (by decide : (0:Fin 40)≠1) (congrArg Subtype.val (descend_inj m e))
  obtain ⟨w,ne⟩ : ∃ w : Selected (iterate ProtectedSeed.stage m).active, w≠v := by
    by_cases h : descendant a m=v
    · exact ⟨descendant b m,fun eq => diff (h.trans eq.symm)⟩
    · exact ⟨_,h⟩
  exact ⟨cut_card (atStage m) v,triangle (atStage m) v _ (fun i => attach_fst _ _ i),
    triangle (atStage m) w _ (fun i eq => ne (Subtype.ext ((attach_fst _ _ i).symm.trans eq)))⟩
end ParityTunneling.ProtectedCuts
