/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.FacetColors
import JFlat.MarkedAtlas
import JFlat.Embedded

/-! Index the terms of the evaluation by colorings of the geometric
components themselves. All comparisons with the word occur after
computing the polygon records. -/
namespace JFlat.Disk.Spherical
noncomputable section
open Roots

variable {w : Web} {p : Path} {c : Paint} {u : Word} {b : Bool} {K : Type} [Field K]

namespace Atlas

def index (A : Atlas w p) (ds : List Nat) (c : Paint) :
    Fin (record ds (read A.sheets c)).length ≃ {f // A.Colors c f} := by
  classical
  by_cases h : (read A.sheets c).isSome = true
  · obtain ⟨g,k⟩ := Classical.indefiniteDescription _ ((exists_color A.checked.components c).mp h)
    let f := g ∘ A.physical.symm
    have ok : A.Colors c f := by
      unfold Colors f
      simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using k
    have n : (record ds (read A.sheets c)).length = 1 := by
      rw [value A.checked.components k]
      rfl
    exact ⟨fun _ => ⟨f,ok⟩,fun _ => ⟨0,by omega⟩,
      fun i => Fin.ext (by simp; omega),fun i => Subtype.ext (A.uniqueness ok i.property)⟩
  · have n : (record ds (read A.sheets c)).length = 0 := by
      cases e : read A.sheets c with
      | none => rfl
      | some t => simp [e] at h
    have empty (x : {f // A.Colors c f}) : False :=
      h ((exists_color A.checked.components c).mpr ⟨_,x.property⟩)
    have impossible (i : Fin (record ds (read A.sheets c)).length) : False :=
      Nat.not_lt_zero i.val (i.isLt.trans_eq n)
    exact ⟨fun i => (impossible i).elim,fun x => (empty x).elim,
      fun i => (impossible i).elim,fun x => (empty x).elim⟩

theorem term (A : Atlas w p) (hc : c ∈ (enumerate w).toList) (ds : List Nat) :
    ∀ i, (record ds (read A.sheets c)).get i =
      ⟨euler p c 0,euler p c 1,euler p c 2,((p.flatMap dotLabels).map (hue c)).zip ds⟩ := by
  rw [A.checked.agrees c hc]
  by_cases ok : accepts p c = true
  · rw [sewn,ite_eq_left ok,record]
    intro i
    have z : i = ⟨0,by simp⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst i
    simp
  · simp [sewn,ok,record]

def incidence (A : Atlas w u.path) (hc : c ∈ (enumerate w).toList) :
    Incidence w u c (record u.dots (read A.sheets c)) where
  restriction := (A.index u.dots c).trans (A.colorEquiv hc)
  euler0 i := congrArg Term.c0 (A.term hc u.dots i)
  euler1 i := congrArg Term.c1 (A.term hc u.dots i)
  euler2 i := congrArg Term.c2 (A.term hc u.dots i)
  marks i := congrArg Term.dots (A.term hc u.dots i)

theorem evaluation (A : Atlas w p) (r : Roots K) (ds : List Nat)
    (hc : c ∈ (enumerate w).toList) :
    r.total (record ds (read A.sheets c)) = r.val ((Word.mk p ds).value c) := by
  rw [r.disk_sum,A.checked.agrees c hc,r.weight]

end Atlas

theorem marked_incidence (hw : (w,b) ∈ marked) (hp : u.path ∈ paths w b) :
    ∃ A : Atlas w u.path, ∀ c ∈ (enumerate w).toList,
      Nonempty (Incidence w u c (record u.dots (read A.sheets c))) := by
  obtain ⟨A⟩ := marked_atlas hw hp
  exact ⟨A,fun _ hc => ⟨A.incidence hc⟩⟩

theorem marked_evaluation (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) (r : Roots K) :
    ∃ A : Atlas w p, ∀ f, Exhaust.Tait w f →
    ∃ c ∈ (enumerate w).toList, (∀ e ∈ edges w, hue c e = f e) ∧
      (accepts p c = true ↔ ∃! g, A.Colors c g) ∧
      ∀ ds, r.total (record ds (read A.sheets c)) = r.val ((Word.mk p ds).value c) := by
  obtain ⟨A⟩ := marked_atlas hw hp
  refine ⟨A,fun f h => ?_⟩
  obtain ⟨c,hc,e⟩ := (Exhaust.all_eight hw).complete f h
  exact ⟨c,hc,e,A.exactly_one hc,fun ds => A.evaluation r ds hc⟩

end
end JFlat.Disk.Spherical
