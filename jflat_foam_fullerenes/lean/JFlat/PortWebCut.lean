/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortWebSplice
import JFlat.PortWebTurn

/-! Identification with the original web left in corner zero.
The bound on labels is needed only to compare with the fixed array
used by the executable splice. -/
namespace JFlat.Disk.Transfer
noncomputable section

namespace Exterior

variable {w r : Web} {m a b c d : ℕ}

theorem fresh_of_cut (h : cut w m = some (r,a,b,c,d)) : m ∉ edges r := by
  rw [CutPair.cut_form] at h
  split at h
  · rename_i x y l k
    have t : l = r := congrArg Prod.fst (Option.some.inj h)
    rw [← t]
    intro q
    obtain ⟨v,u,p⟩ := active_iff.mp q
    rw [List.partition_eq_filter_filter] at k
    rw [← (Prod.mk.inj k).2] at u
    simpa [p] using (List.mem_filter.mp u).2
  contradiction

def ofCut (h : cut w m = some (r,a,b,c,d))
    (ha : a ∈ edges r) (hb : b ∈ edges r) (hc : c ∈ edges r) (hd : d ∈ edges r) :
    Exterior := ⟨r,m,a,b,c,d,fresh_of_cut h,ha,hb,hc,hd⟩

variable (E : Exterior)

def IsCut (w : Web) := cut w E.mark = some (E.rest,E.a,E.b,E.c,E.d)

def webs (w : Web) : Array Web := #[w,E.corner 1,E.corner 2,E.corner 3]

def labelsAtCut := #[E.a,E.b,E.c,E.d]

theorem same (h : E.IsCut w) (j : Fin 4) :
    SameKeys (E.webs w)[j.val]! (E.corner j) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · exact CutPair.same_keys h
  · exact SameKeys.refl _
  · exact SameKeys.refl _
  · exact SameKeys.refl _

def identifyCut (h : E.IsCut w) (j : Fin 4) :
    Exhaust.Coloring (E.webs w)[j.val]! ≃ {x : E.X // Fits (E.read x) j} :=
  (E.same h j).equiv.trans (E.identify j)

theorem identifyCut_ink (h : E.IsCut w) (j : Fin 4)
    (C : Exhaust.Coloring (E.webs w)[j.val]!) (e : ℕ) (p : e ∈ edges E.rest) :
    ink (E.identifyCut h j C).val e = ink C (E.expand j e) :=
  (E.identify_ink j _ e p).trans ((E.same h j).equiv_ink C _ (E.in_corner j e p))

theorem identifyCut_read (h : E.IsCut w) (j : Fin 4)
    (C : Exhaust.Coloring (E.webs w)[j.val]!) :
    E.read (E.identifyCut h j C).val = E.ports (ink C ∘ E.expand j) := by
  rw [read,ports,ports]
  rw [E.identifyCut_ink h j C _ E.ha,E.identifyCut_ink h j C _ E.hb,
    E.identifyCut_ink h j C _ E.hc,E.identifyCut_ink h j C _ E.hd]
  rfl

theorem corners_eq (h : E.IsCut w) (size : ∀ e ∈ edges E.rest, e < 46) :
    corners w E.mark = some (E.webs w,E.labelsAtCut) := by
  unfold IsCut at h
  rw [corners,h]
  simp only [Option.bind_eq_bind,Option.bind]
  rw [splice_eq E.ha E.hb E.hc E.hd size,splice_eq E.ha E.hd E.hb E.hc size]
  rfl

variable {ws : Array Web} {ps : Array ℕ}

theorem same_corners (h : E.IsCut w) (size : ∀ e ∈ edges E.rest, e < 46)
    (t : corners w E.mark = some (ws,ps)) (j : Fin 4) :
    SameKeys ws[j.val]! (E.corner j) := by
  have q := (Prod.mk.inj (Option.some.inj (t.symm.trans (E.corners_eq h size)))).1
  rw [q]
  exact E.same h j

def identifyCorners (h : E.IsCut w) (size : ∀ e ∈ edges E.rest, e < 46)
    (t : corners w E.mark = some (ws,ps)) (j : Fin 4) :
    Exhaust.Coloring ws[j.val]! ≃ {x : E.X // Fits (E.read x) j} :=
  (E.same_corners h size t j).equiv.trans (E.identify j)

theorem identifyCorners_ink (h : E.IsCut w) (size : ∀ e ∈ edges E.rest, e < 46)
    (t : corners w E.mark = some (ws,ps)) (j : Fin 4)
    (C : Exhaust.Coloring ws[j.val]!) (e : ℕ) (p : e ∈ edges E.rest) :
    ink (E.identifyCorners h size t j C).val e = ink C (E.expand j e) :=
  (E.identify_ink j _ e p).trans
    ((E.same_corners h size t j).equiv_ink C _ (E.in_corner j e p))

end Exterior

end
end JFlat.Disk.Transfer
