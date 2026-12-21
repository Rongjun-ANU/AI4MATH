/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortWebCut

/-! The list compared by the transfer code is a complete key for the
exterior coloring. Distinct ports are required here by the particular
two-minimum formula used by the code. -/
namespace JFlat.Disk.Transfer
noncomputable section

theorem weld_disjoint {a b c d : ℕ} (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) :
    weld a b c d a = min a b ∧ weld a b c d b = min a b ∧
    weld a b c d c = min c d ∧ weld a b c d d = min c d := by
  have i : min a b ≠ c := by omega
  have j : min a b ≠ d := by omega
  simp [weld,fuse,ac.symm,ad.symm,bc.symm,bd.symm,i,j]

theorem weld_other {a b c d e : ℕ} (ha : e ≠ a) (hb : e ≠ b) (hc : e ≠ c) (hd : e ≠ d) :
    weld a b c d e = e := by
  have i : e ≠ fuse a b c := by unfold fuse; split <;> omega
  have j : e ≠ fuse a b d := by unfold fuse; split <;> omega
  have k : fuse a b e = e := by simp [fuse,ha,hb]
  rw [weld,Function.comp_apply,k,fuse,ite_eq_right (not_or.mpr ⟨i,j⟩)]

namespace Exterior

variable (E : Exterior) {w : Web}

def legs : List ℕ := E.labelsAtCut.toList

def outer (w : Web) := (edges w).filter fun e => e != E.mark && !E.legs.contains e

def listed (w : Web) (j : Fin 4) (f : ℕ → ℕ) :=
  (portsAt E.legs j.val ++ E.outer w).map f

def exteriorKey (w : Web) (x : E.X) :=
  (E.legs ++ E.outer w).map fun e => (ink x e).val

theorem old_edges (h : E.IsCut w) (e : ℕ) :
    e ∈ edges w ↔ e ∈ edges E.rest ∨ e = E.mark := by
  have t : CutPair.Split (joinPair E.rest E.mark E.a E.b E.c E.d)
      E.rest (E.mark,E.a,E.b) (E.mark,E.c,E.d) := by intro v; simp [joinPair]
  rw [(CutPair.same_keys h).edge,t.edges_iff]
  have a := E.ha
  have b := E.hb
  have c := E.hc
  have d := E.hd
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false]
  grind

theorem outer_iff (h : E.IsCut w) (e : ℕ) :
    e ∈ E.outer w ↔ e ∈ edges E.rest ∧ e ∉ E.legs := by
  simp [outer,E.old_edges h]
  have a := E.fresh
  grind

theorem listed_iff (h : E.IsCut w) (e : ℕ) :
    e ∈ E.legs ++ E.outer w ↔ e ∈ edges E.rest := by
  rw [List.mem_append,E.outer_iff h]
  have t : e ∈ E.legs → e ∈ edges E.rest := by
    simp [legs,labelsAtCut]
    rintro (rfl|rfl|rfl|rfl)
    · exact E.ha
    · exact E.hb
    · exact E.hc
    · exact E.hd
  tauto

theorem exteriorKey_injective (h : E.IsCut w) : Function.Injective (E.exteriorKey w) := by
  intro x y k
  apply ink_ext
  intro e m
  exact Fin.ext (List.map_inj_left.mp k e ((E.listed_iff h e).mpr m))

theorem first_four (w : Web) (x : E.X) :
    (E.exteriorKey w x).take 4 = (E.read x).colors := by
  simp [exteriorKey,legs,labelsAtCut,Ports.colors,read,ports]

theorem portsAt_eq (nodup : E.legs.Nodup) (j : Fin 4) :
    portsAt E.legs j.val = E.legs.map (E.expand j) := by
  simp [legs,labelsAtCut] at nodup
  rcases nodup with ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · obtain ⟨u,v,p,q⟩ := weld_disjoint ac ad bc bd
    simp [legs,labelsAtCut,portsAt,expand,u,v,p,q]
  · obtain ⟨u,v,p,q⟩ := weld_disjoint ab ac (Ne.symm bd) (Ne.symm cd)
    simp [legs,labelsAtCut,portsAt,expand,u,v,p,q]

theorem expand_outer (w : Web) (j : Fin 4) : (E.outer w).map (E.expand j) = E.outer w := by
  refine (List.map_congr_left (g:=id) ?_).trans (List.map_id ..)
  intro e m
  have n := (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).2
  simp [legs,labelsAtCut] at n
  obtain ⟨a,b,c,d⟩ := n
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · exact weld_other a b c d
  · exact weld_other a d b c

theorem listed_eq (h : E.IsCut w) (nodup : E.legs.Nodup) (j : Fin 4)
    (C : Exhaust.Coloring (E.webs w)[j.val]!) (f : ℕ → ℕ)
    (k : (edges (E.webs w)[j.val]!).map f = C.val) :
    E.listed w j f = E.exteriorKey w (E.identifyCut h j C).val := by
  have p : portsAt E.legs j.val ++ E.outer w = (E.legs ++ E.outer w).map (E.expand j) := by
    rw [List.map_append,E.portsAt_eq nodup,E.expand_outer]
  rw [listed,p,List.map_map,exteriorKey]
  apply List.map_congr_left
  intro e m
  have q := (E.listed_iff h e).mp m
  rw [E.identifyCut_ink h j C e q]
  exact (ink_eq C f k _ (((E.same h j).edge _).mpr (E.in_corner j e q))).symm

theorem match_iff (h : E.IsCut w) (nodup : E.legs.Nodup) (i j : Fin 4)
    (C : Exhaust.Coloring (E.webs w)[i.val]!) (D : Exhaust.Coloring (E.webs w)[j.val]!)
    (f g : ℕ → ℕ) (u : (edges (E.webs w)[i.val]!).map f = C.val)
    (v : (edges (E.webs w)[j.val]!).map g = D.val) :
    E.listed w i f = E.listed w j g ↔
      (E.identifyCut h i C).val = (E.identifyCut h j D).val := by
  rw [E.listed_eq h nodup i C f u,E.listed_eq h nodup j D g v]
  exact (E.exteriorKey_injective h).eq_iff

end Exterior

end
end JFlat.Disk.Transfer
