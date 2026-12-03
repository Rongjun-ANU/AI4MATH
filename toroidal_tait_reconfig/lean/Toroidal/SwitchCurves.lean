import Toroidal.CellularTait

namespace Toroidal.Cellular.Rotation
open Dir
variable {V E : Type*} [Fintype V] [Fintype E] (M : Rotation V E)

/-- Cycles using disjoint vertex sets have intersection zero. -/
theorem disjoint_zero (x y : M.cycles)
    (apart : ∀ v, M.slots x v = 0 ∨ M.slots y v = 0) : M.form x y = 0 := by
  have edges (e : E) : x.1 e * y.1 e = 0 := by
    obtain ⟨⟨v,i⟩,h⟩ := M.incidence.surjective (e,false)
    have he : M.edge (v,i)=e := congrArg Prod.fst h
    rcases apart v with k|k
    · have z := congrFun k i
      change x.1 (M.edge (v,i))=0 at z
      rw [he] at z
      rw [z,zero_mul]
    · have z := congrFun k i
      change y.1 (M.edge (v,i))=0 at z
      rw [he] at z
      rw [z,mul_zero]
  have corners (v : V) : corner (M.slots x v) (M.slots y v)=0 := by
    rcases apart v with k|k <;> simp [k,corner]
  simp [form,edges,corners]

namespace Tait
variable {M} (c g : Tait M)

/-- Select the edges of the two-color cycle whose endpoints lie in the selected components. -/
def selectedEdge (inside : V → Bool) (e : E) : F₂ :=
  if c.color e=up then 0 else if inside (M.incidence.symm (e,false)).1 then 1 else 0

private theorem selected_slot (inside : V → Bool) (sw : c.switchOn g flat left inside) (v : V) (d : Dir) :
    M.slots (c.selectedEdge inside) v d =
      if inside v then (c.bicolored up).1 (M.edge (v,d)) else 0 := by
  let e := M.edge (v,d)
  let s := (M.incidence (v,d)).2
  have h : M.incidence.symm (e,s) = (v,d) := M.incidence.symm_apply_apply _
  by_cases col : c.color e=up
  · change (if c.color e=up then _ else _) = if inside v then (if c.color e=up then 0 else 1) else 0
    simp [col]
  · have choice : c.color e=flat ∨ c.color e=left := by cases he : c.color e <;> simp_all
    have same : inside (M.incidence.symm (e,false)).1=inside v := by
      rcases Bool.dichotomy s with hs|hs
      · simpa [hs] using congrArg (fun z : V×Dir => inside z.1) h
      · have a := sw.2 e false choice
        simpa [hs] using a.trans (by simpa [hs] using congrArg (fun z : V×Dir => inside z.1) h)
    change (if c.color e=up then 0 else if inside (M.incidence.symm (e,false)).1 then 1 else 0) =
        if inside v then (if c.color e=up then 0 else 1) else 0
    simp [col,same]

def selectedCycle (inside : V → Bool) (sw : c.switchOn g flat left inside) : M.cycles :=
  ⟨c.selectedEdge inside, by
    intro v
    have h (d : Dir) := c.selected_slot g inside sw v d
    by_cases hv : inside v
    · have eq : M.slots (c.selectedEdge inside) v=M.slots (c.bicolored up) v := funext fun d => by
        simpa [hv,slots] using h d
      rw [eq]
      exact (c.bicolored up).property v
    · have eq : M.slots (c.selectedEdge inside) v=0 := funext fun d => by simpa [hv] using h d
      simp [eq,closed]⟩

private theorem switch_frames : ∀ (p : Equiv.Perm Dir) (i d : Dir) (s : Bool), d≠up →
    (if (if s then Equiv.swap flat left (p i) else p i) = d then (0:F₂) else 1) =
      (if p i = d then 0 else 1) + (if s then (if p i=up then 0 else 1) else 0) := by decide

/-- Each of the two altered cycles changes by exactly the switched component. -/
theorem switch_chain (inside : V → Bool) (sw : c.switchOn g flat left inside) (d : Dir) (hd : d≠up) :
    g.bicolored d = c.bicolored d + c.selectedCycle g inside sw := by
  ext e
  obtain ⟨⟨v,i⟩,he⟩ := M.incidence.surjective (e,false)
  have h : M.edge (v,i)=e := congrArg Prod.fst he
  have selected := c.selected_slot g inside sw v i
  change c.selectedEdge inside (M.edge (v,i)) = _ at selected
  change (if g.color e = d then (0:F₂) else 1) =
    (if c.color e=d then 0 else 1) + c.selectedEdge inside e
  rw [←h,selected]
  change (if g.color (M.edge (v,i)) = d then (0:F₂) else 1) =
    (if c.color (M.edge (v,i))=d then 0 else 1) +
    (if inside v then (if c.color (M.edge (v,i))=up then 0 else 1) else 0)
  rw [c.agrees,g.agrees,sw.1]
  cases hv : inside v <;> simpa [hv] using switch_frames (c.frame v) i d (inside v) hd

/-- The orthogonality in the printed proof follows from disjoint vertex supports. -/
theorem component_orthogonal (inside : V → Bool) (sw : c.switchOn g flat left inside) :
    M.form (c.bicolored up) (c.selectedCycle g inside sw)=0 := by
  let k := c.selectedCycle g inside sw
  have apart (v : V) : M.slots (c.bicolored up-k) v=0 ∨ M.slots k v=0 := by
    have h (d : Dir) := c.selected_slot g inside sw v d
    by_cases hv : inside v
    · left; funext d
      change (c.bicolored up).1 (M.edge (v,d))-M.slots (c.selectedEdge inside) v d=0
      simp [h,hv]
    · right; funext d
      change M.slots (c.selectedEdge inside) v d=0
      simp [h,hv]
  have orth := M.disjoint_zero (c.bicolored up-k) k apart
  have sum := M.add_left (c.bicolored up-k) k k
  rw [sub_add_cancel,orth,M.alternating,zero_add] at sum
  exact sum

/-- The disjoint-curve Kempe proof in manuscript line 116, for switches of flat and left. -/
theorem kempe_by_curves (inside : V → Bool) (sw : c.switchOn g flat left inside) :
    g.parity=c.parity := by
  change M.form (g.bicolored left) (g.bicolored flat)=M.form (c.bicolored left) (c.bicolored flat)
  rw [c.switch_chain g inside sw left (by decide),c.switch_chain g inside sw flat (by decide)]
  apply M.cyclePairing.switch_invariant
  change M.form (c.bicolored left+c.bicolored flat) (c.selectedCycle g inside sw)=0
  rw [c.three_cycles]
  exact c.component_orthogonal g inside sw

end Tait
end Toroidal.Cellular.Rotation
