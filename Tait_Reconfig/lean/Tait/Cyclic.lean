import Tait.Core

namespace Tait.Cyclic

abbrev Dart (V : Type) := V × Port
abbrev Edge (V : Type) := Dart V × Dart V

def crosses (a b : Bool) : Nat := (a != b).toNat
def cut (es : List (Edge V)) (s : V → Bool) :=
  (es.map fun e => crosses (s e.1.1) (s e.2.1)).sum
def threeCuts (es : List (Edge V)) :=
  ∀ s : V → Bool, (∃ x y, s x ≠ s y) → 3 ≤ cut es s

def next (i : Port) : Port := ⟨(i.val+1)%3,Nat.mod_lt _ (by decide)⟩
def prev (i : Port) : Port := ⟨(i.val+2)%3,Nat.mod_lt _ (by decide)⟩
def ports : List Port := [0,1,2]

/-- A finite cubic port graph. These conditions say each port occurs once in the
undirected edge list and excludes loops. Multiplicity of different edges is allowed. -/
structure Net (V : Type) where
  vs : List V
  complete : ∀ v, v ∈ vs
  nodup : vs.Nodup
  es : List (Edge V)
  once : (es.flatMap fun e => [e.1,e.2]).Perm (vs.flatMap fun v => ports.map (v,·))
  loopless : ∀ e ∈ es, e.1.1 ≠ e.2.1

def oldEdge (e : Edge V) : Edge (Dart V) := ((e.1,0),(e.2,0))
def rim (v : V) (i : Port) : Edge (Dart V) := (((v,i),1),((v,next i),2))
def truncEdges (g : Net V) := g.es.map oldEdge ++ g.vs.flatMap (fun v => ports.map (rim v))

private theorem permAppend {a b c d : List α} (h : a.Perm b) (j : c.Perm d) :
    (a++c).Perm (b++d) := h.append j

private theorem mix (a b c d : List α) : (a++b++(c++d)).Perm (a++c++(b++d)) := by
  simpa [List.append_assoc] using (List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d |>.append_left a

private theorem weave (xs : List α) (a b : α → List β) :
    ((xs.flatMap a)++(xs.flatMap b)).Perm (xs.flatMap (fun v => a v ++ b v)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (mix _ _ _ _).trans ((List.Perm.refl _).append ih)

private theorem product_nodup (vs : List V) (h : vs.Nodup) :
    (vs.flatMap (fun v => ports.map (v,·))).Nodup := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hr := List.nodup_cons.mp h
    simp [List.flatMap_cons,ports,List.nodup_cons]
    exact ⟨hr.1,ih hr.2⟩

def truncated (g : Net V) : Net (Dart V) where
  vs := g.vs.flatMap (fun v => ports.map (v,·))
  complete := by
    rintro ⟨v,i⟩
    apply List.mem_flatMap.mpr
    exact ⟨v,g.complete v,List.mem_map.mpr ⟨i,(by decide : ∀ j, j ∈ ports) i,rfl⟩⟩
  nodup := product_nodup g.vs g.nodup
  es := truncEdges g
  once := by
    let external := fun v : V => ports.map (fun i => ((v,i), (0:Port)))
    let interior := fun v : V => (ports.map (rim v)).flatMap (fun e => [e.1,e.2])
    have ext : ((g.es.map oldEdge).flatMap (fun e => [e.1,e.2])).Perm (g.vs.flatMap external) := by
      have h := g.once.map (fun d => (d,(0:Port)))
      simpa [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,external,oldEdge] using h
    have localPerm (v : V) : (external v ++ interior v).Perm
        ((ports.map (v,·)).flatMap (fun d => ports.map (d,·))) := by
      -- The nine ports at a truncated triangle occur in a fixed permutation.
      let lhs : List (Port × Port) := [(0,0),(1,0),(2,0),(0,1),(1,2),(1,1),(2,2),(2,1),(0,2)]
      let rhs : List (Port × Port) := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
      have perm : lhs.Perm rhs := by decide
      exact perm.map (fun (i,j) => ((v,i),j))
    change ((truncEdges g).flatMap (fun e => [e.1,e.2])).Perm _
    rw [truncEdges,List.flatMap_append,List.flatMap_assoc,List.flatMap_assoc]
    have pointwise (vs : List V) : (vs.flatMap (fun v => external v ++ interior v)).Perm
        (vs.flatMap (fun v => (ports.map (v,·)).flatMap (fun d => ports.map (d,·)))) := by
      induction vs with
      | nil => exact .nil
      | cons v vs ih => exact (localPerm v).append ih
    exact (ext.append (List.Perm.refl _)).trans ((weave _ external interior).trans (pointwise _))
  loopless := by
    intro e he
    simp only [truncEdges,List.mem_append,List.mem_map,List.mem_flatMap] at he
    rcases he with ⟨a,ha,rfl⟩ | ⟨v,_,i,_,rfl⟩
    · intro h; exact g.loopless a ha (congrArg Prod.fst h)
    · intro h
      have hn : ∀ i : Port, i ≠ next i := by decide
      exact hn i (congrArg Prod.snd h)

end Tait.Cyclic
