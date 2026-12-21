/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.CellRecords

/-! For each slice find a disk complementary to the complete horizontal
patch. This permits a different point at infinity on each sphere.
The two wings of a zip are taken together. -/
namespace JFlat.Disk.Spherical

def assemble (m : Mesh) : Nat → List DiskTree → Option DiskTree
  | 0,_ => none
  | _+1,[t] => some t
  | k+1,ts => do
    for (a,i) in ts.zipIdx do
      for (b,j) in ts.zipIdx do
        if i ≥ j || !a.rim.any (fun x => b.rim.contains (m.rev x)) then continue
        let some g := m.merge a.rim b.rim | continue
        return ← assemble m k (.node g a b :: (ts.eraseIdx j).eraseIdx i)
    none

structure Split where
  patch : DiskTree
  rest : DiskTree
  pole : Ring
deriving Inhabited

def Split.valid (m : Mesh) (l : Floor) (x : Split) : Bool :=
  x.patch.check m && x.rest.check m &&
    (x.patch.leaves.Perm (l.panels.flatMap DiskTree.leaves) : Bool) &&
    sameRing x.patch.rim (m.back x.rest.rim) &&
    ((x.patch.leaves ++ x.rest.leaves).Perm m.rims : Bool) &&
    x.rest.leaves.contains x.pole && !x.patch.leaves.contains x.pole

def adapt (m : Mesh) (l : Floor) : Option Split := do
  let a ← assemble m l.panels.length l.panels
  let rs := m.rims.filter (fun r => !a.leaves.contains r)
  let r::_ := rs | none
  let b ← assemble m rs.length (rs.map DiskTree.leaf)
  return ⟨a,b,r⟩

def covered (m : Mesh) (l : Floor) :=
  match adapt m l with
  | none => false
  | some x => x.valid m l

def charted (w : Web) (p : Path) : Bool :=
  match render w p with
  | some g => g.floors.all (covered g.net)
  | none => false

def allCharts : Bool :=
  marked.all (fun z => (paths z.1 z.2).all (charted z.1)) &&
  extra.all (fun z => z.2.all (charted z.1))

structure Chart (m : Mesh) (l : Floor) where
  split : Split
  built : adapt m l = some split
  inner : split.patch.check m = true
  outer : split.rest.check m = true
  covers : split.patch.leaves.Perm (l.panels.flatMap DiskTree.leaves)
  reverse : sameRing split.patch.rim (m.back split.rest.rim) = true
  whole : (split.patch.leaves ++ split.rest.leaves).Perm m.rims
  pole : split.pole ∈ split.rest.leaves
  clear : split.pole ∉ split.patch.leaves

theorem chart_of_check {m : Mesh} {l : Floor} (v : covered m l = true) :
    Nonempty (Chart m l) := by
  unfold covered at v
  cases a : adapt m l with
  | none => rw [a] at v; contradiction
  | some x =>
    rw [a] at v
    change x.valid m l = true at v
    simp only [Split.valid,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,
      Bool.not_eq_true',Bool.eq_false_iff] at v
    obtain ⟨⟨⟨⟨⟨⟨c,d⟩,e⟩,r⟩,t⟩,u⟩,n⟩ := v
    exact ⟨⟨x,a,c,d,e,r,t,u,fun h => n (List.contains_iff_mem.mpr h)⟩⟩

/-- A panel through the previous pole forces a change of chart.
Use the interior of the returned complementary polygon. -/
theorem Chart.relocate {m : Mesh} {l : Floor} (x : Chart m l) {r : Ring}
    (h : r ∈ l.panels.flatMap DiskTree.leaves) :
    x.split.pole ≠ r ∧ x.split.pole ∈ m.rims ∧
      x.split.pole ∉ l.panels.flatMap DiskTree.leaves :=
  ⟨fun e => x.clear (e.symm ▸ x.covers.mem_iff.mpr h),
   x.whole.mem_iff.mp (List.mem_append_right _ x.pole),
   fun a => x.clear (x.covers.mem_iff.mpr a)⟩

end JFlat.Disk.Spherical
