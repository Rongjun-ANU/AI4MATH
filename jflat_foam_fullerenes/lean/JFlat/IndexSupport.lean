/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.BlockFaces

/-! A three-page row of the index is an edge of an actual polygon.
The reverse implication reads each such edge back from the hash table. -/
namespace JFlat.Disk.Spherical.Radial
namespace Grid

def addSides (i : Nat) (xs : List Block) (initial : Index) : Index := Id.run do
  let mut idx := initial
  for s in xs do idx := idx.insert s (i :: idx.getD s [])
  return idx

def collectLines (rows : List ((Block × Nat) × Nat)) (initial : Index) (start : Array Nat) :
    Index := Id.run do
  let mut idx := initial
  let mut pick := start
  for ((b,e),i) in rows do
    pick := pick.set! e i
    idx := idx.insert b (i :: idx.getD b [])
    for s in b.sides do idx := idx.insert s (i :: idx.getD s [])
  return idx

variable {u : Block} {xs : List Block} {idx : Index} {i : Nat}

theorem sides_source (h : u ∈ addSides i xs idx) : u ∈ idx ∨ u ∈ xs := by
  induction xs generalizing idx with
  | nil => exact Or.inl h
  | cons b xs ih =>
    have step : addSides i (b::xs) idx = addSides i xs (idx.insert b (i :: idx.getD b [])) := by
      simp only [addSides,List.forIn_cons]
      rfl
    rw [step] at h
    rcases ih h with m|m
    · rcases Std.HashMap.mem_insert.mp m with e|k
      · exact Or.inr (List.mem_cons.mpr (Or.inl (eq_of_beq e).symm))
      · exact Or.inl k
    · exact Or.inr (List.mem_cons_of_mem _ m)

theorem line_source (rows : List ((Block × Nat) × Nat)) (pick : Array Nat)
    (h : u ∈ collectLines rows idx pick) : u ∈ idx ∨
      ∃ z ∈ rows, u = z.1.1 ∨ u ∈ z.1.1.sides := by
  induction rows generalizing idx pick with
  | nil => exact Or.inl h
  | cons x rows ih =>
    obtain ⟨⟨b,e⟩,j⟩ := x
    have step : collectLines (((b,e),j)::rows) idx pick =
        collectLines rows (addSides j b.sides (idx.insert b (j :: idx.getD b [])))
          (pick.set! e j) := by
      simp only [collectLines,addSides,List.forIn_cons]
      rfl
    rw [step] at h
    rcases ih _ h with m|⟨z,hz,k⟩
    · rcases sides_source m with g|g
      · rcases Std.HashMap.mem_insert.mp g with a|a
        · exact Or.inr ⟨_,List.mem_cons_self,Or.inl (eq_of_beq a).symm⟩
        · exact Or.inl a
      · exact Or.inr ⟨_,List.mem_cons_self,Or.inr g⟩
    · exact Or.inr ⟨z,List.mem_cons_of_mem _ hz,k⟩

theorem collected (g : Globe) :
    (build g).lines = collectLines (pieces g).toList.zipIdx {}
      (Array.replicate (64*(g.floors.length+1)) (pieces g).size) := by
  simp only [build,← Array.forIn_toList (xs:=(pieces g).zipIdx),Array.toList_zipIdx,collectLines]
  rfl

theorem source {g : Globe} (m : u ∈ (build g).lines) :
    ∃ i : (build g).graph.Site,
      u = (build g).cell i.val ∨ u ∈ ((build g).cell i.val).sides := by
  rw [collected] at m
  rcases line_source _ _ m with h|⟨⟨⟨b,e⟩,j⟩,hj,k⟩
  · simp at h
  obtain ⟨lt,eq⟩ := List.mem_zipIdx' hj
  have bound : j < (pieces g).size := by simpa using lt
  let i : (build g).graph.Site := ⟨j,List.mem_range.mpr bound⟩
  have val : (build g).cell i.val = b := by
    change ((pieces g)[j]!).1 = b
    rw [getElem!_pos (pieces g) j bound]
    have he : (b,e) = (pieces g)[j] := by simpa using eq
    rw [← he]
  exact ⟨i,by rw [val]; exact k⟩

def Triple (d : Grid) (e : Block) : Prop :=
  (∃ i : d.graph.Site, e ∈ (d.cell i.val).sides) ∧ (d.index e).length = 3

def ownersAt (d : Grid) (e : Block) := ((d.index e).map d.owner).mergeSort (· ≤ ·)

variable {ts : Web} {s : Soup} {g : Globe} {d : Grid}

theorem read_line {l : List Nat} (k : (u,l) ∈ d.lines.toList) : d.index u = l := by
  have t := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp k
  rw [index,Std.HashMap.getD_eq_getD_getElem?,t]
  rfl

theorem seam_of_triple (h : d.Triple u) : d.ownersAt u ∈ d.seams := by
  have m : d.lines[u]? = some (d.index u) := by
    have len := h.2
    unfold index at *
    rw [Std.HashMap.getD_eq_getD_getElem?] at *
    cases r : d.lines[u]? with
    | none => simp [r] at len
    | some l => rfl
  refine List.mem_filterMap.mpr ⟨(u,d.index u),
    Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr m,?_⟩
  simp only [h.2,beq_self_eq_true,↓reduceIte,ownersAt]

theorem triple_of_seam (ok : Sound (build g) ts s) {l : List Nat}
    (h : l ∈ (build g).seams) : ∃ e, (build g).Triple e ∧ (build g).ownersAt e = l := by
  obtain ⟨⟨e,t⟩,mem,h⟩ := List.mem_filterMap.mp h
  have r := read_line (d:=build g) mem
  have m : e ∈ (build g).lines := Std.HashMap.mem_iff_isSome_getElem?.mpr (by
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem]; rfl)
  dsimp only at h
  split at h
  · rename_i tri
    have len : ((build g).index e).length = 3 := by rw [r]; exact eq_of_beq tri
    refine ⟨e,⟨?_,len⟩,by rw [ownersAt,r]; exact Option.some.inj h⟩
    obtain ⟨i,eq|side⟩ := source m
    · rw [eq,ok.tags i.val i.property] at len
      simp at len
    · exact ⟨i,side⟩
  · contradiction

end Grid
end JFlat.Disk.Spherical.Radial
