/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialCheck
import JFlat.SpatialFacets

/-! Interpret the checked links on the polygonal carrier, including
the vertices introduced inside the original panels. The singular
vertices of this subdivision are precisely the ones deleted with the
closed triple lines. -/
namespace JFlat.Disk.Spherical.Radial.VertexLink
open Germ
variable {d : Grid} {n i : ℕ} {v : Pair} {b e : Block} {l : List Wedge}

theorem classify {ps : List Nat} {g : Germ.Graph} {k : Link}
    (ok : Germ.proper g) (test : Germ.scan ps g = some k) : Germ.Model g k := by
  have good : Germ.proper g ∨ ∃ x, g = [(x,x)] := .inl ok
  clear ok
  induction ps generalizing g with
  | nil =>
    rcases good with h | ⟨x,rfl⟩
    · exact Germ.root h test
    · simp only [Germ.scan,List.forIn_nil,pure_bind,beq_self_eq_true,↓reduceIte] at test
      exact (Option.some.inj test) ▸ Germ.loop x
  | cons p ps ih =>
    rcases good with h | ⟨x,rfl⟩
    · rw [Germ.step p ps g h] at test
      cases r : contract p g with
      | none => rw [r] at test; contradiction
      | some a =>
        rw [r] at test
        have m := pulled p h r
        obtain ⟨u,b,j⟩ := ih test m.1
        exact ⟨u,b,m.2 j⟩
    · rw [Germ.scan,List.forIn_cons] at test
      simp only [beq_self_eq_true,↓reduceIte,pure_bind] at test
      exact (Option.some.inj test) ▸ Germ.loop x

theorem sub_keys {a b : List ℕ} (h : a ∈ subs b) : a ⊆ b := by
  induction b generalizing a with
  | nil => simp [subs] at h; simp [h]
  | cons x b ih =>
    rw [subs,List.mem_append,List.mem_map] at h
    rcases h with u|⟨t,ht,rfl⟩
    · exact fun i hi => List.mem_cons_of_mem _ (ih u hi)
    · exact List.cons_subset_cons _ (ih ht)

theorem in_face (eSide : e ∈ b.sides) (hv : v ∈ corners e) : v ∈ corners b := by
  have f := (List.mem_filter.mp (List.mem_eraseDups.mp eSide)).1
  obtain ⟨ks,q,g⟩ := List.mem_flatMap.mp f
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  obtain ⟨x,hx,r⟩ := List.mem_flatMap.mp hv
  rcases g with rfl|rfl|rfl <;>
    exact List.mem_flatMap.mpr ⟨x,sub_keys q hx,by simp at r ⊢; tauto⟩

theorem all_sides :
    e ∈ directions (atVertex d v) ↔
    ∃ i ∈ d.graph.nodes, e ∈ (d.cell i).sides ∧ v ∈ corners e := by
  simp only [directions,List.mem_eraseDups,List.mem_flatMap]
  constructor
  · rintro ⟨⟨i,l⟩,h,g⟩
    obtain ⟨hi,_,rfl⟩ := exact_flags.mp h
    obtain ⟨u,t⟩ := List.mem_filter.mp g
    exact ⟨i,hi,u,List.contains_iff_mem.mp t⟩
  · rintro ⟨i,hi,s,t⟩
    exact ⟨(i,incident (d.cell i) v),exact_flags.mpr ⟨hi,in_face s t,rfl⟩,
      List.mem_filter.mpr ⟨s,List.contains_iff_mem.mpr t⟩⟩

theorem incident_iff {j : ℕ} (two : ∀ p ∈ l, p.2.length = 2) :
    j ∈ ends (diagram l) ↔ ∃ e ∈ directions l, (directions l).idxOf e = j := by
  simp only [ends,diagram,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨_,⟨p,h,rfl⟩,v⟩
    have a := two p h
    rcases v with rfl|rfl
    · exact ⟨p.2[0]!,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨p,h,by
        rw [getElem!_pos p.2 0 (by omega)]
        exact List.getElem_mem _⟩),rfl⟩
    · exact ⟨p.2[1]!,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨p,h,by
        rw [getElem!_pos p.2 1 (by omega)]
        exact List.getElem_mem _⟩),rfl⟩
  · rintro ⟨e,he,rfl⟩
    obtain ⟨p,h,hp⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp he)
    refine ⟨_,⟨p,h,rfl⟩,?_⟩
    have size := two p h
    obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp hp
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact .inl (by rw [getElem!_pos p.2 0 lt])
    · exact .inr (by rw [getElem!_pos p.2 1 lt])

def Arm (d : Grid) (n : ℕ) (l : List Wedge) (e : Block) :=
  (d.index e).length = endpoint (diagram l) ((directions l).idxOf e) ∧
  (if e.lo = n then (d.index e).length = 1 else
    (d.index e).length = 2 ∨ (d.index e).length = 3)

theorem singular_iff (two : ∀ p ∈ atVertex d v, p.2.length = 2)
    (ar : ∀ e ∈ directions (atVertex d v), Arm d n (atVertex d v) e) :
    Hits d v ↔ 0 < branch (diagram (atVertex d v)) := by
  rw [branch,List.length_pos_iff_exists_mem]
  simp only [List.mem_filter,List.mem_eraseDups,incident_iff two,beq_iff_eq]
  constructor
  · rintro ⟨i,hi,e,s,t,k⟩
    have he := all_sides.mpr ⟨i,hi,s,t⟩
    exact ⟨_,⟨_,he,rfl⟩,(ar e he).1.symm.trans k⟩
  · rintro ⟨_,⟨e,he,rfl⟩,k⟩
    obtain ⟨i,hi,s,t⟩ := all_sides.mp he
    exact ⟨i,hi,e,s,t,(ar e he).1.trans k⟩

structure Local (d : Grid) (n : ℕ) (v : Pair) : Prop where
  two : ∀ p ∈ atVertex d v, p.2.length = 2
  proper : Germ.proper (diagram (atVertex d v))
  sides : ∀ e ∈ directions (atVertex d v), Arm d n (atVertex d v) e
  top : v.2 = n → rim (diagram (atVertex d v)) = true
  inner : v.2 ≠ n → ∃ k, Germ.Model (diagram (atVertex d v)) k ∧
    branch (diagram (atVertex d v)) = kind k ∧ (Hits d v ↔ k ≠ Link.regular)

theorem local_of_check (h : inspect d n v (atVertex d v) = true) : Local d n v := by
  simp only [inspect,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨two,p⟩,ar⟩,link⟩ := h
  have m : ∀ e ∈ directions (atVertex d v), Arm d n (atVertex d v) e := by
    intro e he
    have u := ar e he
    by_cases eq : e.lo = n <;> simpa [Arm,eq] using u
  refine ⟨two,p,m,fun eq => by simpa [eq] using link,?_⟩
  intro ne
  simp only [ne,↓reduceIte] at link
  split at link
  · rename_i k g
    have value := eq_of_beq link
    refine ⟨k,classify p g,value,?_⟩
    rw [singular_iff two m,value]
    cases k <;> decide
  · contradiction

theorem marked_local {w : Web} {b : Bool} {p : Path} (hw : (w,b) ∈ marked)
    (hp : p ∈ paths w b) (A : Atlas w p)
    (hi : i ∈ A.grid.graph.nodes) (hv : v ∈ corners (A.grid.cell i)) :
    Local A.grid (A.globe.floors.length + 1) v :=
  local_of_check (lookup (marked_stars hw hp A) hi hv)

end JFlat.Disk.Spherical.Radial.VertexLink
