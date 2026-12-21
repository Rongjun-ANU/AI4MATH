/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnGerm
import JFlat.SewnBasis

/-! The deleted locus is exactly the union of closed triple lines,
    with one end at a boundary vertex, two incident directions at
    an ordinary interior seam and four at the tetrahedral site. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
open Rays Set

def tripleLines (S : List Cell) := (bars S).filter fun e => (atBar S e).length == 3
def incidentLines (L : List (Node × Node)) (p : Node) := L.filter fun e => p == e.1 || p == e.2

def arity (p : Node) : Spherical.Link → Nat
  | .regular => 0
  | .seam => if border p then 1 else 2
  | .tetra => 4

def branching (a : Input) (j : Nat) :=
  let S := scene a j
  let L := tripleLines S
  let z := centerNode a j
  (pool S).all fun p => (incidentLines L p).length == arity p (shape j z p)

noncomputable section
def singular (S : List Cell) : Set XYZ :=
  {x | ∃ e ∈ tripleLines S, ∃ t ∈ Icc (0:ℝ) 1, mix e.1.point e.2.point t = x}

variable {a : Input} {j : Nat} {x : XYZ} {p : Node} {e : Node × Node} {S L : List Cell}

theorem local_union (r : Incident S x L) :
    ∃ U : Set XYZ, IsOpen U ∧ x ∈ U ∧ U ∩ support S = U ∩ support L := by
  let T := S.filter fun A => !L.contains A
  refine ⟨(support T)ᶜ,(support_finite T).1.isClosed.isOpen_compl,?_,?_⟩
  · rintro ⟨A,m,h⟩
    obtain ⟨k,v⟩ := List.mem_filter.mp m
    have n := (r A).mpr ⟨k,h⟩
    simp [n] at v
  · ext y
    constructor
    · rintro ⟨u,A,m,h⟩
      refine ⟨u,A,?_,h⟩
      by_contra no
      exact u ⟨_,List.mem_filter.mpr ⟨m,by simpa using no⟩,h⟩
    · rintro ⟨u,A,m,h⟩
      exact ⟨u,A,((r A).mp m).1,h⟩

theorem ends_in_pool (he : e ∈ bars S) : e.1 ∈ pool S ∧ e.2 ∈ pool S := by
  obtain ⟨A,ha,p,q⟩ := bar_endpoints he
  exact ⟨List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,ha,p⟩),
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,ha,q⟩)⟩

variable (ok : test (scene a j) = true) (h : rails a j = true)
  (u : joined a j = true) (v : stars a j = true) (b : branching a j = true)

include b in
theorem arity_eq (hp : p ∈ pool (scene a j)) :
    (incidentLines (tripleLines (scene a j)) p).length =
      arity p (shape j (centerNode a j) p) :=
  eq_of_beq (List.all_eq_true.mp b p hp)

include ok h u v b in
theorem meets_triple (hp : p ∈ pool (scene a j)) :
    p.point ∉ regular a j (scene a j) ↔
      ∃ e ∈ tripleLines (scene a j), p = e.1 ∨ p = e.2 := by
  have k := (at_node ok h u v hp).2.2.2
  have pos : 0 < (incidentLines (tripleLines (scene a j)) p).length ↔
      ¬ shape j (centerNode a j) p = .regular := by
    rw [arity_eq b hp]
    cases shape j (centerNode a j) p <;> simp [arity]
    split <;> decide
  rw [k,← pos,List.length_pos_iff_exists_mem]
  simp [incidentLines]

include ok h u v b in
theorem regular_complement : regular a j (scene a j) =
    support (scene a j) \ singular (scene a j) := by
  ext x
  constructor
  · intro m
    refine ⟨m.1,?_⟩
    rintro ⟨e,he,t,⟨ht,lt⟩,rfl⟩
    have g := (List.mem_filter.mp he).1
    rcases ht.eq_or_lt with rfl|l
    · exact (meets_triple ok h u v b (ends_in_pool g).1).mpr ⟨_,he,Or.inl rfl⟩ (by simpa [mix] using m)
    rcases lt.eq_or_lt with rfl|r
    · exact (meets_triple ok h u v b (ends_in_pool g).2).mpr ⟨_,he,Or.inr rfl⟩ (by simpa [mix] using m)
    exact (at_edge ok h u v g ⟨_,l,r,rfl⟩).2.2.2.mp m (eq_of_beq (List.mem_filter.mp he).2)
  · rintro ⟨m,no⟩
    rcases strata m with ⟨p,hp,rfl⟩|⟨e,he,q⟩|⟨A,ha,q⟩
    · by_contra ne
      obtain ⟨e,he,rfl|rfl⟩ := (meets_triple ok h u v b hp).mp ne
      · exact no ⟨_,he,0,⟨le_rfl,zero_le_one⟩,by simp [mix]⟩
      · exact no ⟨_,he,1,⟨zero_le_one,le_rfl⟩,by simp [mix]⟩
    · apply (at_edge ok h u v he q).2.2.2.mpr
      intro eq
      obtain ⟨t,ht,lt,rfl⟩ := q
      exact no ⟨e,List.mem_filter.mpr ⟨he,beq_iff_eq.mpr eq⟩,t,⟨ht.le,lt.le⟩,rfl⟩
    · exact (at_interior ok v ha q).2

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
