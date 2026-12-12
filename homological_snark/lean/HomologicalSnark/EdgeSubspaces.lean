import HomologicalSnark.BlanusaCoordinates

/-! Transport the Blanusa census to predicates on the actual 27 graph edges.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.BlanusaCensus
open BinarySubspaces

/-- A subspace in the factor span, described by its edge sets rather than a particular basis. -/
def EdgeAdmissible (G : Presentation 27) (d : Nat) (S : BitVec 27 → Prop) : Prop :=
  ∃ bs : List (BitVec 27), bs.length = d ∧ Independent bs ∧ (∀ b ∈ bs, FactorSpan G b) ∧
    (∀ z, S z ↔ z ∈ sums bs) ∧ ∀ z, S z → ¬ G.Forbidden z

def carrier (c : Chart) (s : Code) (z : BitVec 27) := ∃ v, has s v = true ∧ c.embed v = z

private theorem mapped_sums {c G} (h : Coordinates c G) (vs : List V) :
    sums (vs.map c.embed) = (sums vs).map c.embed := by
  induction vs with
  | nil =>
    have zero := h.additive 0 0
    simp at zero
    simp [sums,zero]
  | cons a vs ih =>
    simp [sums,ih,List.map_map,Function.comp_def,h.additive]

private theorem mapped_independent {c G} (h : Coordinates c G) (vs : List V) :
    Independent (vs.map c.embed) ↔ Independent vs := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    simp only [List.map_cons,Independent,mapped_sums h, List.mem_map,ih]
    exact and_congr_left' (not_congr ⟨fun ⟨_,hx,eq⟩ => h.injective eq ▸ hx,
      fun hx => ⟨a,hx,rfl⟩⟩)

private theorem lift_basis {c G} (h : Coordinates c G) {bs : List (BitVec 27)}
    (hb : ∀ b ∈ bs, FactorSpan G b) : ∃ vs : List V, vs.map c.embed = bs := by
  induction bs with
  | nil => exact ⟨[],rfl⟩
  | cons b bs ih =>
    obtain ⟨v,rfl⟩ := (h.span_eq b).mp (hb _ (by simp))
    obtain ⟨vs,rfl⟩ := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    exact ⟨v :: vs,rfl⟩

/-- Different characteristic masks specify different subspaces of graph edge sets. -/
theorem carrier_injective {c G} (h : Coordinates c G) {s t : Code}
    (eq : ∀ z, carrier c s z ↔ carrier c t z) : s = t := by
  have point (u : Code) (v : V) : carrier c u (c.embed v) ↔ has u v = true :=
    ⟨fun ⟨a,ha,e⟩ => h.injective e ▸ ha, fun hv => ⟨v,hv,rfl⟩⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let v : V := BitVec.ofFin ⟨i,hi⟩
  exact Bool.eq_iff_iff.mpr ((point s v).symm.trans ((eq _).trans (point t v)))

/-- The accepted coordinate masks give every admissible edge subspace and only those. -/
theorem edge_subspace_iff {c G} (h : Coordinates c G) (S : BitVec 27 → Prop) (d : Nat) :
    EdgeAdmissible G d S ↔
      ∃ s, IsSubspaceOfDim c.pool s d ∧ ∀ z, S z ↔ carrier c s z := by
  constructor
  · rintro ⟨bs,len,ind,hb,sp,ok⟩
    obtain ⟨vs,rfl⟩ := lift_basis h hb
    have span (z) : S z ↔ ∃ v ∈ sums vs, c.embed v = z := by
      rw [sp,mapped_sums h,List.mem_map]
    refine ⟨mask (sums vs),⟨vs,by simpa using len,(mapped_independent h _).mp ind,?_,rfl⟩,?_⟩
    · intro v hv
      exact (h.allowed v).mpr (ok _ ((span _).mpr ⟨v,hv,rfl⟩))
    · intro z
      simp only [carrier,has_mask,span]
  · rintro ⟨s,⟨vs,len,ind,ok,rfl⟩,sp⟩
    have span (z) : S z ↔ ∃ v ∈ sums vs, c.embed v = z := by
      simp only [sp,carrier,has_mask]
    refine ⟨vs.map c.embed,by simpa using len,(mapped_independent h _).mpr ind,?_,?_,?_⟩
    · intro b hb
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      exact (h.span_eq _).mpr ⟨v,rfl⟩
    · intro z; rw [mapped_sums h,List.mem_map,span]
    · intro z hz
      obtain ⟨v,hv,rfl⟩ := (span z).mp hz
      exact (h.allowed _).mp (ok v hv)

end HomologicalSnark.BlanusaCensus
