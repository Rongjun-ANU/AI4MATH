import Toroidal.Cellular

namespace Toroidal.Cellular.Rotation
open Dir
variable {V E : Type*} [Fintype V] [Fintype E] {M : Rotation V E}

/-- The permutation at each vertex reads the edge colors in positive cyclic order. -/
structure Tait (M : Rotation V E) where
  color : E → Dir
  frame : V → Equiv.Perm Dir
  agrees : ∀ v d, color (M.edge (v,d)) = frame v d

namespace Tait

private def keep (excluded x : Dir) : F₂ := if x=excluded then 0 else 1
private theorem colored_closed : ∀ (p : Equiv.Perm Dir) (d : Dir),
    closed (fun i => keep d (p i)) := by decide

def bicolored (c : Tait M) (excluded : Dir) : M.cycles :=
  ⟨fun e => keep excluded (c.color e), by
    intro v
    change closed (fun i => keep excluded (c.color (M.edge (v,i))))
    simp_rw [c.agrees]
    exact colored_closed (c.frame v) excluded⟩

theorem three_cycles (c : Tait M) : c.bicolored left+c.bicolored flat=c.bicolored up := by
  ext e
  change keep left (c.color e)+keep flat (c.color e)=keep up (c.color e)
  cases c.color e <;> decide

def parity (c : Tait M) : F₂ :=
  M.intersection (M.classOf (c.bicolored left)) (M.classOf (c.bicolored flat))

theorem pair_independent (c : Tait M) :
    c.parity = M.intersection (M.classOf (c.bicolored flat)) (M.classOf (c.bicolored up)) ∧
    c.parity = M.intersection (M.classOf (c.bicolored up)) (M.classOf (c.bicolored left)) := by
  rw [← c.three_cycles, map_add]
  obtain ⟨a,b⟩ := M.homologyPairing.pair_independent (M.classOf (c.bicolored left)) (M.classOf (c.bicolored flat))
  exact ⟨b,a.trans (M.homologyPairing.symmetric _ _)⟩

private def colorEdges (c : Tait M) (d : Dir) := {e : E // c.color e=d}

private def endpoints (c : Tait M) (d : Dir) : c.colorEdges d × Bool ≃ V where
  toFun x := (M.incidence.symm (x.1.1,x.2)).1
  invFun v :=
    let i := (c.frame v).symm d
    (⟨M.edge (v,i), (c.agrees v i).trans ((c.frame v).apply_symm_apply d)⟩,
      (M.incidence (v,i)).2)
  right_inv v := by simp [edge]
  left_inv := by
    rintro ⟨⟨e,he⟩,s⟩
    obtain ⟨⟨v,i⟩,h⟩ := M.incidence.surjective (e,s)
    have eq : M.incidence.symm (e,s)=(v,i) := M.incidence.symm_apply_eq.mpr h.symm
    have first : M.edge (v,i)=e := congrArg Prod.fst h
    have col : (c.frame v).symm d=i := by
      apply (c.frame v).injective
      rw [Equiv.apply_symm_apply,← c.agrees,first,he]
    apply Prod.ext
    · apply Subtype.ext
      change M.edge ((M.incidence.symm (e,s)).1,(c.frame (M.incidence.symm (e,s)).1).symm d)=e
      simpa only [eq,col] using first
    · change (M.incidence ((M.incidence.symm (e,s)).1,(c.frame (M.incidence.symm (e,s)).1).symm d)).2=s
      simpa only [eq,col] using congrArg Prod.snd h

/-- The two ends of each matching edge occur at distinct vertices and every
vertex belongs to exactly one edge of that color. -/
def matchingEnds (c : Tait M) (d : Dir) : {e : E // c.color e=d} × Bool ≃ V := c.endpoints d

theorem matching_end_injective (c : Tait M) (d : Dir) :
    Function.Injective (fun z : {e : E // c.color e=d} × Bool => (M.incidence.symm (z.1.val,z.2)).1) :=
  (c.endpoints d).injective

private def matching (c : Tait M) (d : Dir) : Ribbon.Matching (c.colorEdges d) V :=
  ⟨c.endpoints d⟩

private instance (c : Tait M) (d : Dir) : Fintype (c.colorEdges d) :=
  inferInstanceAs (Fintype {e : E // c.color e=d})

private theorem corner_bit : ∀ p : Equiv.Perm Dir,
    corner (fun i => keep left (p i)) (fun i => keep flat (p i)) =
      (if Ribbon.reverseBit p then 1 else 0) := by decide

theorem formula (c : Tait M) :
    c.parity = (Fintype.card V / 2 : ℕ) + ∑ v, if Ribbon.reverseBit (c.frame v) then 1 else 0 := by
  classical
  have half := Fintype.card_congr (c.endpoints up)
  simp only [Fintype.card_prod,Fintype.card_bool] at half
  have size : Fintype.card V / 2 = Fintype.card (c.colorEdges up) := by omega
  have point : ∀ d, keep left d * keep flat d = (if d=up then (1:F₂) else 0) := by decide
  have edges : (∑ e, keep left (c.color e) * keep flat (c.color e)) =
      (Fintype.card (c.colorEdges up) : F₂) := by
    simp_rw [point]
    change _ = (Fintype.card {e : E // c.color e=up} : F₂)
    simp [Fintype.card_subtype]
  rw [size]
  change M.form (c.bicolored left) (c.bicolored flat) = _
  unfold form
  change (∑ e, keep left (c.color e)*keep flat (c.color e)) + _ = _
  rw [edges]; congr 1
  apply Finset.sum_congr rfl
  intro v _
  change corner (fun i => keep left (c.color (M.edge (v,i))))
    (fun i => keep flat (c.color (M.edge (v,i)))) = _
  simp_rw [c.agrees]; exact corner_bit _

private theorem ribbon_eq (c : Tait M) : c.parity = Ribbon.crossings (c.matching up) c.frame := by
  rw [c.formula, Ribbon.crossings_eq]
  have h := Fintype.card_congr (c.endpoints up)
  simp only [Fintype.card_prod,Fintype.card_bool] at h
  rw [show Fintype.card V/2=Fintype.card (c.colorEdges up) by omega]

/-- The crossing assigned to a single shared matching edge in line 118. -/
def crossingEdge (c : Tait M) (e : E) : F₂ :=
  if c.color e=up then
    if Ribbon.alternating (Ribbon.exits (Ribbon.reverseBit (c.frame (M.incidence.symm (e,false)).1))
      (Ribbon.reverseBit (c.frame (M.incidence.symm (e,true)).1))) then 1 else 0
  else 0

theorem sum_crossing_edges (c : Tait M) :
    ∑ e, (c.bicolored left).val e*c.crossingEdge e=c.parity := by
  classical
  let w (e : E) : F₂ :=
    if Ribbon.alternating (Ribbon.exits (Ribbon.reverseBit (c.frame (M.incidence.symm (e,false)).1))
      (Ribbon.reverseBit (c.frame (M.incidence.symm (e,true)).1))) then 1 else 0
  have term (e : E) : (c.bicolored left).val e*c.crossingEdge e=if c.color e=up then w e else 0 := by
    cases h : c.color e <;> simp [crossingEdge,bicolored,keep,w,h]
  simp_rw [term]
  rw [← Finset.sum_filter,c.ribbon_eq]
  exact Finset.sum_subtype _ (fun e => by simp) w

theorem relative_signature (c g : Tait M) :
    (if c.parity+g.parity=0 then (1:ℤ) else -1) =
      ∏ v, ((Equiv.Perm.sign (g.frame v*(c.frame v)⁻¹) : ℤˣ) : ℤ) := by
  rw [c.ribbon_eq, g.ribbon_eq]; apply Ribbon.relative_signature

/-- Swapping two colors throughout a union of their components. Membership
in that union is constant across every edge of either color. -/
def switchOn (c g : Tait M) (r s : Dir) (inside : V → Bool) : Prop :=
  (∀ v, g.frame v=(if inside v then Equiv.swap r s else 1)*c.frame v) ∧
  ∀ e b, (c.color e=r ∨ c.color e=s) →
    inside (M.incidence.symm (e,b)).1 = inside (M.incidence.symm (e,!b)).1

theorem kempe_invariant (c g : Tait M) (r s : Dir) (inside : V → Bool)
    (switch : c.switchOn g r s inside) : c.parity=g.parity := by
  rw [c.ribbon_eq, g.ribbon_eq]
  let along := c.matching r
  apply Ribbon.kempe_crossings (c.matching up) (g.matching up) along c.frame g.frame
    (fun e => if inside (along.endpoint (e,false)) then Equiv.swap r s else 1)
  rintro ⟨e,he⟩ b
  rw [switch.1]
  cases b
  · rfl
  · have h := switch.2 e false (Or.inl he)
    change (if inside (M.incidence.symm (e,true)).1 then _ else _) * _ =
      (if inside (M.incidence.symm (e,false)).1 then _ else _) * _
    rw [h] <;> rfl

end Tait
end Toroidal.Cellular.Rotation
