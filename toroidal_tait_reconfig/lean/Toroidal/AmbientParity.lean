import Toroidal.CellularTait

/-! Restriction of ambient cellular intersection to an embedded cubic subdivision.
The complement may have arbitrarily many components, boundary walks, or handles. -/
namespace Toroidal.Cellular
open Dir Rotation
variable {V E I D : Type*} [Fintype V] [Fintype E] [Fintype I] [Fintype D]

/-- Inside a cellular ambient map, old vertices retain their three oriented
slots. A new vertex carries either no old edge, or a single old edge passing
through the two slots other than the indicated gap. -/
structure Carrier (M : Rotation V E) (A : Rotation (V ⊕ I) D) where
  label : D → Option E
  through : I → Option (E × Dir)
  original : ∀ v d, label (A.edge (.inl v,d))=some (M.edge (v,d))
  interior : ∀ v d, label (A.edge (.inr v,d))=
    (through v).bind fun p => if d=p.2 then none else some p.1

namespace Carrier
variable {M : Rotation V E} {A : Rotation (V ⊕ I) D} (J : Carrier M A)

private def zeroExtend {T : Type*} [Zero T] (f : E → T) : Option E → T
  | none => 0 | some e => f e

private def carried {T : Type*} [Zero T] (f : E → T) (p : Option (E × Dir)) :=
  zeroExtend f (p.map Prod.fst)

private def row {T : Type*} [Zero T] (f : E → T) (p : Option (E × Dir)) (d : Dir) :=
  zeroExtend f (p.bind fun eg => if d=eg.2 then none else some eg.1)

private theorem through_closed (f : E → F₂) (p : Option (E × Dir)) : closed (row f p) := by
  rcases p with _|⟨e, d⟩
  · rfl
  · cases d <;> simp [closed,row,zeroExtend] <;> exact (by decide : ∀ t : F₂, t+t=0) _

def extend (x : M.cycles) : A.cycles :=
  ⟨fun e => zeroExtend x.1 (J.label e),by
    intro v; cases v with
    | inl w =>
      have eq d : A.slots (fun e => zeroExtend x.1 (J.label e)) (.inl w) d = M.slots x w d := by
        simp [slots,J.original,zeroExtend]
      exact (funext eq) ▸ x.property w
    | inr i =>
      have eq d : A.slots (fun e => zeroExtend x.1 (J.label e)) (.inr i) d = row x.1 (J.through i) d := by
        simp [slots,J.interior,row]
      exact (funext eq) ▸ through_closed x.1 _⟩

private theorem hand {W B : Type*} [Fintype W] [Fintype B] (R : Rotation W B) (f : B → ℕ) :
    (∑ v, (f (R.edge (v,flat))+f (R.edge (v,left))+f (R.edge (v,up)))) = 2*∑ e, f e := by
  have expand (g : Dir → ℕ) : (∑ d,g d)=g flat+g left+g up := by
    change ∑ d ∈ ({flat,left,up}:Finset Dir), g d = _
    simp [add_assoc]
  have eq := Equiv.sum_comp R.incidence (fun h => f h.1)
  change (∑ h : W × Dir,f (R.edge h)) = ∑ h : B × Bool,f h.1 at eq
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  simpa only [expand,Fintype.sum_bool,← two_mul,← Finset.mul_sum] using eq

private theorem through_count (w : E → ℕ) (p : Option (E × Dir)) :
    row w p flat + row w p left + row w p up = 2*carried w p := by
  rcases p with _|⟨e,d⟩
  · rfl
  · cases d <;> simp [row,carried,zeroExtend,two_mul]

/-- For each old edge, subdivision adds one ambient edge per pass-through vertex. -/
theorem segment_count (w : E → ℕ) :
    ∑ d, zeroExtend w (J.label d) = (∑ e,w e)+∑ i, carried w (J.through i) := by
  have ambient := hand A (fun d => zeroExtend w (J.label d))
  have original := hand M w
  rw [Fintype.sum_sum_type] at ambient
  simp only [J.original,J.interior,zeroExtend] at ambient
  have atI (i) : row w (J.through i) flat + row w (J.through i) left + row w (J.through i) up =
      2*carried w (J.through i) := through_count _ _
  change (∑ v, (w (M.edge (v,flat))+w (M.edge (v,left))+w (M.edge (v,up)))) +
    ∑ i, (row w (J.through i) flat+row w (J.through i) left+row w (J.through i) up) =
    2 * ∑ d, zeroExtend w (J.label d) at ambient
  simp_rw [atI] at ambient
  rw [original,← Finset.mul_sum] at ambient
  omega

private theorem inner_corner (x y : E → F₂) (p : Option (E × Dir)) :
    corner (row x p) (row y p) = carried (fun e => x e*y e) p := by
  rcases p with _|⟨e,d⟩
  · rfl
  · cases d <;> simp [corner,row,carried,zeroExtend]

private def weight (x : F₂) : ℕ := if x=0 then 0 else 1
private theorem cast_weight : ∀ x : F₂, (weight x : F₂)=x := by decide

theorem intersection_restrict (x y : M.cycles) :
    A.intersection (A.classOf (J.extend x)) (A.classOf (J.extend y)) = M.form x y := by
  let w := fun e => x.1 e*y.1 e
  have edge (d : D) :
      ((zeroExtend (fun e => weight (w e)) (J.label d) : ℕ) : F₂) = (J.extend x).1 d*(J.extend y).1 d := by
    change _ = zeroExtend x.1 _ * zeroExtend y.1 _
    cases J.label d <;> simp [zeroExtend,w,cast_weight]
  have interior (i : I) :
      ((carried (fun e => weight (w e)) (J.through i) : ℕ) : F₂) =
        carried w (J.through i) := by
    rcases J.through i with _|⟨e,d⟩ <;> simp [carried,zeroExtend,cast_weight]
  have counts := congrArg (fun n : ℕ => (n : F₂)) (J.segment_count (fun e => weight (w e)))
  simp only [Nat.cast_sum,Nat.cast_add,edge,cast_weight,interior] at counts
  have orig (v : V) (z : M.cycles) :
      A.slots (J.extend z) (.inl v)=M.slots z v := by
    funext d; simp [slots,extend,J.original,zeroExtend]
  have ins (i : I) (z : M.cycles) :
      A.slots (J.extend z) (.inr i)=row z.1 (J.through i) := by
    funext d; simp [slots,extend,J.interior,row]
  rw [A.intersection_class]
  unfold form
  rw [Fintype.sum_sum_type,counts]
  simp_rw [orig,ins,inner_corner]
  change ((∑ e,w e)+∑ i,carried w (J.through i))+
    ((∑ v,corner (M.slots x v) (M.slots y v))+∑ i,carried w (J.through i)) = _
  have twice : ∀ v : F₂, v+v=0 := by decide
  rw [add_add_add_comm,twice,add_zero]

theorem ambient_formula (c : Tait M) :
    A.intersection (A.classOf (J.extend (c.bicolored left))) (A.classOf (J.extend (c.bicolored flat))) =
      (Fintype.card V/2 : ℕ) + ∑ v, if Ribbon.reverseBit (c.frame v) then 1 else 0 :=
  (J.intersection_restrict _ _).trans c.formula

end Carrier
end Toroidal.Cellular
