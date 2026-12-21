/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.RealSheets

namespace JFlat.Disk.Spherical.RealSheets
noncomputable section
open Set

variable {s : Soup} {d : Ends} {x : Space} {i j : Sheet s}

def pieceClass (s : Soup) (d : Ends) (x : Space) := connectedComponentIn (regular s d) x

theorem to_center (p : Piece d i x) :
    pieceClass s d x = pieceClass s d (unit (F i.val)) := by
  rcases p with rfl|⟨e,v,u,a,b,c,ha,hb,hc,total,openFace,rfl⟩
  · rfl
  let r (t : ℝ) := tri i.val e v ((1-t)*a+t) ((1-t)*b) ((1-t)*c)
  have cont : Continuous r := by
    apply continuous_pi
    intro j
    unfold r tri
    fun_prop
  let I := Icc (0:ℝ) 1
  have inside : r '' I ⊆ regular s d := by
    rintro _ ⟨t,⟨h,k⟩,rfl⟩
    have le := sub_nonneg.mpr k
    refine ⟨i,Or.inr ⟨e,v,u,(1-t)*a+t,(1-t)*b,(1-t)*c,add_nonneg (mul_nonneg le ha) h,
      mul_nonneg le hb,mul_nonneg le hc,?_,?_,rfl⟩⟩
    · calc
        _ = (1-t)*(a+b+c)+t := by ring
        _ = 1 := by rw [total]; ring
    · rcases h.eq_or_lt with eq|lt
      · subst t
        simpa using openFace
      · exact Or.inl (add_pos_of_nonneg_of_pos (mul_nonneg le ha) lt)
  have a0 : tri i.val e v a b c ∈ r '' I :=
    ⟨0,⟨le_rfl,zero_le_one⟩,by simp [r]⟩
  have a1 : unit (F i.val) ∈ r '' I := by
    refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
    funext z
    simp [r,tri]
  exact connectedComponentIn_eq
    ((isPreconnected_Icc.image _ cont.continuousOn).subset_connectedComponentIn a0 inside a1)

/-- A common edge midpoint connects precisely the two glued sheets. -/
theorem cross (d : Ends) (h : (raw s).related i j) :
    pieceClass s d (unit (F i.val)) = pieceClass s d (unit (F j.val)) := by
  have l : [i.val,j.val] ∈ s.lines := by
    obtain ⟨l,hl,e⟩ := List.mem_filterMap.mp h
    split at e
    · simp only [Option.some.injEq,Prod.mk.injEq] at e
      simpa [← e.1,← e.2] using hl
    · contradiction
  obtain ⟨n,hn,r⟩ := List.mem_iff_getElem.mp l
  have t : s.lines[n]! = [i.val,j.val] := (getElem!_pos s.lines n hn).trans r
  have reach (u : Sheet s) (hu : u.val ∈ s.lines[n]!) : Piece d u (unit (E n)) := by
    refine Or.inr ⟨n,(d n).1,⟨hn,hu,Or.inl rfl⟩,0,1,0,le_rfl,zero_le_one,le_rfl,
      by simp,Or.inr ⟨by simp [t],zero_lt_one⟩,?_⟩
    funext q
    simp [tri]
  exact (to_center (reach i (by simp [t]))).symm.trans (to_center (reach j (by simp [t])))

abbrev Facets (s : Soup) (d : Ends) :=
  {p : Set Space // ∃ x ∈ regular s d, pieceClass s d x = p}

def toFacet (s : Soup) (d : Ends) : Region s → Facets s d :=
  Quot.lift (fun i => ⟨pieceClass s d (unit (F i.val)),_,⟨i,Or.inl rfl⟩,rfl⟩)
    (fun _ _ h => Subtype.ext (cross d h))

theorem bijective (s : Soup) (d : Ends) : Function.Bijective (toFacet s d) := by
  constructor
  · intro p q
    induction p using Quot.inductionOn with
    | _ i =>
      induction q using Quot.inductionOn with
      | _ j =>
        intro h
        exact separated (i:=i) (j:=j) (d:=d) (Or.inl rfl) (Or.inl rfl) (congrArg Subtype.val h)
  · rintro ⟨_,x,⟨i,h⟩,rfl⟩
    exact ⟨Quot.mk _ i,Subtype.ext (to_center h).symm⟩

def geometric (s : Soup) (d : Ends) : Region s ≃ Facets s d :=
  Equiv.ofBijective _ (bijective s d)

def correspondence {w : Web} {p : Path} (m : Matched w p s) (d : Ends) :
    Facet w p ≃ Facets s d :=
  (Equiv.mk m.place m.read m.left m.right).trans (geometric s d)

end
end JFlat.Disk.Spherical.RealSheets
