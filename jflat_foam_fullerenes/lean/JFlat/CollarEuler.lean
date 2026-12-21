/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PLStrata

/-! Appending a product cylinder along a top slice does not change
the intrinsic Euler characteristic. This holds for any finite union
of compact convex sets below the plane, also when the slice is empty. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension
noncomputable section
open Set Topology
open Rays (XYZ)
open Sweep (Covered Block Straight)
open PL (xy atLevel)
open scoped Classical
variable {S T : Piece} {x : XYZ} {l : ℝ}

def flatten (l : ℝ) (x : XYZ) := atLevel (xy x) (min (PL.up x) l)
def pad (l : ℝ) (S : Piece) := {x | PL.up x ≤ l+1 ∧ flatten l x ∈ S}
def Below (l : ℝ) (S : Piece) := ∀ x ∈ S, PL.up x ≤ l
def column (l : ℝ) (S : Piece) :=
  {x | l ≤ PL.up x ∧ PL.up x ≤ l+1 ∧ atLevel (xy x) l ∈ S}

theorem continuous (l : ℝ) : Continuous (flatten l) := by
  unfold flatten atLevel xy PL.up
  fun_prop

theorem fixed (h : PL.up x ≤ l) : flatten l x = x := by
  rw [flatten,min_eq_left h]
  rfl

theorem into (p : Below l S) : S ⊆ pad l S :=
  fun x h => ⟨by linarith [p x h],by rwa [fixed (p x h)]⟩

theorem split (p : Below l S) : pad l S = S ∪ column l S := by
  ext x
  constructor
  · rintro ⟨a,b⟩
    rcases le_total (PL.up x) l with h|h
    · exact .inl ((fixed h) ▸ b)
    · rw [flatten,min_eq_right h] at b
      exact .inr ⟨h,a,b⟩
  · rintro (h|⟨h,a,b⟩)
    · exact into p h
    · exact ⟨a,by rwa [flatten,min_eq_right h]⟩

theorem top {u : PL.Plane} {t : ℝ} (a : l ≤ t) (b : t ≤ l + 1) :
    atLevel u t ∈ pad l S ↔ atLevel u l ∈ S := by
  change t ≤ l + 1 ∧ atLevel u (min t l) ∈ S ↔ _
  rw [min_eq_right a,and_iff_right b]

theorem column_block (l : ℝ) (h : Block S) : Block (column l S) := by
  constructor
  · let f := fun p : XYZ × ℝ => atLevel (xy p.1) p.2
    have c : Continuous f := by unfold f atLevel xy; fun_prop
    have u : IsCompact (S ∩ {x | PL.up x = l}) :=
      h.1.inter_right (isClosed_eq (by unfold PL.up; fun_prop) continuous_const)
    have e : column l S = f '' ((S ∩ {x | PL.up x = l}) ×ˢ Icc l (l+1)) := by
      ext y
      constructor
      · rintro ⟨a,b,d⟩
        exact ⟨(atLevel (xy y) l,PL.up y),⟨⟨d,rfl⟩,a,b⟩,rfl⟩
      · rintro ⟨⟨x,t⟩,⟨⟨m,g⟩,a,b⟩,rfl⟩
        change PL.up x = l at g
        exact ⟨a,b,show atLevel (xy x) l ∈ S from by rw [← g]; exact m⟩
    rw [e]
    exact (u.prod isCompact_Icc).image c
  · rintro x ⟨a,b,p⟩ y ⟨d,e,q⟩ t ht
    have pos := sub_nonneg.mpr ht.2
    change l ≤ (1-t)*PL.up x + t*PL.up y ∧ (1-t)*PL.up x + t*PL.up y ≤ l+1 ∧ _
    refine ⟨by linarith [mul_le_mul_of_nonneg_left a pos,mul_le_mul_of_nonneg_left d ht.1],
      by linarith [mul_le_mul_of_nonneg_left b pos,mul_le_mul_of_nonneg_left e ht.1],?_⟩
    have u : atLevel (xy (PL.Cone.ray x y t)) l =
        PL.Cone.ray (atLevel (xy x) l) (atLevel (xy y) l) t := by
      simp [atLevel,xy,PL.Cone.ray]; ring
    rw [u]
    exact h.2 _ p _ q _ ht

def Preserved (l : ℝ) (S : Piece) :=
  Covered (pad l S) ∧ Sweep.euler (pad l S) = Sweep.euler S

theorem basic (h : Block S) (p : Below l S) : Preserved l S := by
  have k := column_block l h
  have a : Covered S := .single h
  have b : Covered (column l S) := .single k
  unfold Preserved
  rw [split p]
  refine ⟨a.join b,?_⟩
  rcases (column l S).eq_empty_or_nonempty with e|q
  · rw [e,union_empty]
  have m : (S ∩ column l S).Nonempty := by
    obtain ⟨x,_,_,r⟩ := q
    exact ⟨_,r,le_rfl,show l ≤ l+1 by linarith,r⟩
  have d := h.inter k
  rw [a.add b,Sweep.read (Sweep.solid k.1 k.2 q),Sweep.read (Sweep.solid d.1 d.2 m)]
  ring

theorem join (h : Covered S) (j : Covered T) (p : Preserved l S) (q : Preserved l T)
    (m : Preserved l (S ∩ T)) : Preserved l (S ∪ T) := by
  have u : pad l (S ∪ T) = pad l S ∪ pad l T := by ext; simp [pad,and_or_left]
  have i : pad l (S ∩ T) = pad l S ∩ pad l T := by ext; simp [pad]; tauto
  unfold Preserved
  rw [u]
  refine ⟨p.1.join q.1,?_⟩
  rw [p.1.add q.1,← i,p.2,q.2,m.2,h.add j]

theorem clip (d : Covered S) (p : Below l S) (a : Straight T) (b : IsClosed T) :
    Preserved l (S ∩ T) := by
  induction d generalizing T with
  | nil =>
    rw [empty_inter]
    unfold Preserved
    simp [pad]
    exact .nil
  | @cons U V k j ih =>
    have q : Below l V := fun x h => p x (.inr h)
    have g : Block (U ∩ T) := ⟨k.1.inter_right b,k.2.inter a⟩
    rw [union_inter_distrib_right]
    refine join (.single g) (j.restrict fun _ v => ⟨v.1.inter_right b,v.2.inter a⟩)
      (basic g (fun x h => p x (.inl h.1))) (ih q a b) ?_
    rw [show (U ∩ T) ∩ (V ∩ T) = V ∩ (U ∩ T) by ext; simp; tauto]
    exact ih q g.2 g.1.isClosed

theorem preserve (d : Covered S) (p : Below l S) : Preserved l S := by
  rw [← inter_univ S]
  exact clip d p (fun _ _ _ _ _ _ => trivial) isClosed_univ

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Extension
