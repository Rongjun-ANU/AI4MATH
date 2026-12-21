/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnPlanes

/-! Components of the regular locus in the triangular strip. The
    barycentre of a page can be reached along a straight line from
    every regular point of that page. A finite closed cover separates
    the components belonging to different boundary classes. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Set Rays Tri

def support (S : List Cell) : Set XYZ := {x | ∃ A ∈ S, x ∈ Closed A}

abbrev Related (a : Input) (j : Nat) := Relation.EqvGen (Passage a j)

def regular (a : Input) (j : Nat) (S : List Cell) :=
  {x ∈ support S | ∀ A ∈ S, x ∈ Closed A → ∀ B ∈ S, x ∈ Closed B →
    Related a j A.owner B.owner}

variable {a : Input} {j : Nat} {A B : Cell} {S : List Cell} {x : XYZ}

theorem triangle_compact (A : Cell) : IsCompact (Closed A) := by
  rw [Closed,as_face]
  let D := Set.Icc (0:ℝ) 1
  let f := fun x : ℝ × ℝ => PL.affinePoint A.p.point (A.q.point-A.p.point)
    (A.r.point-A.q.point) x.1 x.2
  have e : PL.face A.p.point (A.q.point-A.p.point) (A.r.point-A.q.point) true =
      f '' ((D ×ˢ D) ∩ {p : ℝ × ℝ | p.2 ≤ p.1}) := by
    ext p
    constructor
    · rintro ⟨s,t,h,k,l,rfl⟩
      exact ⟨(s,t),⟨⟨h,k⟩,l rfl⟩,rfl⟩
    · rintro ⟨⟨s,t⟩,⟨⟨h,k⟩,l⟩,rfl⟩
      exact ⟨s,t,h,k,fun _ => l,rfl⟩
  rw [e]
  apply IsCompact.image
  · exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_snd continuous_fst)
  · unfold f PL.affinePoint
    fun_prop

theorem support_finite (S : List Cell) : IsCompact (support S) ∧ PL.Polyhedral (support S) := by
  induction S with
  | nil =>
    rw [show support [] = ∅ by ext; simp [support]]
    exact ⟨isCompact_empty,.empty⟩
  | cons A S ih =>
    rw [show support (A :: S) = Closed A ∪ support S by ext; simp [support]]
    exact ⟨(triangle_compact A).union ih.1,.join (Tri.flat _ _ _) ih.2⟩

theorem support_bounds (ok : test S = true) (hx : x ∈ support S) :
    0 ≤ PL.up x ∧ PL.up x ≤ 3 := by
  obtain ⟨A,ha,hx⟩ := hx
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 A ha
  have up (p : Node) : 0 ≤ PL.up p.point := by
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have down (p : Node) (m : p ∈ nodes A) : 0 ≤ 3 - PL.up p.point := by
    have k : (p.h:ℝ) ≤ 6 := by exact_mod_cast (Cell.bounds h p m).2
    simp only [PL.up,Node.point]
    linarith
  have l : Linear PL.up := by intro a b c r s t e; simp [PL.up,bary]
  have r : Linear (fun x => 3-PL.up x) := by
    intro a b c r s t e
    dsimp only
    rw [l a b c r s t e,show t = 1-r-s by linarith]
    ring
  exact ⟨constant_sign l (up _) (up _) (up _) x hx,
    sub_nonneg.mp (constant_sign r (down A.p (by simp [nodes])) (down A.q (by simp [nodes]))
      (down A.r (by simp [nodes])) x hx)⟩

theorem regular_at (ha : A ∈ S) (hx : x ∈ Closed A)
    (h : ∀ B ∈ S, x ∈ Closed B → Related a j A.owner B.owner) :
    x ∈ regular a j S :=
  ⟨⟨A,ha,hx⟩,fun B hb u C hc v =>
    .trans _ _ _ (.symm _ _ (h B hb u)) (h C hc v)⟩

theorem along (a : Input) (j : Nat) (ok : test S = true) (ha : A ∈ S) (hx : x ∈ Closed A)
    {t : ℝ} (pos : 0 < t) (le : t ≤ 1) : mix x (center A) t ∈ regular a j S := by
  apply regular_at ha (closed_mix _ _ _ hx (center_mem A) pos.le le)
  intro B hb u
  rw [center_line ok ha hb hx pos le u]
  exact .refl _

theorem center_regular (a : Input) (j : Nat) (ok : test S = true) (ha : A ∈ S) :
    center A ∈ regular a j S := by
  simpa [mix] using along a j ok ha (center_mem A) zero_lt_one le_rfl

def piece (a : Input) (j : Nat) (ok : test S = true) (ha : A ∈ S) : Components (regular a j S) :=
  atom (center_regular a j ok ha)

theorem toward (ok : test S = true) (ha : A ∈ S) (hx : x ∈ Closed A)
    (u : x ∈ regular a j S) : atom u = piece a j ok ha := by
  let f := mix x (center A)
  have cont : Continuous f := by unfold f mix; fun_prop
  let I := Icc (0:ℝ) 1
  have inside : f '' I ⊆ regular a j S := by
    rintro _ ⟨t,⟨l,r⟩,rfl⟩
    rcases l.eq_or_lt with h|h
    · subst t
      simpa [f,mix] using u
    · exact along a j ok ha hx h r
  have l : x ∈ f '' I := ⟨0,⟨le_rfl,zero_le_one⟩,by simp [f,mix]⟩
  have r : center A ∈ f '' I := ⟨1,⟨zero_le_one,le_rfl⟩,by simp [f,mix]⟩
  exact Subtype.ext (connectedComponentIn_eq
    ((isPreconnected_Icc.image _ cont.continuousOn).subset_connectedComponentIn l inside r))

theorem separate (ok : test S = true) (ha : A ∈ S) (hb : B ∈ S)
    (eq : piece a j ok ha = piece a j ok hb) : Related a j A.owner B.owner := by
  classical
  let M := regular a j S
  let E := connectedComponentIn M (center A)
  let P := fun C : Cell => Related a j A.owner C.owner
  let L := S.filter fun C => decide (P C)
  let R := S.filter fun C => decide (¬ P C)
  have sub : E ⊆ M := connectedComponentIn_subset _ _
  have cover : E ⊆ support L ∪ support R := by
    intro x u
    obtain ⟨C,hc,k⟩ := (sub u).1
    by_cases h : P C
    · exact Or.inl ⟨_,List.mem_filter.mpr ⟨hc,decide_eq_true h⟩,k⟩
    · exact Or.inr ⟨_,List.mem_filter.mpr ⟨hc,decide_eq_true h⟩,k⟩
  have mb : center B ∈ E := by
    have e : E = connectedComponentIn M (center B) := congrArg Subtype.val eq
    rw [e]
    exact mem_connectedComponentIn (center_regular a j ok hb)
  by_contra ne
  obtain ⟨v,hv,⟨C,hc,u⟩,⟨D,hd,w⟩⟩ := isPreconnected_closed_iff.mp
    isPreconnected_connectedComponentIn _ _ (support_finite L).1.isClosed
      (support_finite R).1.isClosed cover
      ⟨_,mem_connectedComponentIn (center_regular a j ok ha),_,
        List.mem_filter.mpr ⟨ha,decide_eq_true (show P A from .refl _)⟩,center_mem A⟩
      ⟨_,mb,_,List.mem_filter.mpr ⟨hb,decide_eq_true ne⟩,center_mem B⟩
  obtain ⟨m,n⟩ := List.mem_filter.mp hc
  obtain ⟨p,q⟩ := List.mem_filter.mp hd
  exact of_decide_eq_true q (.trans _ _ _ (of_decide_eq_true n) ((sub hv).2 C m u D p w))

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
