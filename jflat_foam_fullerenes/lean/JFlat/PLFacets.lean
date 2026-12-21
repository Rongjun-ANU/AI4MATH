/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PLStrata
import JFlat.IntrinsicColor
import JFlat.RetainedUnion

/-! Components are taken on the open regular locus. Count a singular
point in all three retained sets and a regular point in exactly two. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
noncomputable section
open Set Filter Topology Rays
open scoped Classical

variable {S T U : Piece}

theorem Straight.same (p : Straight S) (k : S ⊆ U) {x y : XYZ} (hx : x ∈ S) (hy : y ∈ S) :
    atom (k hx) = atom (k hy) := by
  have c : Continuous (PL.Cone.ray x y) := by unfold PL.Cone.ray; fun_prop
  have a : x ∈ PL.Cone.ray x y '' Icc (0:ℝ) 1 :=
    ⟨0,⟨le_rfl,zero_le_one⟩,by simp [PL.Cone.ray]⟩
  have b : y ∈ PL.Cone.ray x y '' Icc (0:ℝ) 1 :=
    ⟨1,⟨zero_le_one,le_rfl⟩,by simp [PL.Cone.ray]⟩
  exact Subtype.ext (connectedComponentIn_eq
    ((isPreconnected_Icc.image _ c.continuousOn).subset_connectedComponentIn a
      (by rintro _ ⟨t,ht,rfl⟩; exact k (p _ hx _ hy _ ht)) b))

theorem finite_parts (d : Pieces Straight S) (k : S ⊆ U) :
    {i : Components U | ∃ x, ∃ h : x ∈ S, i = atom (k h)}.Finite := by
  induction d with
  | nil => simp
  | @cons A B a _ ih =>
    have l : A ⊆ U := subset_union_left.trans k
    have r : B ⊆ U := subset_union_right.trans k
    have s : {i : Components U | ∃ x, ∃ h : x ∈ A, i = atom (l h)}.Subsingleton := by
      rintro _ ⟨_,p,rfl⟩ _ ⟨_,q,rfl⟩
      exact a.same l p q
    refine (s.finite.union (ih r)).subset ?_
    rintro _ ⟨x,h,rfl⟩
    rcases h with m|m
    · exact .inl ⟨x,m,rfl⟩
    · exact .inr ⟨x,m,rfl⟩

theorem facets (d : Pieces Straight S) : Finite (Components S) := by
  apply finite_univ_iff.mp
  apply (finite_parts d (subset_refl S)).subset
  rintro ⟨_,x,h,rfl⟩ _
  exact ⟨x,h,rfl⟩

theorem selected (d : Pieces Straight S) (k : S ⊆ U) (b : U ⊆ T) (c : IsCompact T)
    (P : Components U → Prop) :
    Covered (closure {x | ∃ h : x ∈ S, P (atom (k h))}) := by
  induction d with
  | nil => simp; exact .nil
  | @cons A B a _ ih =>
    have l : A ⊆ U := subset_union_left.trans k
    have r : B ⊆ U := subset_union_right.trans k
    have e : {x | ∃ h : x ∈ A ∪ B, P (atom (k h))} =
        {x | ∃ h : x ∈ A, P (atom (l h))} ∪ {x | ∃ h : x ∈ B, P (atom (r h))} := by
      ext x
      constructor
      · rintro ⟨h,m⟩
        rcases h with t|t
        · exact .inl ⟨t,m⟩
        · exact .inr ⟨t,m⟩
      · rintro (⟨t,m⟩|⟨t,m⟩)
        · exact ⟨.inl t,m⟩
        · exact ⟨.inr t,m⟩
    rw [e,closure_union]
    refine Pieces.join ?_ (ih r)
    rcases {x | ∃ h : x ∈ A, P (atom (l h))}.eq_empty_or_nonempty with q|⟨x,h,p⟩
    · rw [q,closure_empty]
      exact .nil
    have u : {x | ∃ h : x ∈ A, P (atom (l h))} = A :=
      Set.ext fun _ => ⟨fun m => m.choose,fun m => ⟨m,(a.same l h m) ▸ p⟩⟩
    rw [u]
    exact .single ⟨c.closure_of_subset (l.trans b),a.closedHull⟩

theorem retained (p : PL.Polyhedral S) (q : Wires T)
    (f : Components (S \ T) → ℕ) (k : ℕ) : Covered (Fixed.band f (· ≠ k)) := by
  let _ := facets (away p q)
  rw [← closure_chosen]
  exact selected (away p q) subset_rfl sdiff_subset (PL.Cone.uniform p 0).1 (fun i => f i ≠ k)

theorem singular_in {U : Piece} {f : Components U → ℕ} {x : XYZ}
    (p : ∀ k < 3, x ∈ nearColor f k) (k : ℕ) [Finite (Components U)] :
    x ∈ Fixed.band f (· ≠ k) := by
  rw [← closure_chosen]
  obtain ⟨i,l,n⟩ : ∃ i, i < 3 ∧ i ≠ k := by
    by_cases h : k = 0
    · exact ⟨1,by omega⟩
    · exact ⟨0,by omega⟩
  exact closure_mono (show {x | ∃ h : x ∈ U, f (atom h) = i} ⊆ chosen f k from by
    rintro x ⟨m,r⟩
    exact ⟨m,r.symm ▸ n⟩) (p i l)

theorem triple (p : PL.Polyhedral S) (q : Wires T) (sub : T ⊆ S)
    (f : Components (S \ T) → ℕ) (l : ∀ i, f i < 3)
    (m : ∀ x ∈ T, ∀ k < 3, x ∈ nearColor f k) :
    euler (Fixed.band f (· ≠ 0)) + euler (Fixed.band f (· ≠ 1)) + euler (Fixed.band f (· ≠ 2)) =
      2 * euler S + euler T := by
  let _ := facets (away p q)
  have r (k : ℕ) := (retained p q f k).count
  have a := (covered p).count
  have b := (covered q.poly).count
  rw [two_mul]
  apply ((r 0).add (r 1) |>.add (r 2)).unique
  convert (a.add a).add b using 1
  funext x
  by_cases h : x ∈ T
  · simp [char,h,sub h,singular_in (m x h)]
  by_cases u : x ∈ S
  · have w : x ∈ S \ T := ⟨u,h⟩
    have e (k : ℕ) : x ∈ Fixed.band f (· ≠ k) ↔ f (atom w) ≠ k := by
      rw [mem_band w inter_subset_left]
      exact ⟨fun v => v.choose_spec, fun v => ⟨w,v⟩⟩
    have t := l (atom w)
    simp only [char,e,h,u,ite_true,ite_false]
    split_ifs <;> omega
  · have n (k : ℕ) : x ∉ Fixed.band f (· ≠ k) :=
      fun v => u (band_inside f k sdiff_subset (PL.Cone.uniform p 0).1.isClosed v)
    simp [char,n,u,h]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
