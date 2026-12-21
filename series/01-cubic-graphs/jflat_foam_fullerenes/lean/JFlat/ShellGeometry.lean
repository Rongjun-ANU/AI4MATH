/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PLStrata
import JFlat.BallMap
import JFlat.ProjectedFlat

/-! Concentric collars of a polyhedral sphere. Each profile is given on
the unit octahedron. A contact in space recovers both radius and point. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {a b r t : ℝ} {x y : Space}

def OnSphere (S : Set Space) := ∀ x ∈ S, size x = 1

def sweep (S : Set Space) (a b : ℝ) : Set Space :=
  {z | ∃ x ∈ S, ∃ r ∈ Icc a b, r • x = z}

def level (S : Set Space) (a : ℝ) := (fun x => a • x) '' S

theorem OnSphere.mono (p : OnSphere S) (k : T ⊆ S) : OnSphere T :=
  fun x h => p x (k h)

theorem OnSphere.union (p : OnSphere S) (q : OnSphere T) : OnSphere (S ∪ T) :=
  fun x h => h.elim (p x) (q x)

theorem radial (p : size x = 1) (q : 0 ≤ r) : size (r • x) = r := by
  unfold size at *
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_nonneg q,← mul_add,p,mul_one]

theorem contact (p : size x = 1) (q : size y = 1) (h : 0 < r) (g : 0 < t) :
    r • x = t • y ↔ r = t ∧ x = y := by
  constructor
  · intro e
    have i : r = t := by rw [← radial p h.le,e,radial q g.le]
    subst t
    exact ⟨rfl,smul_right_injective _ h.ne' e⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem bounds (p : OnSphere S) (h : 0 < a) (m : x ∈ sweep S a b) : size x ∈ Icc a b := by
  obtain ⟨u,l,r,o,rfl⟩ := m
  rwa [radial (p u l) (h.le.trans o.1)]

theorem slice (p : OnSphere S) (h : 0 < a) (q : size x = 1) (k : 0 < t) :
    t • x ∈ sweep S a b ↔ x ∈ S ∧ t ∈ Icc a b := by
  constructor
  · rintro ⟨y,e,r,l,c⟩
    obtain ⟨rfl,rfl⟩ := (contact (p y e) q (h.trans_le l.1) k).mp c
    exact ⟨e,l⟩
  · exact fun i => ⟨_,i.1,_,i.2,rfl⟩

theorem joint {c d : ℝ} (p : OnSphere S) (q : OnSphere T) (h : 0 < a) (k : 0 < c) :
    sweep S a b ∩ sweep T c d = sweep (S ∩ T) (max a c) (min b d) := by
  ext z
  constructor
  · rintro ⟨⟨x,e,r,l,rfl⟩,o⟩
    obtain ⟨j,m⟩ := (slice q k (p x e) (h.trans_le l.1)).mp o
    exact ⟨x,⟨e,j⟩,r,⟨max_le l.1 m.1,le_min l.2 m.2⟩,rfl⟩
  · rintro ⟨x,⟨e,j⟩,r,⟨l,m⟩,rfl⟩
    exact ⟨⟨x,e,r,⟨(le_max_left ..).trans l,m.trans (min_le_left ..)⟩,rfl⟩,
      ⟨x,j,r,⟨(le_max_right ..).trans l,m.trans (min_le_right ..)⟩,rfl⟩⟩

theorem at_level (S : Set Space) (a : ℝ) : sweep S a a = level S a := by
  ext z
  simp [sweep,level]

theorem lower (k : a ≤ b) : level S a ⊆ sweep S a b := by
  rintro _ ⟨x,h,rfl⟩
  exact ⟨_,h,_,⟨le_rfl,k⟩,rfl⟩

theorem upper (k : a ≤ b) : level S b ⊆ sweep S a b := by
  rintro _ ⟨x,h,rfl⟩
  exact ⟨_,h,_,⟨k,le_rfl⟩,rfl⟩

theorem unite (S T : Set Space) (a b : ℝ) :
    sweep (S ∪ T) a b = sweep S a b ∪ sweep T a b := by
  ext z
  constructor
  · rintro ⟨x,i|j,u⟩
    · exact .inl ⟨_,i,u⟩
    · exact .inr ⟨_,j,u⟩
  · rintro (⟨x,i,u⟩|⟨x,j,u⟩)
    · exact ⟨_,.inl i,u⟩
    · exact ⟨_,.inr j,u⟩

theorem void (a b : ℝ) : sweep ∅ a b = ∅ := by ext; simp [sweep]

theorem compact (p : IsCompact S) (a b : ℝ) : IsCompact (sweep S a b) := by
  have e : sweep S a b = (fun z : Space × ℝ => z.2 • z.1) '' (S ×ˢ Icc a b) := by
    ext x
    simp [sweep,Prod.exists,and_assoc,exists_and_left]
  rw [e]
  exact (p.prod isCompact_Icc).image (by fun_prop)

end
end JFlat.Disk.Unbounded.Shell

/-! A radial product has the Euler count of its base. We use
inclusion-exclusion on every clipped subcover so that consecutive
moves need not have compatible subdivisions. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {a b r t : ℝ} {x y : Space}

variable (h : 0 < a) (k : a ≤ b)

theorem straight (p : Straight S) (h : 0 < a) : Straight (sweep S a b) := by
  rintro _ ⟨x,i,r,⟨u,v⟩,rfl⟩ _ ⟨y,j,t,⟨w,m⟩,rfl⟩ z ⟨f,g⟩
  let R := (1-z)*r+z*t
  have d : 0 ≤ 1-z := sub_nonneg.mpr g
  have l : a ≤ R := by unfold R; linarith [mul_le_mul_of_nonneg_left u d,mul_le_mul_of_nonneg_left w f]
  have o : R ≤ b := by unfold R; linarith [mul_le_mul_of_nonneg_left v d,mul_le_mul_of_nonneg_left m f]
  have b₀ := h.trans_le l
  have mid : z*t/R ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg f (h.le.trans w)) b₀.le,
      (div_le_iff₀ b₀).mpr (by unfold R; linarith [mul_nonneg d (h.le.trans u)])⟩
  refine ⟨_,p _ i _ j _ mid,R,⟨l,o⟩,?_⟩
  have c : R*(z*t/R) = z*t := mul_div_cancel₀ _ b₀.ne'
  have e : R*(1-z*t/R) = (1-z)*r := by rw [mul_sub,mul_one,c]; unfold R; ring
  simp only [ray,smul_add,smul_smul,e,c]

include h k in
theorem one (p : Block S) : Block (sweep S a b) ∧ Sweep.euler (sweep S a b) = Sweep.euler S := by
  have d : Block (sweep S a b) := ⟨compact p.1 a b,straight p.2 h⟩
  refine ⟨d,?_⟩
  rcases S.eq_empty_or_nonempty with rfl|⟨x,i⟩
  · rw [void]
  · rw [Sweep.read (solid p.1 p.2 ⟨x,i⟩),Sweep.read (solid d.1 d.2 ⟨_,x,i,a,⟨le_rfl,k⟩,rfl⟩)]

include h k in
theorem clip (p : Covered S) (m : OnSphere S) (q : Straight T) (l : IsClosed T) :
    Covered (sweep (S ∩ T) a b) ∧ Sweep.euler (sweep (S ∩ T) a b) = Sweep.euler (S ∩ T) := by
  induction p generalizing T with
  | nil => rw [empty_inter,void]; exact ⟨.nil,rfl⟩
  | @cons A B g d ih =>
    have u : Block (A ∩ T) := ⟨g.1.inter_right l,g.2.inter q⟩
    have i := one h k u
    have r := m.mono (show B ⊆ A ∪ B from subset_union_right)
    have j := ih r q l
    have y := ih r u.2 u.1.isClosed
    have s : Covered (sweep (A ∩ T) a b) := Pieces.single i.1
    have t : Covered (B ∩ T) :=
      d.restrict fun _ f => ⟨f.1.inter_right l,f.2.inter q⟩
    have z : (A ∩ T) ∩ (B ∩ T) = B ∩ (A ∩ T) := by ext; simp; tauto
    rw [union_inter_distrib_right,unite]
    refine ⟨s.join j.1,?_⟩
    rw [s.add j.1,Covered.add (Pieces.single u) t,
      joint (m.mono (inter_subset_left.trans subset_union_left)) (r.mono inter_subset_left) h h,
      max_self,min_self,z,i.2,j.2,y.2]

include h k in
theorem value (p : Covered S) (m : OnSphere S) :
    Covered (sweep S a b) ∧ Sweep.euler (sweep S a b) = Sweep.euler S := by
  simpa using clip h k p m (T := univ) (fun _ _ _ _ _ _ => trivial) isClosed_univ

include h in
theorem scale_value (p : Covered S) (m : OnSphere S) :
    Covered (level S a) ∧ Sweep.euler (level S a) = Sweep.euler S := by
  rw [← at_level]
  exact value h le_rfl p m

end
end JFlat.Disk.Unbounded.Shell

/-! The radial image of each wall is the union of two triangles.
This diagonal split does not require a common mesh for the panels. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {a b r t : ℝ} {x y : Space}

open Spherical.Fixed.Tri (page bary)

theorem flat_level (p : PL.Polyhedral S) (a : ℝ) : PL.Polyhedral (level S a) := by
  apply Spherical.Fixed.Tri.all_pages p
  intro x y z _
  have mix (r s t : ℝ) : a • bary x y z r s t = bary (a • x) (a • y) (a • z) r s t := by
    simp only [bary,smul_add,smul_comm a]
  have e : (fun v => a • v) '' page x y z = page (a • x) (a • y) (a • z) := by
    ext v
    constructor
    · rintro ⟨_,⟨r,s,t,k,l,m,i,rfl⟩,rfl⟩
      exact ⟨r,s,t,k,l,m,i,mix _ _ _⟩
    · rintro ⟨r,s,t,k,l,m,i,rfl⟩
      exact ⟨_,⟨r,s,t,k,l,m,i,rfl⟩,mix r s t⟩
  rw [e]
  exact Spherical.Fixed.Tri.flat _ _ _

theorem coeff (h : 0 < a) {z : Space} :
    z ∈ sweep (Between x y) a b ↔
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ∈ Icc a b ∧ z = u • x + v • y := by
  constructor
  · rintro ⟨_,⟨s,⟨l,m⟩,rfl⟩,t,⟨r,k⟩,rfl⟩
    have d := h.le.trans r
    refine ⟨t*(1-s),t*s,mul_nonneg d (sub_nonneg.mpr m),mul_nonneg d l,?_,?_⟩
    · exact ⟨by linarith,by linarith⟩
    · simp only [ray,smul_add,smul_smul]
  · rintro ⟨u,v,i,j,g,rfl⟩
    have l := h.trans_le g.1
    have k : v/(u+v) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg j l.le,(div_le_iff₀ l).mpr (by linarith)⟩
    refine ⟨_,⟨_,k,rfl⟩,_,g,?_⟩
    have e : (u+v)*(v/(u+v)) = v := mul_div_cancel₀ _ l.ne'
    have q : (u+v)*(1-v/(u+v)) = u := by rw [mul_sub,mul_one,e]; ring
    simp only [ray,smul_add,smul_smul,e,q]

theorem diagonal (x y : Space) (h : 0 < a) :
    sweep (Between x y) a (a+1) =
    page (a • x) (a • y) ((a+1) • y) ∪ page (a • x) ((a+1) • x) ((a+1) • y) := by
  have k : 0 < a+1 := by linarith
  ext z
  rw [coeff h]
  constructor
  · rintro ⟨u,v,i,j,⟨l,m⟩,rfl⟩
    let p := a+1-(u+v)
    let q := u+v-a
    have g : 0 ≤ p := sub_nonneg.mpr m
    have f : 0 ≤ q := sub_nonneg.mpr l
    have e : p+q = 1 := by unfold p q; ring
    have r : p*a+q*(a+1) = u+v := by unfold p q; ring
    by_cases t : u ≤ p*a
    · left
      have c := (div_le_iff₀ h).mpr t
      refine ⟨u/a,p-u/a,q,div_nonneg i h.le,sub_nonneg.mpr c,f,by linarith,?_⟩
      have s : (p-u/a)*a+q*(a+1) = v := by rw [sub_mul,div_mul_cancel₀ _ h.ne']; linarith
      rw [bary,smul_smul,smul_smul,smul_smul,add_assoc,← add_smul,s,div_mul_cancel₀ _ h.ne']
    · right
      have c : v/(a+1) ≤ q := (div_le_iff₀ k).mpr (by linarith)
      refine ⟨p,q-v/(a+1),v/(a+1),g,sub_nonneg.mpr c,div_nonneg j k.le,by linarith,?_⟩
      have s : p*a+(q-v/(a+1))*(a+1) = u := by rw [sub_mul q _ _,div_mul_cancel₀ _ k.ne']; linarith
      rw [bary,smul_smul,smul_smul,smul_smul,← add_smul,s,div_mul_cancel₀ _ k.ne']
  · rintro (⟨r,s,t,i,j,d,e,rfl⟩|⟨r,s,t,i,j,d,e,rfl⟩)
    · refine ⟨r*a,s*a+t*(a+1),mul_nonneg i h.le,
        add_nonneg (mul_nonneg j h.le) (mul_nonneg d k.le),?_,?_⟩
      · constructor <;> linarith [congrArg (· * a) e]
      · rw [bary,smul_smul,smul_smul,smul_smul,add_assoc,← add_smul]
    · refine ⟨r*a+s*(a+1),t*(a+1),add_nonneg (mul_nonneg i h.le) (mul_nonneg j k.le),
        mul_nonneg d k.le,?_,?_⟩
      · constructor <;> linarith [congrArg (· * a) e]
      · rw [bary,smul_smul,smul_smul,smul_smul,← add_smul]

theorem wall (p : Wires S) (h : 0 < a) : PL.Polyhedral (sweep S a (a+1)) := by
  induction p with
  | nil => rw [void]; exact .empty
  | cons i _ ih =>
    obtain ⟨x,y,rfl⟩ := i
    rw [unite,diagonal x y h]
    exact .join (.join (Spherical.Fixed.Tri.flat ..) (Spherical.Fixed.Tri.flat ..)) ih

end
end JFlat.Disk.Unbounded.Shell
