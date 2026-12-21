/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.EulerCover

/-! Removing a finite embedded graph from a polyhedral support leaves
a finite union of convex sets. No incident triangle list is required. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
noncomputable section
open Set Filter Topology
open Rays (XYZ)
open scoped Classical

open PL.Cone
variable {S T : Piece}

theorem Straight.closedHull (p : Straight S) : Straight (closure S) := by
  intro x hx y hy u hu
  let f := fun z : XYZ × XYZ => ray z.1 z.2 u
  have c : Continuous f := by unfold f ray; fun_prop
  have m : (x,y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  exact closure_mono (show f '' (S ×ˢ S) ⊆ S from by
    rintro _ ⟨z,h,rfl⟩
    exact p _ h.1 _ h.2 _ hu)
    (image_closure_subset_closure_image c (mem_image_of_mem f m))

theorem page_block (p v w : XYZ) (b : Bool) : Block (PL.face p v w b) := by
  refine ⟨(uniform (.page p v w b) p).1,?_⟩
  rw [PL.Cone.image]
  rintro _ ⟨a,ha,rfl⟩ _ ⟨z,hz,rfl⟩ u hu
  refine ⟨_,convex ha hz (show 2*u ∈ Icc (0:ℝ) 2 from
    ⟨by linarith [hu.1],by linarith [hu.2]⟩),?_⟩
  apply Prod.ext
  · simp [atParam,PL.affinePoint,PL.Cone.mix,ray]; ring
  apply Prod.ext <;> simp [atParam,PL.affinePoint,PL.Cone.mix,ray] <;> ring

theorem covered (p : PL.Polyhedral S) : Covered S := by
  induction p with
  | empty => exact .nil
  | page p v w b => exact .single (page_block p v w b)
  | join _ _ a b => exact a.join b

def Between (a b : XYZ) := ray a b '' Icc (0:ℝ) 1
def Wires := Pieces (fun S => ∃ a b, S = Between a b)

theorem between_poly (a b : XYZ) : PL.Polyhedral (Between a b) := by
  have e (s t : ℝ) : PL.affinePoint a (b-a) 0 s t = ray a b s := by
    apply Prod.ext
    · simp [ray,PL.affinePoint]; ring
    apply Prod.ext <;> simp [ray,PL.affinePoint] <;> ring
  have q : Between a b = PL.face a (b-a) 0 false := by
    ext x
    constructor
    · rintro ⟨s,h,rfl⟩
      exact ⟨s,0,h,⟨le_rfl,zero_le_one⟩,by simp,e _ _⟩
    · rintro ⟨s,t,h,_,_,rfl⟩
      exact ⟨s,h,(e _ _).symm⟩
  rw [q]
  exact .page _ _ _ _

theorem Wires.poly (p : Wires S) : PL.Polyhedral S := by
  induction p with
  | nil => exact .empty
  | cons q _ ih =>
    obtain ⟨a,b,rfl⟩ := q
    exact .join (between_poly a b) ih

def LinearTest (f : XYZ → ℝ) :=
  ∀ x y t, f (ray x y t) = (1-t)*f x + t*f y

theorem LinearTest.neg {f : XYZ → ℝ} (h : LinearTest f) : LinearTest (fun x => -f x) :=
  fun x y t => by simp only [h x y t]; ring

theorem LinearTest.lt {f : XYZ → ℝ} (h : LinearTest f) (a : ℝ) :
    Straight {x | f x < a} := by
  intro x hx y hy u hu
  change f x < a at hx
  change f y < a at hy
  change f _ < _
  rw [h]
  rcases hu.1.eq_or_lt with e|k
  · rw [← e]; simpa using hx
  · linarith [mul_lt_mul_of_pos_left hy k,
      mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr hu.2)]

theorem LinearTest.zero {f : XYZ → ℝ} (h : LinearTest f) :
    Pieces Straight {x | f x = 0}ᶜ := by
  rw [show {x | f x = 0}ᶜ = {x | f x < 0} ∪ {x | -f x < 0} by
    ext; simp]
  exact .cons (h.lt 0) (.single (h.neg.lt 0))

theorem test_param (a b : XYZ) : ∃ f : XYZ → ℝ, LinearTest f ∧
    ∀ x, x ∈ Between a b ↔ (0 ≤ f x ∧ f x ≤ 1) ∧ x = ray a b (f x) := by
  by_cases e : a = b
  · subst b
    refine ⟨fun _ => 0,by intro; intros; ring,fun x => ⟨?_,fun h => ⟨_,h.1,h.2.symm⟩⟩⟩
    rintro ⟨u,_,rfl⟩
    simp [ray,← add_smul]
  obtain ⟨t,h⟩ := (separates e).exists
  let f := fun x => (height t x - height t a) / (height t b - height t a)
  have id (u : ℝ) : f (ray a b u) = u := by
    simp only [f,ray,map_add,map_smul,smul_eq_mul]
    rw [div_eq_iff (sub_ne_zero.mpr h.symm)]
    ring
  refine ⟨f,?_,fun x => ⟨?_,fun k => ⟨_,k.1,k.2.symm⟩⟩⟩
  · intro x y r
    simp only [f,ray,map_add,map_smul,smul_eq_mul]
    ring
  · rintro ⟨u,k,rfl⟩
    rw [id]
    exact ⟨k,rfl⟩

theorem outside (a b : XYZ) : Pieces Straight (Between a b)ᶜ := by
  obtain ⟨f,h,g⟩ := test_param a b
  let d := fun x => x - ray a b (f x)
  have dx : LinearTest (fun x => (d x).1) := by
    intro x y t
    simp only [d,h x y t]
    simp [ray]; ring
  have dy : LinearTest (fun x => (d x).2.1) := by
    intro x y t
    simp only [d,h x y t]
    simp [ray]; ring
  have dz : LinearTest (fun x => (d x).2.2) := by
    intro x y t
    simp only [d,h x y t]
    simp [ray]; ring
  have m : Between a b = {x | 0 ≤ f x} ∩ {x | f x ≤ 1} ∩ {x | (d x).1 = 0} ∩
      {x | (d x).2.1 = 0} ∩ {x | (d x).2.2 = 0} := by
    ext x
    rw [g,← sub_eq_zero]
    change _ ∧ d x = 0 ↔ _
    simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,mem_inter_iff,mem_ofPred_eq,and_assoc]
  rw [m,compl_inter,compl_inter,compl_inter,compl_inter,
    show {x | 0 ≤ f x}ᶜ = {x | f x < 0} by ext; simp,
    show {x | f x ≤ 1}ᶜ = {x | -f x < -1} by ext; simp]
  exact (((Pieces.cons (h.lt _) (.single (h.neg.lt _))).join dx.zero).join dy.zero).join dz.zero

theorem Wires.out (p : Wires S) : Pieces Straight Sᶜ := by
  induction p with
  | nil =>
    rw [compl_empty]
    exact .single fun _ _ _ _ _ _ => trivial
  | cons q _ ih =>
    obtain ⟨a,b,rfl⟩ := q
    rw [compl_union]
    exact (outside a b).intersect ih (fun _ _ => Straight.inter)

theorem away (p : PL.Polyhedral S) (q : Wires T) : Pieces Straight (S \ T) :=
  ((covered p).mono (Q:=Straight) (fun _ d => d.2)).intersect q.out
    (fun _ _ => Straight.inter)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
