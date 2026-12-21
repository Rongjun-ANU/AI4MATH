/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutRestriction

/-! The middle map on the restricted quotient is characterized by its
closed values with a strip between the two cuts. -/
namespace JFlat.Boundary.Restriction
noncomputable section
open Disk Module
variable {A B C : Boundary} {U V W : Type}
  {i : U → A.Foam} {j : V → B.Foam} {l : W → C.Foam}
  (h : Full i) (k : Full j) (m : Full l) (f : Saddle A B) (g : Saddle B C)

def middle (h : Full i) (k : Full j) (f : Saddle A B) :=
  (equiv k).symm.toLinearMap.comp (f.induced.comp (equiv h).toLinearMap)

theorem commute (v : (A.restrictTo i).State) :
    equiv k (middle h k f v) = f.induced (equiv h v) :=
  (equiv k).apply_symm_apply _

theorem inverse (v : A.State) :
    middle h k f ((equiv h).symm v) = (equiv k).symm (f.induced v) := by
  apply (equiv k).injective
  rw [commute,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem middle_test (u : U) (v : V) :
    (B.restrictTo j).inspect (middle h k f
      ((A.restrictTo i).classOf ((A.restrictTo i).gen u))) v =
    B.closed (f.glue (i u)) (j v) := by
  rw [← pair k]
  change B.inspect (equiv k _) _ = _
  rw [commute,entry,f.induced_class,B.inspect_class]
  simp [Saddle.onFree,Boundary.gen,Finsupp.linearCombination_single,Boundary.close]

theorem unique (p : (A.restrictTo i).State →ₗ[F] (B.restrictTo j).State)
    (a : ∀ u v, (B.restrictTo j).inspect (p
      ((A.restrictTo i).classOf ((A.restrictTo i).gen u))) v =
      B.closed (f.glue (i u)) (j v)) : p = middle h k f := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (A.restrictTo i).radical.mkQ_surjective v
  change p ((A.restrictTo i).classOf x) = middle h k f ((A.restrictTo i).classOf x)
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single u c =>
    have e : Finsupp.single u c = c • (A.restrictTo i).gen u := by simp [gen]
    rw [e,map_smul,map_smul,map_smul]
    exact congrArg (c • ·) ((B.restrictTo j).inspect_injective
      (funext fun v => (a u v).trans (middle_test h k f u v).symm))

theorem range_iff (v : B.State) :
    (equiv k).symm v ∈ LinearMap.range (middle h k f) ↔ v ∈ LinearMap.range f.induced := by
  constructor
  · rintro ⟨x,e⟩
    exact ⟨_,(commute h k f x).symm.trans
      ((congrArg (equiv k) e).trans ((equiv k).apply_symm_apply v))⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,inverse h k f x⟩

theorem kernel :
    (LinearMap.ker g.induced).map (equiv k).symm.toLinearMap = LinearMap.ker (middle k m g) := by
  ext v
  obtain ⟨x,rfl⟩ := (equiv k).symm.surjective v
  rw [Correspondence.image_iff,LinearMap.mem_ker,LinearMap.mem_ker,inverse]
  exact (map_eq_zero_iff _ (equiv m).symm.injective).symm

def cycles := (equiv k).symm.ofSubmodules _ _ (kernel k m g)

abbrev boundaries {A B C : Boundary} (a : A.State →ₗ[F] B.State)
    (b : B.State →ₗ[F] C.State) := (LinearMap.range a).comap (LinearMap.ker b).subtype

theorem edge_map :
    (StateDegree.edges f g).map (cycles k m g).toLinearMap =
      boundaries (middle h k f) (middle k m g) := by
  ext v
  obtain ⟨x,rfl⟩ := (cycles k m g).surjective v
  rw [Correspondence.image_iff]
  exact (range_iff h k f x.val).symm

def homology := Submodule.Quotient.equiv _ _ _ (edge_map h k m f g)

theorem corner {n a b d : ℕ} (e : StateCorner f.induced g.induced n a b d) :
    StateCorner (middle h k f) (middle k m g) n a b d := by
  have rank {A B : Boundary} {U V : Type} {i : U → A.Foam} {j : V → B.Foam}
      (x : Full i) (y : Full j) (s : Saddle A B) :
      finrank F (LinearMap.range (middle x y s)) = finrank F (LinearMap.range s.induced) :=
    transported_rank (equiv x).symm.surjective (equiv y).symm.bijective
      (LinearMap.ext (inverse x y s))
  refine ⟨(equiv k).finrank_eq.trans e.1,(rank h k f).trans e.2.1,
    (rank k m g).trans e.2.2.1,?_,(homology h k m f g).finrank_eq.symm.trans e.2.2.2.2⟩
  apply LinearMap.ext
  intro v
  apply (equiv m).injective
  rw [LinearMap.comp_apply,commute,commute,← LinearMap.comp_apply,e.2.2.2.1,
    LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

def ProfileAt {A B C : Boundary} (wt : StateDegree B) (a : A.State →ₗ[F] B.State)
    (b : B.State →ₗ[F] C.State) (ds : Array ℤ) :=
  ∃ z : Vec ds.size →ₗ[F] LinearMap.ker b,
    Function.Bijective ((boundaries a b).mkQ.comp z) ∧
    ∀ j : Fin ds.size, (z ((Pi.basisFun F (Fin ds.size)) j)).val ∈ wt.piece ds[j.val]!

theorem profile {wt : StateDegree B} {ds : Array ℤ} (e : wt.Cycles f g ds) :
    ProfileAt (grading j wt) (middle h k f) (middle k m g) ds := by
  obtain ⟨z,bij,t⟩ := e
  exact ⟨(cycles k m g).toLinearMap.comp z,(homology h k m f g).bijective.comp bij,
    fun u => homogeneous k (t u)⟩

end
end JFlat.Boundary.Restriction
