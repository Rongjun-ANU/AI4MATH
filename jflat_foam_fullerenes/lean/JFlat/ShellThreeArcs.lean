/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSector
import JFlat.ShellRibbon

/-! Parametrize a unit link by its three consecutive polygonal arcs,
with the three specified directions at the vertices of the model. -/
namespace JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open Exhaust Cells
open scoped Classical
variable {u v w : Space} {A B C : Set Space} {i j k : ℕ} {F : Space → Space}

private structure SideMap (F : Space → Space) (i j : ℕ) (u v : Space) (A : Set Space) : Prop where
  left : F (spoke i) = u
  right : F (spoke j) = v
  cont : ContinuousOn F (side i j)
  inj : InjOn F (side i j)
  trace : F '' side i j = A

/-- The coordinate of the second endpoint is the affine parameter in
the reference triangle. Rescale it to the interval of a strand. -/
private theorem onSide {f : ℝ → Space} (cf : Continuous f) (inj : InjOn f (Icc (-1) 1))
    (l : f (-1) = u) (r : f 1 = v) (e : f '' Icc (-1) 1 = A)
    (q : Space → ℝ) (cq : Continuous q)
    (coord : ∀ t, q (ray (spoke i) (spoke j) t) = t)
    (match_on : ∀ x ∈ side i j, F x = f (2 * q x - 1)) :
    SideMap F i j u v A := by
  have run (t : ℝ) (m : t ∈ Icc (0:ℝ) 1) :
      F (ray (spoke i) (spoke j) t) = f (2*t - 1) := by
    rw [match_on _ ⟨t,m,rfl⟩,coord]
  have bound (t : ℝ) (m : t ∈ Icc (0:ℝ) 1) : 2*t-1 ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith [m.1],by linarith [m.2]⟩
  have c : Continuous (fun x => f (2 * q x - 1)) := by fun_prop
  refine ⟨?_,?_,c.continuousOn.congr match_on,?_,?_⟩
  · simpa [ray,l] using run 0 ⟨le_rfl,zero_le_one⟩
  · simpa [ray,show (2:ℝ) - 1 = 1 by norm_num,r] using run 1 ⟨zero_le_one,le_rfl⟩
  · rintro _ ⟨s,h,rfl⟩ _ ⟨t,k,rfl⟩ a
    rw [run _ h,run _ k] at a
    exact congrArg _ (show s = t by linarith [inj (bound s h) (bound t k) a])
  rw [← e]
  ext x
  constructor
  · rintro ⟨_,⟨s,h,rfl⟩,rfl⟩
    exact ⟨_,bound _ h,(run _ h).symm⟩
  rintro ⟨t,h,rfl⟩
  have m : (t+1)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [h.1],by linarith [h.2]⟩
  exact ⟨_,⟨_,m,rfl⟩,by rw [run _ m,show 2 * ((t+1)/2) - 1 = t by ring]⟩

private theorem adjacent (a : SideMap F i j u v A) (b : SideMap F j k v w B)
    (meet : ∀ x ∈ A, x ∈ B → x = v)
    {x y : Space} (h : x ∈ side i j) (g : y ∈ side j k) (e : F x = F y) : x = y := by
  have xv := meet _ (a.trace.subset (mem_image_of_mem _ h))
    (b.trace.subset ⟨_,g,e.symm⟩)
  have l : spoke j ∈ side i j := ⟨1,⟨zero_le_one,le_rfl⟩,by simp [ray]⟩
  have r : spoke j ∈ side j k := ⟨0,⟨le_rfl,zero_le_one⟩,by simp [ray]⟩
  exact (a.inj h l (xv.trans a.right.symm)).trans
    (b.inj r g (b.left.trans (xv.symm.trans e)))

private theorem joinSides (a : SideMap F 0 1 u v A) (b : SideMap F 1 2 v w B)
    (c : SideMap F 2 0 w u C)
    (ab : ∀ x ∈ A, x ∈ B → x = v) (bc : ∀ x ∈ B, x ∈ C → x = w)
    (ca : ∀ x ∈ C, x ∈ A → x = u) (h : OnSphere (A ∪ B ∪ C)) :
    ∃ L : Loop, L.map (spoke 0) = u ∧ L.map (spoke 1) = v ∧ L.map (spoke 2) = w ∧
      L.map '' side 0 1 = A ∧ L.map '' side 1 2 = B ∧ L.map '' side 2 0 = C := by
  have closed (i j) : IsClosed (side i j) :=
    (show IsCompact (side i j) from isCompact_Icc.image (by unfold ray; fun_prop)).isClosed
  have cont : ContinuousOn F cycle :=
    (a.cont.union_of_isClosed b.cont (closed _ _) (closed _ _)).union_of_isClosed c.cont
      ((closed _ _).union (closed _ _)) (closed _ _)
  have inj : InjOn F cycle := by
    rintro x ((xA|xB)|xC) y ((yA|yB)|yC) e
    · exact a.inj xA yA e
    · exact adjacent a b ab xA yB e
    · exact (adjacent c a ca yC xA e.symm).symm
    · exact (adjacent a b ab yA xB e.symm).symm
    · exact b.inj xB yB e
    · exact adjacent b c bc xB yC e
    · exact adjacent c a ca xC yA e
    · exact (adjacent b c bc yB xC e.symm).symm
    exact c.inj xC yC e
  have eq : F '' cycle = A ∪ B ∪ C := by
    rw [cycle,image_union,image_union,a.trace,b.trace,c.trace]
  exact ⟨⟨F,cont,inj,fun x p => h _ (eq.subset (mem_image_of_mem _ p))⟩,
    a.left,b.left,c.left,a.trace,b.trace,c.trace⟩

/-- Glue the three parametrizations on the closed sides of the model
triangle. On each common endpoint both prescriptions give the same
value. The intersection hypotheses then imply global injectivity. -/
theorem three_arcs (a : Ports.Line u v A) (b : Ports.Line v w B) (c : Ports.Line w u C)
    (ab : ∀ x ∈ A, x ∈ B → x = v) (bc : ∀ x ∈ B, x ∈ C → x = w)
    (ca : ∀ x ∈ C, x ∈ A → x = u) (h : OnSphere (A ∪ B ∪ C)) :
    ∃ L : Loop, L.map (spoke 0) = u ∧ L.map (spoke 1) = v ∧ L.map (spoke 2) = w ∧
      L.map '' side 0 1 = A ∧ L.map '' side 1 2 = B ∧ L.map '' side 2 0 = C := by
  obtain ⟨f,cf,fi,f₀,f₁,fA⟩ := a.parts.1
  obtain ⟨g,cg,gi,g₀,g₁,gB⟩ := b.parts.1
  obtain ⟨j,cj,ji,j₀,j₁,jC⟩ := c.parts.1
  let F (x : Space) :=
    if x.2.2 = 0 then f (2*x.2.1-1)
    else if x.1 = 0 then g (2*x.2.2-1)
    else j (2*x.1-1)
  have two : (2:ℝ) - 1 = 1 := by norm_num
  refine joinSides (F:=F) ?_ ?_ ?_ ab bc ca h
  · apply onSide cf fi f₀ f₁ fA (fun x => x.2.1) (by fun_prop) (by intro t; simp [ray,spoke])
    rintro _ ⟨t,_,rfl⟩
    simp [F,ray,spoke]
  · apply onSide cg gi g₀ g₁ gB (fun x => x.2.2) (by fun_prop) (by intro t; simp [ray,spoke])
    rintro _ ⟨t,_,rfl⟩
    by_cases e : t = 0
    · simp [F,ray,spoke,e,two,f₁,g₀]
    simp [F,ray,spoke,e]
  apply onSide cj ji j₀ j₁ jC (fun x => x.1) (by fun_prop) (by intro t; simp [ray,spoke])
  rintro _ ⟨t,_,rfl⟩
  by_cases m : 1-t = 0
  · have e : t = 1 := by linarith
    simp [F,ray,spoke,e,two,f₀,j₁]
  by_cases e : t = 0
  · simp [F,ray,spoke,e,two,g₁,j₀]
  simp [F,ray,spoke,e,m]

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice.Atlas
