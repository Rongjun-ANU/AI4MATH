/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RankTransport

/-! The exact rank of a graded piece can be witnessed by a finite
square pairing of individual generators against individual testers.
No finite enumeration of the generator class is needed. -/
namespace JFlat.Disk.StateDegree
noncomputable section
open Set Module Submodule Matrix
open scoped Classical
variable {A : Boundary} (g : StateDegree A) (d : ℤ) {I J : Type}

abbrev Homogeneous := {x : A.Foam // g.wt x = d}

def raw (x : g.Homogeneous d) := A.classOf (A.gen x.val)

def asState (x : g.Homogeneous d) : g.piece d :=
  ⟨g.raw d x,subset_span ⟨x,rfl⟩⟩

def testOn (y : g.Homogeneous (-d)) : g.piece d →ₗ[F] F :=
  ((LinearMap.proj y.val).comp A.inspect).domRestrict _

def restrictTo (y : I → g.Homogeneous (-d)) : g.piece d →ₗ[F] (I → F) :=
  LinearMap.pi (fun i => g.testOn d (y i))

def block (x : J → g.Homogeneous d) (y : I → g.Homogeneous (-d)) : Matrix I J F :=
  Matrix.of fun i j => A.closed (x j).val (y i).val

theorem column (x : J → g.Homogeneous d) (y : I → g.Homogeneous (-d)) (j : J) :
    (g.block d x y).col j = g.restrictTo d y (g.asState d (x j)) := by
  funext i
  exact (congrFun (A.close_gen (x j).val) (y i).val).symm

theorem rank_bound [FiniteDimensional F (g.piece d)] [Fintype I] [Fintype J]
    (x : J → g.Homogeneous d) (y : I → g.Homogeneous (-d)) :
    (g.block d x y).rank ≤ finrank F (g.piece d) := by
  rw [rank_eq_finrank_span_cols]
  have bound := LinearMap.finrank_range_le (g.restrictTo d y)
  refine le_trans ?_ bound
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨_,(g.column d x y j).symm⟩

theorem separate (u v : g.piece d) (e : ∀ y, g.testOn d y u = g.testOn d y v) : u = v := by
  apply Subtype.ext
  apply A.inspect_injective
  have h (w : g.piece d) : g.project d w.val = w.val := by
    rw [g.projection d w.property,ite_eq_left rfl]
  funext y
  rw [← h u,← h v,g.read,g.read]
  split
  · rename_i t
    exact e ⟨y,by omega⟩
  · rfl

def rep {X Y : Type} (f : X → Y) (z : range f) := z.property.choose

theorem sample_rank [FiniteDimensional F (g.piece d)] (n : ℕ) (e : finrank F (g.piece d) = n) :
    ∃ (x : Fin n → g.Homogeneous d) (y : Fin n → g.Homogeneous (-d)),
      (g.block d x y).rank = n := by
  let _ := Module.finite_of_finite F (M:=g.piece d)
  let _ := Module.finite_of_finite F (M:=g.piece d →ₗ[F] F)
  let S := range (g.asState d)
  let T := range (g.testOn d)
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite T
  let x : S → g.Homogeneous d := rep (g.asState d)
  let y : T → g.Homogeneous (-d) := rep (g.testOn d)
  let M := g.block d x y
  let f := g.restrictTo d y
  have inj : Function.Injective f := by
    intro u v h
    apply g.separate d u v
    intro b
    let i : T := ⟨_,mem_range_self b⟩
    have eq : g.testOn d (y i) = g.testOn d b := i.property.choose_spec
    rw [← eq]
    exact congrFun h i
  have im : span F (range M.col) = LinearMap.range f := by
    let z := LinearMap.pi (fun i : T => (LinearMap.proj (y i).val).comp A.inspect)
    change _ = LinearMap.range (z.domRestrict (g.piece d))
    rw [LinearMap.range_domRestrict]
    change _ = (span F (range (g.raw d))).map z
    rw [map_span]
    apply congrArg (span F)
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨x i,rfl⟩,(g.column d x y i).symm⟩
    · rintro ⟨_,⟨b,rfl⟩,rfl⟩
      let i : S := ⟨_,mem_range_self b⟩
      have eq : g.asState d (x i) = g.asState d b := i.property.choose_spec
      exact ⟨i,(g.column d x y i).trans (congrArg f eq)⟩
  have rank : M.rank = n := by
    rw [rank_eq_finrank_span_cols,im,LinearMap.finrank_range_of_inj inj,e]
  obtain ⟨r,s,full⟩ := Samples.minor M n rank
  exact ⟨x ∘ s,y ∘ r,full⟩

end
end JFlat.Disk.StateDegree
