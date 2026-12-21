import Toroidal.PlanarComplement

/-! Integrating the actual coloring on the triangular dual grid. -/
namespace Toroidal.DevelopedHeights
open Dir Chains HoneycombEuler PhysicalTiles RegionDevelopment
variable {a b : ℤ}

private def primitive (f : ℤ → ℤ) : ℤ → ℤ
  | .ofNat n => ∑ k ∈ Finset.range n, f (k : ℤ)
  | .negSucc n => -(∑ k ∈ Finset.range (n+1), f (-(k : ℤ)-1))

private theorem primitive_step (f : ℤ → ℤ) (x : ℤ) : primitive f (x+1) - primitive f x = f x := by
  cases x with
  | ofNat n =>
    change primitive f (.ofNat (n+1)) - primitive f (.ofNat n) = _
    simp [primitive,Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero => simp [primitive]
    | succ n =>
      change primitive f (.negSucc n) - primitive f (.negSucc (n+1)) = f (.negSucc (n+1))
      rw [show primitive f (.negSucc (n+1)) =
        primitive f (.negSucc n) - f (Int.negSucc (n+1)) by
          dsimp only [primitive]; rw [Finset.sum_range_succ]; push_cast
          rw [show -(↑n+1 : ℤ)-1 = Int.negSucc (n+1) by omega]; ring]
      omega

private theorem int_all (q : ℤ → Prop) (start : q 0) (step : ∀ i, q i ↔ q (i+1)) (i : ℤ) : q i :=
  Int.induction_on i start (fun n => (step n).mp)
    (fun n h => (step (-(n:ℤ)-1)).mpr (by simpa using h))

/-- A closed form on the torus has a single-valued integral primitive on
the universal triangular grid, regardless of its two torus periods. -/
theorem integrate (A : Flux.Form (Hstep a b) (Vstep a b)) :
    ∃ p : Cell → ℤ, (∀ i j : ℤ, p (i+1,j)-p (i,j)=A.P (project a b (i,j))) ∧
      ∀ i j : ℤ, p (i,j+1)-p (i,j)=A.Q (project a b (i,j)) := by
  let p (z : Cell) := primitive (fun i => A.P (project a b (i,0))) z.1 +
    primitive (fun j => A.Q (project a b (z.1,j))) z.2
  have ver (i j : ℤ) : p (i,j+1)-p (i,j)=A.Q (project a b (i,j)) := by
    dsimp only [p]; rw [add_sub_add_left_eq_sub]; apply primitive_step
  refine ⟨p,fun i => int_all (fun j => p (i+1,j)-p (i,j)=A.P (project a b (i,j))) ?_ ?_,ver⟩
  · change primitive _ (i+1) + (0:ℤ) - (primitive _ i + 0) = _
    simp only [add_zero]; apply primitive_step
  · intro j
    have h := A.closed (project a b (i,j))
    rw [show project a b (i,j)+Hstep a b=project a b (i+1,j) by rw [← map_add]; congr 1; ext <;> simp,
      show project a b (i,j)+Vstep a b=project a b (i,j+1) by rw [← map_add]; congr 1; ext <;> simp] at h
    constructor <;> intro eq <;> linarith [ver i j, ver (i+1) j]

/-- Fold the dual triangular lattice by the permutation of its sides given by
the Tait coloring. Each unit side maps to the integral side of its assigned color. -/
theorem height_map (c : Labels a b) (hc : Proper c) :
    ∃ U : Cell → Cell, ∀ z d, U (neighborCenter z d)-U z =
      if d=flat then -delta (c (project a b (anchor z d)) d) else delta (c (project a b (anchor z d)) d) := by
  have scalar (f : Dir → ℤ) (bal : ∀ t : Dir → Dir, Function.Bijective t → f (t flat)+f (t left)+f (t up)=0) :
      ∃ u : Cell → ℤ, ∀ z d, u (neighborCenter z d)-u z =
        if d=flat then -f (c (project a b (anchor z d)) d) else f (c (project a b (anchor z d)) d) := by
    let A := dual c hc (fun _ k => f k) bal
    obtain ⟨p,hor,ver⟩ := integrate A
    refine ⟨p,fun ⟨i,j⟩ d => ?_⟩
    have hx (k l : ℤ) : p (k+1,l)-p (k,l)=f (c (project a b ((k,l)-(0,1))) up) := by
      simpa only [A,dual,map_sub,Vstep] using hor k l
    have hy (k l : ℤ) : p (k,l+1)-p (k,l)=f (c (project a b (k,l)) left) := ver k l
    cases d
    · change p (i+1,j+1)-p (i,j) = -f (c (project a b (i,j)) flat)
      have h := hx i (j+1)
      rw [show ((i,j+1):Cell)-(0,1)=(i,j) by ext <;> simp] at h
      linarith [hy i j,bal _ (hc.A (project a b (i,j)))]
    · simpa [anchor,neighborCenter] using hy i j
    · simpa [anchor,neighborCenter] using hx i j
  obtain ⟨x,hx⟩ := scalar (fun k => (delta k).1) (by decide)
  obtain ⟨y,hy⟩ := scalar (fun k => (delta k).2) (by decide)
  refine ⟨fun z => (x z,y z),fun z d => ?_⟩
  cases d <;> exact Prod.ext (hx _ _) (hy _ _)

/-- Monotone scalar witnesses for each of the three possible straight rows. -/
private def observe : Dir → Cell →+ ℤ
  | flat => -(AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ)
  | left => AddMonoidHom.snd ℤ ℤ
  | up => AddMonoidHom.fst ℤ ℤ

private theorem exposed : ∀ d k, observe d (delta k) ≤ observe d (delta d) ∧
    (observe d (delta k)=observe d (delta d) ↔ k=d) := by decide

def advance (d : Dir) (z : Cell) (n : ℕ) : Cell := z+(n:ℤ) • (neighborCenter 0 d)

theorem advance_succ (d : Dir) (z : Cell) (n : ℕ) :
    advance d z (n+1)=neighborCenter (advance d z n) d := by
  cases d <;> simp [advance,neighborCenter,add_smul,add_assoc]

/-- Equal displacement at the ends of a straight row forces every side
crossed in between to be omitted. This also rules out slits between adjacent
cells of the same displacement and proves discrete row convexity in all three directions. -/
theorem straight_rows (c : Labels a b) (hc : Proper c) :
    ∃ H : Cell → Cell, (∀ z d, H (neighborCenter z d)=H z ↔ c (project a b (anchor z d)) d=d) ∧
      ∀ z d n, H (advance d z n)=H z → ∀ i<n, c (project a b (anchor (advance d z i) d)) d=d := by
  obtain ⟨U,hU⟩ := height_map c hc
  let H (z : Cell) := z-U z
  let test (d : Dir) (z : Cell) := if d=flat then -observe d (H z) else observe d (H z)
  have diff (z : Cell) (d : Dir) : test d (neighborCenter z d)-test d z =
      observe d (delta d)-observe d (delta (c (project a b (anchor z d)) d)) := by
    have s := hU z d
    have ld : H (neighborCenter z d)-H z =
        (neighborCenter z d-z) - (U (neighborCenter z d)-U z) := by dsimp only [H]; abel
    have hd : neighborCenter z d-z = if d=flat then -delta d else delta d := by
      cases d <;> simp [neighborCenter,delta]
    rw [hd,s] at ld
    have h := congrArg (observe d) ld
    by_cases eq : d=flat <;> simp [test,eq,map_sub] at h ⊢ <;> linarith
  have mono (z : Cell) (d : Dir) : Monotone (fun n => test d (advance d z n)) := by
    apply monotone_nat_of_le_succ; intro n
    rw [advance_succ]
    linarith [(exposed d (c (project a b (anchor (advance d z n) d)) d)).1,diff (advance d z n) d]
  refine ⟨H,fun z d => ⟨fun eq => ?_,fun eq => ?_⟩,fun z d n h i hi => ?_⟩
  · have eq' : test d (neighborCenter z d)=test d z := by simp only [test,eq]
    have h := diff z d
    rw [eq',sub_self] at h
    exact (exposed d _).2.mp (by omega)
  · have h := hU z d
    rw [eq] at h
    dsimp only [H]
    have hd : neighborCenter z d-z = if d=flat then -delta d else delta d := by
      cases d <;> simp [neighborCenter,delta]
    rw [sub_eq_iff_eq_add.mp h,sub_eq_iff_eq_add.mp hd]
    abel
  · have z0 : advance d z 0=z := by simp [advance]
    have eq' : test d (advance d z n)=test d (advance d z 0) := by simp only [test,h,z0]
    have b₁ := mono z d (show 0 ≤ i from Nat.zero_le i)
    have b₂ := mono z d (show i+1 ≤ n by omega)
    have b₃ := mono z d (show i ≤ i+1 by omega)
    have t : test d (advance d z (i+1))=test d (advance d z i) := by dsimp only at *; omega
    rw [advance_succ] at t
    have h' := diff (advance d z i) d
    rw [t,sub_self] at h'
    exact (exposed d _).2.mp (by omega)

end Toroidal.DevelopedHeights
