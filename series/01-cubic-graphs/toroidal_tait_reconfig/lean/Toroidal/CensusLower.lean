import Toroidal.Threshold

namespace Toroidal.Census

/-- The three oriented port counts must lie in these residue classes. The
second candidate is needed because endpoint counts may equal the entire order. -/
private def residues (k n : ℤ) : List ℤ :=
  let r := n%k
  if r=0 then [0,k] else [r]

private theorem in_residues {k n x t : ℤ} (kp : 0<k) (lo : 0≤x) (hi : x≤k)
    (cong : n-x=k*t) : x ∈ residues k n := by
  have id : n=x+k*t := by omega
  unfold residues; rw [id,Int.add_mul_emod_self_left]
  rcases hi.eq_or_lt with rfl|lt
  · simp
  · rw [Int.emod_eq_of_lt lo lt]; by_cases h : x=0 <;> simp [h]

def candidate (k m δ X Y Z : ℤ) : Bool := decide (
  0≤X+δ ∧ 0≤Y-δ ∧ 0≤Z-δ ∧ m≤2*X+δ ∧ m≤2*Y-δ ∧ m≤2*Z-δ ∧
  X*Z+Y*Z+X*Y-X*δ=k*m)

def smaller (a b : ℤ) (n : ℕ) (ia is_ : ℤ) : Bool :=
  let k := normSq a b
  (List.range n).any fun m => decide (0<m ∧ 2*m<n) &&
    (List.range (2*m+1)).any fun j =>
      let δ : ℤ := (j:ℤ)-m
      (List.range (k.toNat+1)).any fun x =>
        (residues k (ia*b*x)).any fun Z =>
          (residues k (is_*a*(δ-Z))).any fun Y => candidate k m δ x Y Z

theorem sound_lower {a b : ℕ} (ab : b<a) (hb : 0<b) (cop : IsCoprime (a:ℤ) (b:ℤ))
    (n : ℕ) (ia is_ qa qs : ℤ)
    (ia_ok : (a:ℤ)*ia=1+normSq a b*qa)
    (is_ok : ((a:ℤ)+b)*is_=1+normSq a b*qs)
    (check : smaller a b n ia is_=false) : n≤canonicalBeta a b := by
  classical
  by_contra! bad
  obtain ⟨w,esc,_⟩ := disk_budget ab hb cop
  obtain ⟨c,hc,eq⟩ := exists_minimizer esc
  letI := finiteCells (by exact_mod_cast ab) (by exact_mod_cast hb) cop
  obtain ⟨I⟩ := integral_period (by exact_mod_cast ab) (by exact_mod_cast hb) cop c hc.1
  let k := normSq a b
  have kp : 0<k := by have := hb.trans ab; dsimp [k,normSq]; positivity
  let m := I.p*I.t-I.q*I.r
  have N : nBranch c=2*m := I.twice_det
  have P := escape_positive cop c hc.1 hc.2
  have nc := cost_eq_count c
  rw [eq] at nc
  let δ := I.dl-I.du
  obtain ⟨a0,x0,y0,d0,v0,z0⟩ := I.nonneg
  have bounds := I.limits
  have md := abs_le.mp I.D.1
  have J : -m ≤ δ ∧ δ ≤ m := by dsimp [δ]; omega
  have eqZ : (b:ℤ)*I.hl-a*I.vu=k*(I.r-I.t) := by
    dsimp [k,normSq]; linear_combination -(b:ℤ)*I.w11+b*I.w12-(a:ℤ)*I.w21+a*I.w22
  have eqY : ((a:ℤ)+b)*I.dl+(a:ℤ)*(I.vu-δ)=k*I.t := by
    dsimp [k,normSq,δ]; linear_combination -(b:ℤ)*I.w12-(a:ℤ)*I.w22
  change (a:ℤ)*ia=1+k*qa at ia_ok
  change ((a:ℤ)+b)*is_=1+k*qs at is_ok
  have resZ : I.vu ∈ residues k (ia*b*I.hl) := in_residues (t:=ia*(I.r-I.t)+qa*I.vu)
    kp z0 bounds.2.2 (by linear_combination ia*eqZ+I.vu*ia_ok)
  have resY : I.dl ∈ residues k (is_*a*(δ-I.vu)) := in_residues (t:=qs*I.dl-is_*I.t)
    kp y0 bounds.2.1 (by linear_combination -is_*eqY+I.dl*is_ok)
  have area : I.hl*I.vu+I.dl*I.vu+I.hl*I.dl-I.hl*δ = k*m := calc
    _ = (I.hl+I.dl)*(I.vu+I.du)-I.dl*I.du := by dsimp [δ]; ring
    _ = _ := by rw [← I.w11,← I.w22,← I.w12,← I.w21]; dsimp [k,m,normSq]; ring
  have test : candidate k m δ I.hl I.dl I.vu=true := by
    apply decide_eq_true
    obtain ⟨d,v⟩ := I.balance
    have h1 := I.H.2; have h2 := I.D.2; have h3 := I.V.2
    dsimp [δ] at *; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,area⟩
  have found : smaller a b n ia is_=true := by
    unfold smaller
    apply List.any_eq_true.mpr
    refine ⟨m.toNat,List.mem_range.mpr (by omega),Bool.and_eq_true_iff.mpr ⟨by simp; omega,?_⟩⟩
    apply List.any_eq_true.mpr
    refine ⟨(δ+m).toNat,List.mem_range.mpr (by omega),?_⟩
    apply List.any_eq_true.mpr
    refine ⟨I.hl.toNat,List.mem_range.mpr (by dsimp [k] at *; omega),?_⟩
    have hm : (m.toNat:ℤ)=m := by omega
    have hj : ((δ+m).toNat:ℤ)-m=δ := by omega
    have xx : (I.hl.toNat:ℤ)=I.hl := by omega
    simp only [hm,hj,xx]
    exact List.any_eq_true.mpr ⟨I.vu,resZ,List.any_eq_true.mpr ⟨I.dl,resY,test⟩⟩
  rw [check] at found
  contradiction

end Toroidal.Census
