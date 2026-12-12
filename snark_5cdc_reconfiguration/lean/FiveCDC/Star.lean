-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Expansion

namespace FiveCDC
variable {E : Type} {G : Code E} {p : Port → E} {A : Lab E}

def colAt (p : Port → E) (A : Lab E) (i : Col) : Bits Port := fun a => A i (p a)
def patternB (i : Col) (a : Port) : Bool := decide (i.val < 3 ∧ i.val ≠ a.val)
def Frame (p : Port → E) (A : Lab E) (σ : Equiv.Perm Col) :=
  ∀ i a, A (σ i) (p a) = patternB i a

private theorem count_bits (f : Bits Col) :
    (Finset.univ.filter fun i => f i = true).card = ∑ i, (f i).toNat := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by cases f i <;> rfl

private theorem common (x y z : Bits Col) (hx : Two x) (hy : Two y) (hz : Two z)
    (h : ∀ i, (x i ^^ y i ^^ z i) = false) :
    ∃ i, x i = true ∧ y i = true ∧ z i = false := by
  have q : ∑ i, ((x i).toNat + (y i).toNat) =
      ∑ i, ((z i).toNat + ((x i && y i).toNat + (x i && y i).toNat)) := by
    exact Finset.sum_congr rfl fun i _ =>
      (show ∀ a b c : Bool, (a ^^ b ^^ c) = false →
        a.toNat + b.toNat = c.toNat + ((a && b).toNat + (a && b).toNat)
        by decide) _ _ _ (h i)
  simp only [Finset.sum_add_distrib] at q
  have one : (Finset.univ.filter fun i => (x i && y i) = true).card = 1 := by
    rw [count_bits (fun i => x i && y i)]
    unfold Two at *
    omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp one
  have hi' := (Finset.mem_filter.mp (hi.symm ▸ Finset.mem_singleton_self i :
    i ∈ Finset.univ.filter fun i => (x i && y i) = true)).2
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp hi'
  exact ⟨i,a,b, by simpa [a,b] using h i⟩

theorem frame_exists (s : Star G p) (v : Valid G A) :
    ∃ σ, Frame p A σ := by
  let x : Bits Col := fun i => A i (p 0)
  let y : Bits Col := fun i => A i (p 1)
  let z : Bits Col := fun i => A i (p 2)
  have h (i : Col) : (x i ^^ y i ^^ z i) = false := s _ (v.1 i)
  have hx : Two x := v.2 _
  have hy : Two y := v.2 _
  have hz : Two z := v.2 _
  obtain ⟨a,ay,az,ax⟩ := common y z x hy hz hx (fun i => by
    simpa only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm] using h i)
  obtain ⟨b,bx,bz,by'⟩ := common x z y hx hz hy (fun i => by
    simpa only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm] using h i)
  obtain ⟨c,cx,cy,cz⟩ := common x y z hx hy hz h
  let noneB : Bits Col := fun i => !(x i || y i || z i)
  have q : ∑ i, ((x i).toNat + (y i).toNat + (z i).toNat +
      ((noneB i).toNat + (noneB i).toNat)) = ∑ _ : Col, (2 : ℕ) := by
    exact Finset.sum_congr rfl fun i _ =>
      (show ∀ a b c : Bool, (a ^^ b ^^ c) = false →
        a.toNat + b.toNat + c.toNat + ((!(a || b || c)).toNat + (!(a || b || c)).toNat) = 2
        by decide) _ _ _ (h i)
  have two : (Finset.univ.filter fun i => noneB i = true).card = 2 := by
    rw [count_bits]
    rw [show (∑ _ : Col, (2 : ℕ)) = 10 by decide +kernel] at q
    simp only [Finset.sum_add_distrib] at q
    unfold Two at hx hy hz
    omega
  obtain ⟨d,e,de,ds⟩ := Finset.card_eq_two.mp two
  have off (i : Col) (hi : i ∈ ({d,e} : Finset Col)) : x i = false ∧ y i = false ∧ z i = false := by
    rw [← ds] at hi
    simpa [noneB,and_assoc] using (Finset.mem_filter.mp hi).2
  obtain ⟨dx,dy,dz⟩ := off d (by simp)
  obtain ⟨ex,ey,ez⟩ := off e (by simp)
  let f (i : Col) := match i.val with
    | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
  have inj : Function.Injective f := by
    have ab : a ≠ b := by intro eq; rw [eq,bx] at ax; contradiction
    have ac : a ≠ c := by intro eq; rw [eq,cx] at ax; contradiction
    have ad : a ≠ d := by intro eq; rw [eq,dy] at ay; contradiction
    have ae : a ≠ e := by intro eq; rw [eq,ey] at ay; contradiction
    have bc : b ≠ c := by intro eq; rw [eq,cy] at by'; contradiction
    have bd : b ≠ d := by intro eq; rw [eq,dx] at bx; contradiction
    have be : b ≠ e := by intro eq; rw [eq,ex] at bx; contradiction
    have cd : c ≠ d := by intro eq; rw [eq,dx] at cx; contradiction
    have ce : c ≠ e := by intro eq; rw [eq,ex] at cx; contradiction
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,ab,ac,ad,ae,bc,bd,be,cd,ce,de,
      Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm ae,Ne.symm bc,Ne.symm bd,Ne.symm be,
      Ne.symm cd,Ne.symm ce,Ne.symm de]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩),?_⟩
  intro i k
  change A (f i) (p k) = patternB i k
  fin_cases i <;> fin_cases k <;> first
    | exact ax | exact ay | exact az | exact bx | exact by' | exact bz
    | exact cx | exact cy | exact cz | exact dx | exact dy | exact dz
    | exact ex | exact ey | exact ez

def Covered (G : Code E) := ∀ e, ∃ q, Star G q ∧ ∃ a, q a = e

theorem free (cov : Covered G) (n : NoFour G) (v : Valid G A) :
    Function.Injective A := by
  intro i j eq
  obtain ⟨e,he⟩ := witness (n A v i)
  obtain ⟨q,s,a,rfl⟩ := cov e
  obtain ⟨σ,h⟩ := frame_exists s v
  obtain ⟨u,rfl⟩ := σ.surjective i
  obtain ⟨w,rfl⟩ := σ.surjective j
  rw [h] at he
  have same (b : Port) : patternB u b = patternB w b := by rw [← h,← h,eq]
  exact congrArg σ ((show ∀ i j : Col, ∀ k : Port, patternB i k = true →
    (∀ t, patternB i t = patternB j t) → i = j by decide) u w a he same)

end FiveCDC
