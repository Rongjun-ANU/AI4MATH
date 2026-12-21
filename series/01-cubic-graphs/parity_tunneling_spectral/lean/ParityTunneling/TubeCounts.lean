import ParityTunneling.FiveFold

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Unsigned recurrences on the closed tubes. The induction extends inequalities
and equalities on cap rows through the actual list of legal belt fillings. -/
namespace ParityTunneling.TubeCounts
open Tait.Nanotube Tait.Nanotube.Connectivity

def closed (w L : Nat) (sector : Word → Bool) : Int :=
  Int.ofNat (closedCodes w L sector).length

private def row (L : Nat) (v : Word) : Int := Int.ofNat (codes L v).length
private def sumAt (ps : List Tile) (a : Word → Int) := (ps.map fun p => a p.upper).sum

private theorem count_glue (ps : List Tile) (tails : Word → List Code) :
    Int.ofNat (ps.flatMap (fun p => (tails p.upper).map (p :: ·))).length =
      sumAt ps (fun v => Int.ofNat (tails v).length) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simpa [sumAt,List.flatMap_cons] using ih

private theorem advance (L : Nat) (v : Word) :
    row (L+1) v = sumAt (beltTiles (L%2==0) v) (row L) := count_glue _ _
private theorem finish (w L : Nat) (sector : Word → Bool) :
    closed w L sector = sumAt (ends w sector) (row L) := count_glue _ _

private theorem linear (ps : List Tile) (a b c : Word → Int) (u v : Int)
    (h : ∀ p ∈ ps, a p.upper = u*b p.upper + v*c p.upper) :
    sumAt ps a = u*sumAt ps b + v*sumAt ps c := by
  induction ps with
  | nil => simp [sumAt]
  | cons p ps ih =>
    have head := h p (by simp)
    have tail := ih (fun q hq => h q (by simp [hq]))
    simp only [sumAt,List.map_cons,List.sum_cons,Int.mul_add] at tail ⊢
    omega

private theorem monotone (ps : List Tile) (a b : Word → Int) (u : Int)
    (h : ∀ p ∈ ps, u*b p.upper ≤ a p.upper) : u*sumAt ps b ≤ sumAt ps a := by
  induction ps with
  | nil => simp [sumAt]
  | cons p ps ih =>
    have head := h p (by simp)
    have tail := ih (fun q hq => h q (by simp [hq]))
    simp only [sumAt,List.map_cons,List.sum_cons,Int.mul_add] at tail ⊢
    omega

private def cuts (w : Nat) (sector : Word → Bool) := (words w).filter sector
private def stays (w : Nat) (sector : Word → Bool) :=
  (ends w sector).all (fun p => (cuts w sector).any (fun u => decide (u = p.upper))) &&
  (cuts w sector).all (fun v => [false,true].all (fun f =>
    (beltTiles f v).all fun p => (cuts w sector).any (fun u => decide (u = p.upper))))

private theorem present {xs : List Word} {v : Word} (h : xs.any (fun u => decide (u=v))=true) :
    v∈xs := by
  obtain ⟨u,hu,eq⟩ := List.any_eq_true.mp h
  exact (of_decide_eq_true eq : u=v) ▸ hu

private theorem south {w s} (h : stays w s=true) {p} (hp : p∈ends w s) :
    p.upper ∈ cuts w s := by
  simp only [stays,Bool.and_eq_true] at h
  have a := List.all_eq_true.mp h.1 p hp
  exact present a

private theorem inward {w s} (h : stays w s=true) {v} (hv : v∈cuts w s)
    (f : Bool) {p} (hp : p∈beltTiles f v) : p.upper ∈ cuts w s := by
  simp only [stays,Bool.and_eq_true] at h
  have a := List.all_eq_true.mp h.2 v hv
  have b := List.all_eq_true.mp a f (by cases f <;> simp)
  exact present (List.all_eq_true.mp b p hp)

private theorem propagate {w s} (hs : stays w s=true) (a b c : Nat) (u v : Int)
    (ha : a%2=b%2) (hb : a%2=c%2)
    (base : ∀ x ∈ cuts w s, row a x = u*row b x + v*row c x) (L : Nat) :
    closed w (a+L) s = u*closed w (b+L) s + v*closed w (c+L) s := by
  have rows (n : Nat) : ∀ x ∈ cuts w s, row (a+n) x = u*row (b+n) x + v*row (c+n) x := by
    induction n with
    | zero => exact base
    | succ n ih =>
      intro x hx
      simp only [Nat.add_succ,advance]
      rw [show (b+n)%2=(a+n)%2 by omega,show (c+n)%2=(a+n)%2 by omega]
      exact linear _ _ _ _ _ _ (fun p hp => ih _ (inward hs hx _ hp))
  simp only [finish]
  exact linear _ _ _ _ _ _ (fun p hp => rows L _ (south hs hp))

private theorem five_stays : stays 5 FiveFold.majorityRed=true := by native_decide
private theorem six_stays : stays 6 Sector.balanced.accepts=true := by native_decide

/-- The total unsigned red-majority count on the same complete list used
for the signed character. Adding two belts has trace 28 and determinant 16. -/
theorem five_recurrence (L : Nat) :
    closed 5 (L+4) FiveFold.majorityRed =
      28*closed 5 (L+2) FiveFold.majorityRed - 16*closed 5 L FiveFold.majorityRed := by
  have base : (cuts 5 FiveFold.majorityRed).all (fun x => decide
    (row 4 x = 28*row 2 x + (-16)*row 0 x))=true := by native_decide
  have h := propagate five_stays 4 2 0 28 (-16) rfl rfl
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp base x hx)) L
  rw [Nat.add_comm 4 L,Nat.add_comm 2 L,Nat.zero_add] at h
  omega

/-- The factor-20 certificate applies to actual capped and closed balanced
colorings at every length, including both length parities. -/
theorem balanced_growth (L : Nat) :
    20*closed 6 L Sector.balanced.accepts ≤ closed 6 (L+2) Sector.balanced.accepts := by
  have base : (cuts 6 Sector.balanced.accepts).all (fun x => decide
    (20*row 0 x ≤ row 2 x))=true := by native_decide
  have rows (n : Nat) : ∀ x ∈ cuts 6 Sector.balanced.accepts, 20*row n x ≤ row (n+2) x := by
    induction n with
    | zero => exact fun x hx => of_decide_eq_true (List.all_eq_true.mp base x hx)
    | succ n ih =>
      intro x hx
      rw [show n+1+2=n+2+1 by omega,advance (n+2),advance n,show (n+2)%2=n%2 by omega]
      exact monotone _ _ _ _ (fun p hp => ih _ (inward six_stays hx _ hp))
  rw [finish,finish]
  exact monotone _ _ _ _ (fun p hp => rows L _ (south six_stays hp))

theorem five_initial :
    (closed 5 1 FiveFold.majorityRed,closed 5 2 FiveFold.majorityRed,
     closed 5 3 FiveFold.majorityRed,closed 5 4 FiveFold.majorityRed) = (20,80,400,2080) := by
  native_decide

private theorem nonbalanced_double (s : Sector) (hs : s=.monochromatic ∨ s=.twoColors)
    (L : Nat) : closed 6 (L+2) s.accepts = 4*closed 6 L s.accepts := by
  have stable : stays 6 s.accepts = true := by rcases hs with rfl|rfl <;> native_decide
  have base : (cuts 6 s.accepts).all (fun x => decide (row 2 x = 4*row 0 x))=true := by
    rcases hs with rfl|rfl <;> native_decide
  have h := propagate stable 2 0 0 4 0 rfl rfl
    (fun x hx => by simpa using of_decide_eq_true (List.all_eq_true.mp base x hx)) L
  simpa [Nat.add_comm] using h

/-- Exact numbers of labeled closed colorings. Fixing all three color names
at a vertex removes the factor six in each sector. -/
theorem nonbalanced_sizes (L : Nat) :
    closed 6 L Sector.monochromatic.accepts = 12*2^L ∧
    closed 6 L Sector.twoColors.accepts = 36*2^L := by
  have step (s : Sector) (hs : s=.monochromatic ∨ s=.twoColors) (a : Int)
      (h0 : closed 6 0 s.accepts=a) (h1 : closed 6 1 s.accepts=a*2) :
      ∀ n : Nat, closed 6 n s.accepts = a*2^n ∧ closed 6 (n+1) s.accepts = a*2^(n+1) := by
    intro n
    induction n with
    | zero => simpa using And.intro h0 h1
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      rw [nonbalanced_double s hs n,ih.1,Int.pow_succ,Int.pow_succ]
      rw [Int.mul_comm 4 (a*2^n)]
      simp only [Int.mul_assoc]
      rfl
  exact ⟨(step _ (Or.inl rfl) 12 (by native_decide) (by native_decide) L).1,
    (step _ (Or.inr rfl) 36 (by native_decide) (by native_decide) L).1⟩

/-- At every k ≥ 4 the balanced labeled sector contains more colorings
than both nonbalanced sectors combined. -/
theorem balanced_larger (L : Nat) (hL : 3≤L) :
    closed 6 L Sector.monochromatic.accepts + closed 6 L Sector.twoColors.accepts <
      closed 6 L Sector.balanced.accepts := by
  have bound : ∀ n : Nat, 48*2^(n+3) < closed 6 (n+3) Sector.balanced.accepts ∧
      48*2^(n+4) < closed 6 (n+4) Sector.balanced.accepts := by
    intro n
    induction n with
    | zero => native_decide
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have h := balanced_growth (n+3)
      have pos : 0 ≤ (2:Int)^(n+3) := Int.pow_nonneg (by decide)
      change 48*2^(n+3+2) < closed 6 (n+3+2) Sector.balanced.accepts
      rw [Int.pow_add]
      omega
  obtain ⟨m,t⟩ := nonbalanced_sizes L
  rw [m,t]
  have h := (bound (L-3)).1
  rw [show L-3+3=L by omega] at h
  omega

end ParityTunneling.TubeCounts
