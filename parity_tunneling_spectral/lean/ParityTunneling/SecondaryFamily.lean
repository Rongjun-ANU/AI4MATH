import ParityTunneling.SecondaryCosts

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Thresholds of the actual Kempe class quotients of the two additional
protected families, and the limits of their tunneling gaps per vertex. -/
namespace ParityTunneling.SecondaryGraph
open Tait Tait.Truncation ProtectedIterates SecondarySeeds
open Tait.Nanotube.Connectivity (Path)
open ProtectedQuotient (pathMap restrict_path residueAt)
private theorem path_model {X I : Type} (f : X → I) (onto : Function.Surjective f)
    {R : X → X → Prop} {S : I → I → Prop}
    (free : ∀ x y, f x=f y → Path R x y)
    (project : ∀ x y, f x≠f y → R x y → S (f x) (f y))
    (realize : ∀ i j, i≠j → S i j → ∃ x y, f x=i ∧ f y=j ∧ R x y) (x y : X) :
    Path R x y ↔ Path S (f x) (f y) := by
  constructor
  · apply pathMap f
    intro a b h
    by_cases eq : f a=f b
    · rw [eq]; exact .refl _
    · exact .edge (project a b eq h)
  · have recover {i j} (p : Path S i j) : ∀ a c, f a=i → f c=j → Path R a c := by
      induction p with
      | refl => exact fun _ _ h g => free _ _ (h.trans g.symm)
      | @edge i j h =>
        intro a c ha hc
        by_cases eq : i=j
        · exact free _ _ (ha.trans (eq.trans hc.symm))
        · obtain ⟨u,v,hu,hv,e⟩ := realize i j eq h
          exact .trans (free a u (ha.trans hu.symm)) (.trans (.edge e) (free v c (hv.trans hc.symm)))
      | symm _ ih => exact fun _ _ ha hc => .symm (ih _ _ hc ha)
      | @trans i j l _ _ ih jh =>
        obtain ⟨z,hz⟩ := onto j
        exact fun a c ha hc => .trans (ih a z ha hz) (jh z c hz hc)
    exact fun p => recover p x y rfl rfl

private def namedEdge (b : Bool) (m k : Nat) (within : Bool) (x y : Coloring (A b m).graph) :=
  cost (A b m).graph x y≤k ∧ (within=true → residueAt (A b m) x=residueAt (A b m) y)
private def seedEdge (b : Bool) (m k : Nat) (within : Bool) (i j : Idx b) :=
  Step b m k i j ∧ (within=true → side i=side j)
private theorem reachable (b : Bool) (m k : Nat) (w : Bool) (x y : Coloring (A b m).graph) :
    Path (namedEdge b m k w) x y ↔ Path (seedEdge b m k w) (mark b m x) (mark b m y) := by
  apply path_model (mark b m) (mark_onto b m)
  · intro a c eq
    exact pathMap id (fun h => .edge ⟨h ▸ Nat.zero_le _,fun _ => free_parity b m h⟩)
      (free_fiber b m a c eq)
  · intro a c ne h
    exact ⟨cost_step b m k a c ne h.1,fun w => (parity_iff b m a c).mp (h.2 w)⟩
  · intro i j ne h
    obtain ⟨a,c,ha,hc,edge⟩ := realize_step b m k ne h.1
    exact ⟨a,c,ha,hc,edge,fun hw => (parity_iff b m a c).mpr (by rw [ha,hc]; exact h.2 hw)⟩
private theorem fixed_iff {X : Type} {R : X → X → Prop} {f : X → Nat} {x y : X} :
    Path (fun a b => R a b ∧ f a=f x ∧ f b=f x) x y ↔ Path (fun a b => R a b ∧ f a=f b) x y := by
  constructor
  · exact pathMap id (fun e => .edge ⟨e.1,e.2.1.trans e.2.2.symm⟩)
  · exact fun p => (restrict_path p).2 _ rfl
private theorem global_eq (b : Bool) (m k : Nat) :
    ProtectedThresholds.Global (A b m) k ↔ Global b m k := by
  have reach (x y) := reachable b m k false x y
  have named : namedEdge b m k false=(fun x y => cost (A b m).graph x y≤k) := by
    funext x y; simp [namedEdge]
  have seed : seedEdge b m k false=Step b m k := by funext i j; simp [seedEdge]
  rw [named,seed] at reach
  constructor
  · intro raw i j
    obtain ⟨x,rfl⟩ := mark_onto b m i
    obtain ⟨y,rfl⟩ := mark_onto b m j
    exact (reach x y).mp (raw x y)
  · exact fun h x y => (reach x y).mpr (h _ _)
private theorem within_eq (b : Bool) (m k : Nat) :
    ProtectedThresholds.Within (A b m) k ↔ Within b m k := by
  have reach (x y) := reachable b m k true x y
  have named : namedEdge b m k true=(fun x y => cost (A b m).graph x y≤k ∧
      residueAt (A b m) x=residueAt (A b m) y) := by funext x y; simp [namedEdge]
  have seed : seedEdge b m k true=(fun i j => Step b m k i j ∧ side i=side j) := by
    funext i j; simp [seedEdge]
  rw [named,seed] at reach
  constructor
  · intro raw i j same
    obtain ⟨x,rfl⟩ := mark_onto b m i
    obtain ⟨y,rfl⟩ := mark_onto b m j
    exact fixed_iff.mpr ((reach x y).mp (fixed_iff.mp (raw x y ((parity_iff b m x y).mpr same))))
  · intro h x y same
    exact fixed_iff.mpr ((reach x y).mpr (fixed_iff.mp (h _ _ ((parity_iff b m x y).mp same))))
private theorem transport_least {P Q : Nat → Prop} {n : Nat} (h : ∀ k, P k ↔ Q k)
    (q : LeastAt Q n) : LeastAt P n :=
  ⟨(h n).mpr q.1,fun k hk p => q.2 k hk ((h k).mp p)⟩

theorem global_threshold (b : Bool) (m : Nat) : LeastAt (ProtectedQuotient.globalAt (A b m)) 4 :=
  transport_least (fun k => (ProtectedQuotient.global_iff _ k).trans (global_eq b m k))
    (SecondarySeeds.global_threshold b m)
theorem within_threshold (b : Bool) (m : Nat) (hm : 2≤m) :
    LeastAt (ProtectedQuotient.withinAt (A b m) (free_parity b m)) (target b m) :=
  transport_least (fun k => (ProtectedQuotient.within_iff _ _ k).trans (within_eq b m k))
    (SecondarySeeds.within_threshold b hm)
noncomputable def threshold (P : Nat → Prop) := sInf {k | P k}
private theorem threshold_eq {P : Nat → Prop} {n : Nat} (h : LeastAt P n) : threshold P=n :=
  IsLeast.csInf_eq (s:={k | P k}) ⟨h.1,fun k hk => Nat.le_of_not_gt (fun lt => h.2 k lt hk)⟩
theorem within_slope (b : Bool) : Filter.Tendsto (fun m : Nat =>
    (threshold (ProtectedQuotient.withinAt (A b m) (free_parity b m)) : ℝ)/(A b m).graph.vertices.length)
    Filter.atTop (nhds ((lead b : ℝ)/(expanding b : ℝ))) := by
  refine (SecondarySeeds.limiting_slope b).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  rw [threshold_eq (within_threshold b m hm),order]; push_cast; rfl
theorem tunneling_slope (b : Bool) : Filter.Tendsto (fun m : Nat =>
    ((threshold (ProtectedQuotient.withinAt (A b m) (free_parity b m)) : ℝ) -
      (threshold (ProtectedQuotient.globalAt (A b m)) : ℝ))/(A b m).graph.vertices.length)
    Filter.atTop (nhds ((lead b : ℝ)/(expanding b : ℝ))) := by
  have grows : Filter.Tendsto (fun m : Nat => (A b m).graph.vertices.length) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_atTop.mpr
    intro n
    refine ⟨n,fun m hm => ?_⟩
    have pow (j : Nat) : j≤3^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        have pos : 0<3^j := Nat.pow_pos (by decide)
        rw [Nat.pow_succ]; omega
    have pos : 1≤expanding b := by cases b <;> decide
    have mult := Nat.mul_le_mul_right (3^m) pos
    have pm := pow m
    rw [order]; simp only [Nat.one_mul] at mult; omega
  have decay := (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)).comp grows
  have diff := (within_slope b).sub decay
  rw [sub_zero] at diff
  refine diff.congr' (Filter.Eventually.of_forall (fun m => ?_))
  simp [threshold_eq (global_threshold b m),sub_div]
end ParityTunneling.SecondaryGraph
