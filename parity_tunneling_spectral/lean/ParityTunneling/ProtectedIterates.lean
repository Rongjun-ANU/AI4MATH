import ParityTunneling.GluedTruncation

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Iterate the actual partial truncation. Protected vertices retain their
three ports. Every new corner inherits its parent's expansion status. -/
namespace ParityTunneling.ProtectedIterates
open Tait Tait.Truncation ParityTunneling.Truncation

structure Stage where
  V : Type
  graph : Graph V
  active : V → Bool
def grow (A : Stage) : Stage := ⟨Point A.active,glued A.graph A.active,fun p => A.active p.1⟩
def iterate (A : Stage) : Nat → Stage
  | 0 => A
  | m+1 => grow (iterate A m)
def coloring (A : Stage) : (m : Nat) → Coloring A.graph ≃ Coloring (iterate A m).graph
  | 0 => Equiv.refl _
  | m+1 => (coloring A m).trans (coloringEquiv (iterate A m).graph (iterate A m).active)

theorem same_names (A : Stage) (m : Nat) (x y : Coloring A.graph) :
    SameOrbit ((coloring A m) x).val ((coloring A m) y).val ↔ SameOrbit x.val y.val := by
  induction m with
  | zero => rfl
  | succ m ih => exact (((partial_kempe_isomorphism (iterate A m).graph (iterate A m).active).2.2
      (coloring A m x) (coloring A m y)).1).trans ih

theorem adjacency (A : Stage) (m : Nat) (x y : Coloring A.graph) :
    originalAdjacent (iterate A m).graph (coloring A m x) (coloring A m y) ↔ originalAdjacent A.graph x y := by
  induction m with
  | zero => rfl
  | succ m ih => exact (glued_kempe _ _ (coloring A m x) (coloring A m y)).trans ih

def quotientEquiv (A : Stage) (m : Nat) : OriginalOrbit A.graph ≃ OriginalOrbit (iterate A m).graph where
  toFun := Quot.lift (fun x => Quot.mk _ (coloring A m x)) (fun a b e => Quot.sound ((same_names A m a b).2 e))
  invFun := Quot.lift (fun x => Quot.mk _ ((coloring A m).symm x)) (by
    intro a b e
    apply Quot.sound
    exact (same_names A m _ _).mp (by simpa using e))
  left_inv q := Quot.inductionOn q (fun x => congrArg (Quot.mk _) ((coloring A m).symm_apply_apply x))
  right_inv q := Quot.inductionOn q (fun x => congrArg (Quot.mk _) ((coloring A m).apply_symm_apply x))

/-- The isomorphism on the original simple-neighbor orbit graph at every depth. -/
theorem quotient_isomorphism (A : Stage) (m : Nat) (q r : OriginalOrbit A.graph) :
    kempeEdge (iterate A m).graph (quotientEquiv A m q) (quotientEquiv A m r) ↔ kempeEdge A.graph q r := by
  constructor
  · rintro ⟨a,b,ha,hb,edge⟩
    let e := quotientEquiv A m
    exact ⟨(coloring A m).symm a,(coloring A m).symm b,(congrArg e.symm ha).trans (e.symm_apply_apply q),
      (congrArg e.symm hb).trans (e.symm_apply_apply r),(adjacency A m _ _).mp (by simpa using edge)⟩
  · rintro ⟨a,b,rfl,rfl,edge⟩
    exact ⟨_,_,rfl,rfl,(adjacency A m a b).mpr edge⟩

def weight (A : Stage) (b : Bool) (f : A.V → Nat) :=
  (A.graph.vertices.map (fun v => if A.active v=b then f v else 0)).sum

private theorem child_weights {V : Type} (s : V → Bool) (b : Bool) (f : V → Nat) (h : Point s → Nat)
    (inherit : ∀ p, h p=f p.1) (vs : List V) :
    ((vs.flatMap (children s)).map (fun p => if s p.1=b then h p else 0)).sum=
      (if b then 3 else 1)*(vs.map (fun v => if s v=b then f v else 0)).sum := by
  have one (v : V) :
      ((children s v).map (fun p => if s p.1=b then h p else 0)).sum =
        (if b then 3 else 1)*(if s v=b then f v else 0) := by
    cases e : s v <;> cases b <;> simp [children,e,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      inherit,attach_fst] <;> omega
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.mul_add]
    exact congrArg₂ (·+·) (one v) ih

private theorem one_weight (A : Stage) (b : Bool) (f : A.V → Nat) (h : (grow A).V → Nat)
    (inherit : ∀ p, h p=f p.1) : weight (grow A) b h = (if b then 3 else 1)*weight A b f :=
  child_weights A.active b f h inherit A.graph.vertices

private theorem total_weight (A : Stage) (f : A.V → Nat) :
    (A.graph.vertices.map f).sum=weight A false f+weight A true f := by
  unfold weight
  induction A.graph.vertices with
  | nil => rfl
  | cons v vs ih => cases h : A.active v <;> simp [h] at * <;> omega

private theorem transport_weight (A : Stage) (b : Bool) (f : (m : Nat) → (iterate A m).V → Nat)
    (parent : ∀ m (p : (grow (iterate A m)).V), f (m+1) p=f m p.1) (m : Nat) :
    weight (iterate A m) b (f m) = (if b then 3 else 1)^m * weight A b (f 0) := by
  induction m with
  | zero => simp [iterate]
  | succ m ih =>
    rw [show weight (iterate A (m+1)) b (f (m+1)) = _ from one_weight (iterate A m) b (f m) _ (parent m),
      ih,Nat.pow_succ]
    ac_rfl

private theorem unit_weight (A : Stage) : (A.graph.vertices.map (fun _ => 1)).sum=A.graph.vertices.length := by
  induction A.graph.vertices <;> simp_all [Nat.add_comm]

theorem vertex_count (A : Stage) (m : Nat) : (iterate A m).graph.vertices.length =
    weight A false (fun _ => 1) + 3^m*weight A true (fun _ => 1) := by
  rw [← unit_weight,total_weight,transport_weight A false (fun _ _ => 1) (fun _ _ => rfl),
    transport_weight A true (fun _ _ => 1) (fun _ _ => rfl)]
  simp <;> rfl

theorem branching_count (A : Stage) (m : Nat) (x y : Coloring A.graph) :
    cost (iterate A m).graph (coloring A m x) (coloring A m y) =
      weight A false (fun v => branch (x.val v) (y.val v)) +
      3^m*weight A true (fun v => branch (x.val v) (y.val v)) := by
  let f (n : Nat) (p : (iterate A n).V) := branch ((coloring A n x).val p) ((coloring A n y).val p)
  have parent (n : Nat) (p : (grow (iterate A n)).V) : f (n+1) p=f n p.1 :=
    (by decide : ∀ (s : Bool) (i : Port) (a b : Frame),
      branch (localFrame (Tait.Truncation.insert s a) i) (localFrame (Tait.Truncation.insert s b) i)=branch a b)
      _ _ _ _
  change ((iterate A m).graph.vertices.map (f m)).sum=_
  rw [total_weight,transport_weight A false f parent,transport_weight A true f parent]
  simp [f,coloring] <;> rfl

def positiveCount (A : Stage) (x : Coloring A.graph) := (A.graph.vertices.map fun v => (positive (x.val v)).toNat).sum
private theorem row_signs {V : Type} (G : Graph V) (s : V → Bool) (x : Coloring G) (vs : List V) :
    ((vs.flatMap (children s)).map (fun p : Point s => (positive (readAt (lift G s x) p)).toNat)).sum=
      (vs.map fun v => positiveVertices ((lift G s x).val v)).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    congr 1
    by_cases active : s v=true
    · simp only [children,ite_eq_left active,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        read_corner _ _ x active,Nat.add_zero]
      simp [lift,active,Tait.Truncation.insert,localFrame,positiveVertices,Triple.get,Nat.add_assoc]
    · have inactive := Bool.eq_false_iff.mpr active
      simp only [children,ite_eq_right active,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        read_star _ _ x inactive,Nat.add_zero]
      simp [lift,inactive,Tait.Truncation.insert,positiveVertices]

private theorem one_parity (A : Stage) (x : Coloring A.graph) :
    (positiveCount (grow A) (place A.graph A.active x)+(A.graph.vertices.filter A.active).length)%4=
      positiveCount A x%4 := by
  have aggregate : positiveCount (grow A) (place A.graph A.active x)=
      (A.graph.vertices.map fun v => positiveVertices ((lift A.graph A.active x).val v)).sum :=
    row_signs A.graph A.active x _
  rw [aggregate]
  exact (parity_and_branching A.graph A.active x x).1

/-- The additive shift is common to all colorings at a given depth, so
every pair belongs to the same parity part exactly when its lifts do. -/
theorem parity_partitions (A : Stage) (m : Nat) (x y : Coloring A.graph) :
    positiveCount (iterate A m) (coloring A m x)%4=positiveCount (iterate A m) (coloring A m y)%4 ↔
      positiveCount A x%4=positiveCount A y%4 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hx := one_parity (iterate A m) (coloring A m x)
    have hy := one_parity (iterate A m) (coloring A m y)
    change positiveCount (grow _) (place _ _ _)%4=positiveCount (grow _) (place _ _ _)%4 ↔ _
    rw [← ih]
    omega
end ParityTunneling.ProtectedIterates
