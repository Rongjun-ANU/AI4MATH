import Toroidal.Rays

namespace Toroidal.Rays
open Dir Relation

/-- Orient a ray forward or backward. At either end, reversing the direction
interchanges the emitting and receiving branch sides. -/
def positive (side rev : Bool) (s : ℤ) := if side=rev then 0<s else s<0
def port (side rev : Bool) (f : Dir → Dir) (k d : Dir) :=
  positive side rev (sign d (f d)) ∧ other d (f d)=k

theorem unique_port : ∀ side rev f, Function.Bijective f → ∀ k d e,
    port side rev f k d → port side rev f k e → d=e := by unfold port positive; decide

theorem initial_ports : ∀ side rev f, Function.Bijective f → (∀ d, f d≠d) →
    positive side rev (sign flat (f flat)) → ∀ k,
    (∃ d, port side rev f k d) ∧ (∀ d, ¬port side (!rev) f k d) := by
  unfold port positive; decide

private theorem final_ports : ∀ side rev f, Function.Bijective f → ∀ k,
    (∃ d, port side (!rev) f k d) → (∀ d, ¬port side rev f k d) →
    (∀ d, f d≠d) ∧ positive side (!rev) (sign flat (f flat)) := by
  unfold port positive; decide

variable {a b : ℤ}
private abbrev Vert (a b : ℤ) := Vertex (TorusCell a b)
def neighbor (v : Vert a b) (d : Dir) : Vert a b :=
  if v.1 then (false,v.2-project a b (offset d)) else (true,v.2+project a b (offset d))

theorem back (u : Vert a b) (d) : neighbor (neighbor u d) d=u := by
  obtain ⟨s,x⟩ := u; cases s <;> simp [neighbor]

theorem other_end (c : Labels a b) (u : Vert a b) (rev : Bool) (k d : Dir) :
    port (neighbor u d).1 (!rev) (frameAt c (neighbor u d)) k d ↔
      port u.1 rev (frameAt c u) k d := by
  obtain ⟨s,x⟩ := u; cases s <;> cases rev <;> simp [neighbor,frameAt,atB,port,positive]

def RayStep (c : Labels a b) (rev : Bool) (k : Dir) (u v : Vert a b) :=
  ∃ d, port u.1 rev (frameAt c u) k d ∧ neighbor u d=v

private theorem reverse_step (c : Labels a b) (rev : Bool) (k : Dir) {u v : Vert a b}
    (step : RayStep c rev k u v) : RayStep c (!rev) k v u := by
  obtain ⟨d,h,rfl⟩ := step
  exact ⟨d,(other_end c u rev k d).2 h,back u d⟩

theorem reverse_path (c : Labels a b) (rev : Bool) (k : Dir) {u v : Vert a b}
    (p : ReflTransGen (RayStep c rev k) u v) : ReflTransGen (RayStep c (!rev) k) v u := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.head (reverse_step c rev k e)

theorem frame_good (c : Labels a b) (hc : Proper c) (u : Vert a b) :
    Function.Bijective (frameAt c u) := by
  obtain ⟨s,x⟩ := u; cases s
  · exact hc.A x
  · exact hc.B x

private theorem forward_unique (c : Labels a b) (hc : Proper c) (rev : Bool) (k : Dir) :
    Relator.RightUnique (RayStep c rev k) := by
  intro u v w hv hw
  obtain ⟨d,p,rfl⟩ := hv; obtain ⟨e,q,rfl⟩ := hw
  exact congrArg (neighbor u) (unique_port _ _ _ (frame_good c hc u) _ _ _ p q)

/-- In a finite partial injection, a component entered at a source has a terminal vertex.
Otherwise choosing a successor would inject the reachable set into itself while missing its source. -/
private theorem terminal {X : Type*} [Finite X] {R : X → X → Prop}
    (oneIn : ∀ {u v w}, R u w → R v w → u=v) (s : X) (source : ∀ v, ¬R v s) :
    ∃ t, ReflTransGen R s t ∧ ∀ v, ¬R t v := by
  classical
  by_contra! h
  let S := {u // ReflTransGen R s u}
  have succ (x : S) : ∃ y, R x.1 y := h _ x.2
  let f (x : S) : S := ⟨(succ x).choose,x.property.tail (succ x).choose_spec⟩
  have edge (x : S) : R x.1 (f x).1 := (succ x).choose_spec
  have inj : Function.Injective f := by
    intro x y eq; apply Subtype.ext
    exact oneIn (eq ▸ edge x) (edge y)
  obtain ⟨x,eq⟩ := Finite.surjective_of_injective inj (⟨s,.refl⟩ : S)
  have e := edge x
  rw [eq] at e; exact source x.1 e

def BranchOn (c : Labels a b) (rev : Bool) :=
  {u : Vert a b // branch c u ∧ positive u.1 rev (sign flat (frameAt c u flat))}

instance [Finite (TorusCell a b)] (c : Labels a b) (rev : Bool) : Finite (BranchOn c rev) := by
  unfold BranchOn; infer_instance

private theorem source_edges (c : Labels a b) (hc : Proper c) (rev : Bool) (k : Dir)
    (u : BranchOn c rev) : (∃ v, RayStep c rev k u.1 v) ∧ (∀ v, ¬RayStep c rev k v u.1) := by
  obtain ⟨⟨d,p⟩,q⟩ := initial_ports _ rev _ (frame_good c hc u.1) u.2.1 u.2.2 k
  refine ⟨⟨_,d,p,rfl⟩,?_⟩
  intro v e; obtain ⟨d,h,_⟩ := reverse_step c rev k e
  exact q d h

private theorem stopped (c : Labels a b) (hc : Proper c) (rev : Bool) (k : Dir)
    (u : BranchOn c (!rev)) : ∀ v, ¬RayStep c rev k u.1 v := by
  intro v e
  exact (source_edges c hc (!rev) k u).2 v (reverse_step c rev k e)

private theorem one_terminal {X : Type*} {R : X → X → Prop} (uniq : Relator.RightUnique R)
    {s t z} (p : ReflTransGen R s t) (q : ReflTransGen R s z)
    (h : ∀ x, ¬R t x) (g : ∀ x, ¬R z x) : t=z := by
  rcases ReflTransGen.total_of_right_unique uniq p q with e|e
  · exact ((reflTransGen_iff_eq h).1 e).symm
  · exact (reflTransGen_iff_eq g).1 e

theorem ray_endpoint [Finite (TorusCell a b)] (c : Labels a b) (hc : Proper c)
    (rev : Bool) (k : Dir) (u : BranchOn c rev) :
    ∃! v : BranchOn c (!rev), ReflTransGen (RayStep c rev k) u.1 v.1 := by
  obtain ⟨out,src⟩ := source_edges c hc rev k u
  obtain ⟨t,path,stop⟩ := terminal (R := RayStep c rev k)
    (fun e f => forward_unique c hc (!rev) k (reverse_step c rev k e) (reverse_step c rev k f)) u.1 src
  obtain eq|⟨w,_,e⟩ := path.cases_tail
  · obtain ⟨v,ent⟩ := out; exact (stop v (eq.symm ▸ ent)).elim
  · obtain ⟨d,h,_⟩ := reverse_step c rev k e
    have g := final_ports _ rev _ (frame_good c hc t) k ⟨d,h⟩ (fun j hj => stop _ ⟨j,hj,rfl⟩)
    refine ⟨⟨t,g⟩,path,?_⟩
    intro v p; apply Subtype.ext
    exact one_terminal (forward_unique c hc rev k) p path (stopped c hc rev k v) stop

/-- The suppressed rays of each of the three actual difference colors give a
bijection between the two branch sides. Thus each branch has one incident
ray of each color, with a distinct branch at its far end. -/
theorem ray_matching [Finite (TorusCell a b)] (c : Labels a b) (hc : Proper c) (k : Dir) :
    ∃ e : BranchOn c false ≃ BranchOn c true, ∀ u v,
      e u=v ↔ ReflTransGen (RayStep c false k) u.1 v.1 := by
  classical
  let f := fun u => (ray_endpoint c hc false k u).choose
  let g := fun v => (ray_endpoint c hc true k v).choose
  have pf u := (ray_endpoint c hc false k u).choose_spec
  have pg v := (ray_endpoint c hc true k v).choose_spec
  let e : BranchOn c false ≃ BranchOn c true := {
    toFun := f, invFun := g
    left_inv := fun u => ((pg (f u)).2 u (reverse_path c false k (pf u).1)).symm
    right_inv := fun v => ((pf (g v)).2 v (reverse_path c true k (pg v).1)).symm }
  refine ⟨e,fun u v => ⟨?_,fun h => ((pf u).2 v h).symm⟩⟩
  rintro rfl; exact (pf u).1

theorem complementary : ∀ s f, Function.Bijective f → (∀ d, f d≠d) →
    (positive s true (sign flat (f flat)) ↔ ¬positive s false (sign flat (f flat))) := by
  unfold positive; decide

private noncomputable def splitBranches (c : Labels a b) (hc : Proper c) :
    {u // branch c u} ≃ (BranchOn c false ⊕ BranchOn c true) := by
  classical
  let P (u : Vert a b) := positive u.1 false (sign flat (frameAt c u flat))
  have comp (u : Vert a b) (h : branch c u) :
      positive u.1 true (sign flat (frameAt c u flat)) ↔ ¬P u :=
    complementary _ _ (frame_good c hc u) h
  exact {
    toFun := fun u => if h : P u.1 then .inl ⟨u.1,u.2,h⟩ else .inr ⟨u.1,u.2,(comp _ u.2).2 h⟩
    invFun := Sum.elim (fun u => ⟨u.1,u.2.1⟩) (fun u => ⟨u.1,u.2.1⟩)
    left_inv := fun u => by
      apply Subtype.ext
      by_cases h : P u.1 <;> simp [h] <;> rfl
    right_inv := fun u => by
      cases u with
      | inl x => exact dite_eq_left x.2.2
      | inr x => exact dite_eq_right ((comp _ x.2.1).1 x.2.2) }

/-- Two equal branch sides, and three distinct incident rays at each source. -/
theorem branch_counts [Fintype (TorusCell a b)] (c : Labels a b) (hc : Proper c) :
    Nat.card (BranchOn c false) = Nat.card (BranchOn c true) ∧
    nBranch c = 2*(Nat.card (BranchOn c false) : ℤ) ∧
    Nat.card (BranchOn c false × Dir) = 3*Nat.card (BranchOn c false) := by
  have sides := Nat.card_congr (ray_matching c hc flat).choose
  have both := Nat.card_congr (splitBranches c hc)
  rw [Nat.card_sum, ← sides] at both
  have count : cost c (global 1) = Nat.card {u // branch c u} := by
    apply Nat.card_congr; apply Equiv.subtypeEquivRight
    rintro ⟨s,x⟩; cases s <;> simp [branch,frameAt,global,atB]
  have n := cost_eq_count c
  rw [count,both] at n
  refine ⟨sides,by omega,?_⟩
  rw [Nat.card_prod,show Nat.card Dir=3 by rw [Nat.card_eq_fintype_card]; decide,mul_comm]

end Toroidal.Rays
