import Tait.SeedConnectivity
import Tait.Truncation

namespace Tait.Cyclic
open Truncation

/-- Cut edges have no preferred direction; either stored orientation suffices
for the port equality. -/
def asGraph (g : Net V) : Graph V := ⟨g.vs,g.nodup,g.complete,
  fun v i w j => ((v,i),(w,j)) ∈ g.es⟩

private def cellAt (x : Dart V → Frame) (v : V) :=
  Cell.triangle (x (v,0)) (x (v,1)) (x (v,2))

private def atPort : Cell → Port → Frame
  | .triangle a b c, i => (⟨a,b,c⟩ : Triple Frame).get i
  | .star a, _ => a

private theorem indexed (x : Dart V → Frame) (v : V) (i : Port) :
    atPort (cellAt x v) i = x (v,i) := by
  have cases3 : ∀ i : Port, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases cases3 i with rfl|rfl|rfl <;> rfl

private theorem extPort (c : Cell) (hc : Fits true c) (i : Port) :
    (outer c).get i = (colors (atPort c i)).a := by
  cases c with
  | star => contradiction
  | triangle a b c => exact (by decide : ∀ a b c i, (outer (.triangle a b c)).get i = (colors (atPort (.triangle a b c) i)).a) _ _ _ i

private theorem rimIn (g : Net V) (v : V) (i : Port) : rim v i ∈ (truncated g).es :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,g.complete _,List.mem_map.mpr ⟨i,(by decide : ∀ j, j∈ports) i,rfl⟩⟩)

def group (g : Net V) (x : Coloring (asGraph (truncated g))) : Expanded (asGraph g) full := by
  have fits (v : V) : Fits true (cellAt x.val v) := by
    exact ⟨x.property _ _ _ _ (rimIn g v 0),x.property _ _ _ _ (rimIn g v 1),x.property _ _ _ _ (rimIn g v 2)⟩
  refine ⟨cellAt x.val, fits, ?_⟩
  intro v i w j he
  rw [extPort _ (fits v),extPort _ (fits w),indexed,indexed]
  exact x.property _ 0 _ 0 (List.mem_append_left _ (List.mem_map.mpr ⟨_,he,rfl⟩))

private theorem rim_compat {c : Cell} (h : Fits true c) (i : Port) :
    (colors (atPort c i)).b = (colors (atPort c (next i))).c := by
  cases c with
  | star => contradiction
  | triangle a b c =>
    exact (by decide : ∀ a b c, Compatible a b c → ∀ i : Port,
      (colors (atPort (.triangle a b c) i)).b =
      (colors (atPort (.triangle a b c) (next i))).c) _ _ _ h i

def ungroup (g : Net V) (x : Expanded (asGraph g) full) : Coloring (asGraph (truncated g)) := by
  refine ⟨fun d => atPort (x.val d.1) d.2,?_⟩
  intro v i w j he
  change ((v,i),(w,j)) ∈ truncEdges g at he
  rcases List.mem_append.mp he with he|he
  · obtain ⟨⟨⟨vv,vi⟩,⟨ww,wi⟩⟩,hold,eq⟩ := List.mem_map.mp he
    cases eq
    exact (extPort _ (x.property.1 _) _).symm.trans
      ((x.property.2 _ _ _ _ hold).trans (extPort _ (x.property.1 _) _))
  · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp he
    obtain ⟨i,_,eq⟩ := List.mem_map.mp ha
    cases eq
    exact rim_compat (x.property.1 _) i

@[simp] theorem ungroup_group (g : Net V) (x : Coloring (asGraph (truncated g))) :
    ungroup g (group g x) = x := by
  apply Subtype.ext; funext d; exact indexed _ _ _

@[simp] theorem group_ungroup (g : Net V) (x : Expanded (asGraph g) full) :
    group g (ungroup g x) = x := by
  apply Subtype.ext; funext v
  change Cell.triangle (atPort (x.val v) 0) (atPort (x.val v) 1) (atPort (x.val v) 2) = x.val v
  have h := x.property.1 v
  cases e : x.val v with
  | star => rw [e] at h; contradiction
  | triangle => rfl

theorem group_cost (g : Net V) (x y : Coloring (asGraph (truncated g))) :
    cost (asGraph (truncated g)) x y = expandedCost (asGraph g) (group g x) (group g y) := by
  change ((g.vs.flatMap (fun v => ports.map (v,·))).map _).sum =
    (g.vs.map (fun v => cellCost (cellAt x.val v) (cellAt y.val v))).sum
  induction g.vs with
  | nil => rfl
  | cons v vs ih => simpa [ports,cellCost,cellAt,Nat.add_assoc] using ih

private theorem grouped_walk (g : Net V) (k : Nat) (x y : Coloring (asGraph (truncated g))) :
    Walk (cost (asGraph (truncated g))) k x y ↔ Walk (expandedCost (asGraph g)) k (group g x) (group g y) := by
  constructor
  · intro p; exact p.map (group g) (by intro a b h; rwa [← group_cost])
  · intro p; simpa using p.map (ungroup g) (b := cost (asGraph (truncated g))) (j := k)
      (by intro a b h; simpa [group_cost] using h)

private theorem grouped_conn (g : Net V) (k : Nat) : ConnectedAt (cost (asGraph (truncated g))) k ↔
    ConnectedAt (expandedCost (asGraph g) (s := full)) k := by
  constructor
  · intro h a b; simpa using (grouped_walk g k _ _).mp (h (ungroup g a) (ungroup g b))
  · intro h a b; exact (grouped_walk g k _ _).mpr (h _ _)

private theorem grouped_cross (g : Net V) (k : Nat) : CrossAt (cost (asGraph (truncated g))) k ↔
    CrossAt (expandedCost (asGraph g) (s := full)) k := by
  constructor
  · rintro (h|⟨x,y,sep,costle⟩)
    · exact .inl ((grouped_conn g 0).mp h)
    · exact .inr ⟨_,_,fun p => sep ((grouped_walk g 0 x y).mpr p), (group_cost g x y) ▸ costle⟩
  · rintro (h|⟨x,y,sep,costle⟩)
    · exact .inl ((grouped_conn g 0).mpr h)
    · refine .inr ⟨ungroup g x,ungroup g y,?_,?_⟩
      · intro p; exact sep (by simpa using (grouped_walk g 0 _ _).mp p)
      · simpa [group_cost] using costle

private theorem least_iff {P Q : Nat → Prop} (h : ∀ n, P n ↔ Q n) {t} (p : LeastAt Q t) :
    LeastAt P t := ⟨(h _).mpr p.1,fun i hi hi' => p.2 i hi ((h _).mp hi')⟩

def Both (g : Net V) (b : Nat) := LeastAt (CrossAt (cost (asGraph g))) b ∧ LeastAt (ConnectedAt (cost (asGraph g))) b

theorem step_threshold (g : Net V) {b} (h : Both g b) : Both (truncated g) (3*b) := by
  have z := thresholds (asGraph g) b b h.1 h.2
  exact ⟨least_iff (grouped_cross g) z.1,least_iff (grouped_conn g) z.2⟩

/-- Edge-simple closed walk on one side of a cut; allows a two-edge cycle in a multigraph. -/
inductive SideWalk (g : Net V) (s : V → Bool) (b : Bool) : V → V → List (Edge V) → Prop
  | nil (v) (atSide : s v = b) : SideWalk g s b v v []
  | edge {e a z t rest} (here : s a = b) (has : e ∈ g.es)
      (joins : (e.1.1=a ∧ e.2.1=z) ∨ (e.1.1=z ∧ e.2.1=a))
      (tail : SideWalk g s b z t rest) : SideWalk g s b a t (e::rest)

def CycleOn (g : Net V) (s : V → Bool) (b : Bool) :=
  ∃ v es, es ≠ [] ∧ es.Nodup ∧ SideWalk g s b v v es

def cyclicAt (g : Net V) (k : Nat) := ∃ s, cut g.es s = k ∧ CycleOn g s true ∧ CycleOn g s false

private theorem side_mem {g : Net V} {s b} (h : CycleOn g s b) : ∃ v, s v = b := by
  obtain ⟨v,es,_,_,walk⟩ := h; cases walk with
  | nil v hv => exact ⟨_,hv⟩
  | edge hv _ _ _ => exact ⟨_,hv⟩

private theorem rim_cycle (g : Net V) (v : V) (s : Dart V → Bool) (b : Bool) (eqv : ∀ i,s (v,i) = b) :
    CycleOn (truncated g) s b := by
  refine ⟨(v,0),[rim v 0,rim v 1,rim v 2],by simp,?_,?_⟩
  · have distinct : ∀ i j : Port, i ≠ j → rim v i ≠ rim v j := by
      intro i j h he; exact h (congrArg (fun z : Edge (Dart V) => z.1.1.2) he)
    simp [List.nodup_cons,distinct]
  · exact .edge (eqv 0) (rimIn g v 0) (.inl ⟨rfl,rfl⟩)
      (.edge (eqv 1) (rimIn g v 1) (.inl ⟨rfl,rfl⟩)
        (.edge (eqv 2) (rimIn g v 2) (.inl ⟨rfl,rfl⟩) (.nil _ (eqv 0))))

theorem cyclic_three [DecidableEq V] (g : Net V) (h : threeCuts g.es) {v w : V} (ne : v ≠ w) :
    LeastAt (cyclicAt (truncated g)) 3 := by
  let s := fun d : Dart V => decide (d.1=v)
  refine ⟨⟨s,triangle_cut g v,rim_cycle _ v s true (by simp [s]),
    rim_cycle _ w s false (by simp [s,Ne.symm ne])⟩,?_⟩
  rintro k small ⟨side,eqk,u,z⟩
  obtain ⟨a,ha⟩ := side_mem u
  obtain ⟨b,hb⟩ := side_mem z
  have lower := three_preserved g h side ⟨a,b,by simp [ha,hb]⟩
  change cut (truncEdges g) side = k at eqk
  omega

@[reducible] def Iter (V : Type) : Nat → Type
  | 0 => V
  | n+1 => Dart (Iter V n)

instance instIter [h : DecidableEq V] (n : Nat) : DecidableEq (Iter V n) :=
  match n with | 0 => h | n+1 => @instDecidableEqProd _ _ (instIter n) inferInstance

def iterate (g : Net V) : (n : Nat) → Net (Iter V n)
  | 0 => g
  | n+1 => truncated (iterate g n)

def injectVertex {V : Type} (v : V) : (n : Nat) → Iter V n
  | 0 => v
  | n+1 => (injectVertex v n,0)

theorem injectVertex_ne {v w : V} (h : v ≠ w) (n : Nat) : injectVertex v n ≠ injectVertex w n := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun eq => ih (congrArg Prod.fst eq)

theorem iter_three (g : Net V) (h : threeCuts g.es) (n : Nat) : threeCuts (iterate g n).es := by
  induction n with | zero => exact h | succ n ih => exact three_preserved _ ih

theorem iter_threshold (g : Net V) {b} (h : Both g b) (n : Nat) : Both (iterate g n) (b*3^n) := by
  induction n with
  | zero => change Both g (b*3^0); simpa using h
  | succ n ih => change Both (truncated (iterate g n)) (b*3^(n+1)); simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using step_threshold _ ih

theorem iter_order (g : Net V) (n : Nat) : (iterate g n).vs.length = g.vs.length * 3^n := by
  induction n with
  | zero => change g.vs.length = g.vs.length * 1; omega
  | succ n ih => change (truncated (iterate g n)).vs.length = _; rw [trunc_vertex_count,ih,Nat.pow_succ]; simp [Nat.mul_comm,Nat.mul_left_comm]

namespace Seed
theorem order (r : Nat) : (iterate c28Net r).vs.length = 28 * 3^r := iter_order _ _
theorem vertex_connectivity (r : Nat) : ThreeVertex (iterate c28Net r).es := by
  cases r with | zero => exact c28_three_vertex | succ n => exact trunc_three_vertex _ (iter_three _ c28_three_cuts n)
theorem cyclic_connectivity (r : Nat) : LeastAt (cyclicAt (iterate c28Net (r+1))) 3 :=
  cyclic_three _ (iter_three _ c28_three_cuts r) (injectVertex_ne (by decide : (0 : Vertex) ≠ 1) r)
end Seed
end Tait.Cyclic
