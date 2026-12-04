import ParityTunneling.SecondaryGraph

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Compare actual lifted branching costs with the two seed tables.
All relative color names occur, and each seed class has zero-cost paths
between all its named representatives at every depth. -/
namespace ParityTunneling.SecondaryGraph
open Tait Tait.Truncation ProtectedIterates SecondarySeeds Seeds
open Tait.Finite (frames switches)
open Tait.Nanotube.Connectivity (Path)
def profile (b : Bool) (r : Row) (s : Frame) (t : Row) (u : Frame) : Nat × Nat :=
  let f := fun v : V b => branch (permute s r[v.val]!) (permute u t[v.val]!)
  (weight (stage b) false f,weight (stage b) true f)
theorem lifted_cost (b : Bool) (m : Nat) (r t : Row) (hr : Valid b r) (ht : Valid b t) (s u : Frame) :
    cost (A b m).graph (lift b m r hr s) (lift b m t ht u)=iteratedCost m (profile b r s t u) :=
  branching_count (stage b) m _ _
private def atlas (b : Bool) (r t : Row) (s : Frame) :=
  let bs := branchingSet r (Tait.Finite.relabel s t)
  ((bs.filter (fun v => !!(frozen b).contains v)).length,(bs.filter (fun v => !(frozen b).contains v)).length)
private theorem compare_profiles (b : Bool) : ∀ i j : Idx b, i≠j →
    (part b i).all (fun r => (part b j).all (fun t => frames.all (fun s =>
      decide (profile b r 0 t s=atlas b r t s))))=true := by cases b <;> native_decide
private theorem table {b : Bool} {i j : Idx b} (ne : i≠j) (p : Nat × Nat) :
    p∈weightList b i j ↔ ∃ r∈part b i, ∃ t∈part b j, ∃ s : Frame, profile b r 0 t s=p := by
  have eq {r t : Row} (hr : r∈part b i) (ht : t∈part b j) (s : Frame) :
      profile b r 0 t s=atlas b r t s :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (compare_profiles b i j ne) r hr) t ht) s (frame_mem s))
  rw [weights_of_ne b ne]
  change p∈(part b i).flatMap (fun r => (part b j).flatMap (fun t => frames.map (atlas b r t))) ↔ _
  simp only [List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨r,hr,t,ht,s,_,h⟩; exact ⟨r,hr,t,ht,s,(eq hr ht s).trans h⟩
  · rintro ⟨r,hr,t,ht,s,h⟩; exact ⟨r,hr,t,ht,s,frame_mem _,(eq hr ht s).symm.trans h⟩
private theorem relative (b : Bool) (r t : Row) (s u : Frame) :
    ∃ v : Frame, profile b r s t u=profile b r 0 t v := by
  obtain ⟨v,hv⟩ := (by decide : ∀ s u : Frame, ∃ v : Frame, ∀ f g : Frame,
    branch (permute s f) (permute u g)=branch (permute 0 f) (permute v g)) s u
  exact ⟨v,by simp only [profile,hv]⟩
theorem cost_step (b : Bool) (m k : Nat) (x y : Coloring (A b m).graph) (ne : mark b m x≠mark b m y)
    (h : cost (A b m).graph x y≤k) : Step b m k (mark b m x) (mark b m y) := by
  obtain ⟨r,hr,valid,s,rx⟩ := represented b m x
  obtain ⟨t,ht,legal,u,ty⟩ := represented b m y
  obtain ⟨v,rel⟩ := relative b r t s u
  rw [← rx,← ty,lifted_cost,rel] at h
  exact ⟨_,(table ne _).mpr ⟨r,hr,t,ht,v,rfl⟩,h⟩
theorem realize_step (b : Bool) (m k : Nat) {i j : Idx b} (ne : i≠j) (h : Step b m k i j) :
    ∃ x y : Coloring (A b m).graph, mark b m x=i ∧ mark b m y=j ∧ cost (A b m).graph x y≤k := by
  obtain ⟨p,hp,price⟩ := h
  obtain ⟨r,hr,t,ht,s,eq⟩ := (table ne p).mp hp
  refine ⟨_,_,mark_lift b m hr 0,mark_lift b m ht s,?_⟩
  rw [lifted_cost,eq]; exact price
theorem mark_onto (b : Bool) (m : Nat) : Function.Surjective (mark b m) := by
  intro i
  have nonempty : ∀ i : Idx b, (part b i).isEmpty=false := by cases b <;> native_decide
  have hr : (part b i).head!∈part b i := by
    have h := nonempty i
    cases e : part b i with
    | nil => simp [e] at h
    | cons a l => simp
  exact ⟨_,mark_lift b m hr 0⟩
theorem free_parity (b : Bool) (m : Nat) : ProtectedQuotient.FreeParity (A b m) := by
  intro x y h
  apply (parity_iff b m x y).mpr
  by_cases eq : mark b m x=mark b m y
  · exact congrArg side eq
  · exact side_of_cheap (by decide : 0<4) (cost_step b m 0 x y eq h.le)
private theorem free_names (b : Bool) (m : Nat) (r : Row) (h : Valid b r) (s t : Frame) :
    Path (fun x y => cost (A b m).graph x y=0) (lift b m r h s) (lift b m r h t) := by
  obtain ⟨v,hv⟩ := (by decide : ∀ s t : Frame, ∃ v : Frame, ∀ f : Frame,
    permute t f=permute v (permute s f)) s t
  apply ProtectedQuotient.class_free
  apply Quotient.sound
  apply Path.edge
  exact Or.inl ((same_names (stage b) m _ _).mpr ⟨v,fun _ => hv _⟩)
private theorem switch_profiles (b : Bool) : (Tait.Finite.colorings (rotation b)).toList.all (fun r =>
    (switches (rotation b) r).all (fun t => frames.any (fun s => decide (profile b r 0 t s=(0,0)))))=true := by
  cases b <;> native_decide
theorem free_fiber (b : Bool) (m : Nat) (x y : Coloring (A b m).graph) (eq : mark b m x=mark b m y) :
    Path (fun a c => cost (A b m).graph a c=0) x y := by
  obtain ⟨r,hr,vr,s,rx⟩ := represented b m x
  obtain ⟨t,ht,vt,u,ty⟩ := represented b m y
  let f (z : Row) := if h : Valid b z then lift b m z h 0 else x
  have lift_edge {a c : Row} (e : Single b a c) : Path (fun a c => cost (A b m).graph a c=0) (f a) (f c) := by
    obtain ⟨va,vc,sw⟩ := e
    obtain ⟨v,_,check⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (switch_profiles b) a ((coverage b a).mpr va)) c (List.contains_iff_mem.mp sw))
    simp only [f,dite_eq_left va,dite_eq_left vc]
    refine .trans (y:=lift b m c vc v) (.edge ?_) (free_names b m c vc v 0)
    rw [lifted_cost,of_decide_eq_true check]; simp [iteratedCost]
  have path := ProtectedQuotient.pathMap f (fun h => lift_edge h) ((seed_components b vr vt).mpr
    ((valid_member hr).2.trans (eq.trans (valid_member ht).2.symm)))
  simp only [f,dite_eq_left vr,dite_eq_left vt] at path
  rw [← rx,← ty]
  exact .trans (free_names b m r vr s 0) (.trans path (free_names b m t vt 0 u))
end ParityTunneling.SecondaryGraph
