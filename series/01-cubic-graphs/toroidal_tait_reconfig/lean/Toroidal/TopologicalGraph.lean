import Toroidal.EmbeddedHoneycomb
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic

/-! Geometric realization of a finite multigraph, with two individually
identified ends of every edge. The index types carry the discrete topology
through disjoint unions. The edges may be parallel or loops. -/
namespace Toroidal.TopologicalGraph
open Set Topology
noncomputable section
variable {V E : Type} (ends : E → Bool → V)

abbrev Parts (V E : Type) := (Σ _ : V, Unit) ⊕ (Σ _ : E, unitInterval)

private def key : Parts V E → V ⊕ (E × unitInterval)
  | .inl v => .inl v.1
  | .inr ⟨e,t⟩ => if t=0 then .inl (ends e false) else if t=1 then .inl (ends e true) else .inr (e,t)

abbrev Space := Quotient (Setoid.ker (key ends))
def vertex (v : V) : Space ends := Quotient.mk (Setoid.ker (key ends)) (Sum.inl ⟨v,()⟩ : Parts V E)
def edge (e : E) (t : unitInterval) : Space ends := Quotient.mk (Setoid.ker (key ends)) (Sum.inr ⟨e,t⟩ : Parts V E)

@[simp] theorem start (e : E) : edge ends e 0=vertex ends (ends e false) := Quotient.sound (by simp [key])
@[simp] theorem finish (e : E) : edge ends e 1=vertex ends (ends e true) := Quotient.sound (by simp [key])

def arc (e : E) : Path (vertex ends (ends e false)) (vertex ends (ends e true)) where
  toFun := edge ends e
  continuous_toFun := continuous_quotient_mk'.comp (continuous_inr.comp (continuous_sigmaMk (σ:=fun _ : E => unitInterval) (i:=e)))
  source' := start ends e
  target' := finish ends e

theorem vertex_injective : Function.Injective (vertex ends) := by
  intro v w h; exact Sum.inl.inj (Quotient.exact h : key ends (.inl ⟨v,()⟩)=key ends (.inl ⟨w,()⟩))

/-- Edges with different labels and disjoint sets of ends have disjoint
closed traces in the graph realization. -/
theorem interior_edge_eq {e f : E} {t s : unitInterval} (t₀ : t≠0) (t₁ : t≠1)
    (s₀ : s≠0) (s₁ : s≠1) (eq : edge ends e t=edge ends f s) : e=f ∧ t=s := by
  have h := Quotient.exact eq
  change key ends (Sum.inr ⟨e,t⟩)=key ends (Sum.inr ⟨f,s⟩) at h
  simpa only [key,ite_eq_right t₀,ite_eq_right t₁,ite_eq_right s₀,ite_eq_right s₁,
    Sum.inr.injEq,Prod.mk.injEq] using h

/-- An interior point belongs to no other closed edge, even at its ends. -/
theorem interior_edge_label {e f : E} {t s : unitInterval} (t₀ : t≠0) (t₁ : t≠1)
    (eq : edge ends e t=edge ends f s) : e=f := by
  have h := Quotient.exact eq
  change key ends (.inr ⟨e,t⟩)=key ends (.inr ⟨f,s⟩) at h
  by_cases s₀ : s=0 <;> by_cases s₁ : s=1 <;> simp_all [key]

theorem disjoint_edges {e f : E} (ne : e≠f) (separate : ∀ i j, ends e i≠ends f j) :
    Disjoint (range (edge ends e)) (range (edge ends f)) := by
  apply disjoint_left.mpr
  rintro x ⟨t,rfl⟩ ⟨u,h⟩
  have eq := Quotient.exact h
  change key ends (.inr ⟨f,u⟩)=key ends (.inr ⟨e,t⟩) at eq
  by_cases t₀ : t=0 <;> by_cases t₁ : t=1 <;> by_cases u₀ : u=0 <;> by_cases u₁ : u=1 <;>
    simp_all [key] <;> first | exact separate _ _ eq.symm | exact ne eq.1.symm

section Maps
variable {X : Type*} [TopologicalSpace X] (pt : V → X) (paths : ∀ e, Path (pt (ends e false)) (pt (ends e true)))

private def raw : Parts V E → X
  | .inl v => pt v.1
  | .inr p => paths p.1 p.2

private def evalKey : V ⊕ (E × unitInterval) → X
  | .inl v => pt v
  | .inr p => paths p.1 p.2

private theorem raw_key (z : Parts V E) : raw ends pt paths z=evalKey ends pt paths (key ends z) := by
  rcases z with ⟨v,⟨⟩⟩|⟨e,t⟩
  · rfl
  · by_cases t₀ : t=0
    · simp [t₀,raw,key,evalKey]
    · by_cases t₁ : t=1 <;> simp [t₀,t₁,raw,key,evalKey]

/-- Gluing the parametrized edges and their named endpoints gives an actual
continuous map on the graph realization. -/
def realize (pt : V → X) (paths : ∀ e, Path (pt (ends e false)) (pt (ends e true))) : C(Space ends,X) where
  toFun := Quotient.lift (raw ends pt paths) (fun u v h =>
    (raw_key ends pt paths u).trans ((congrArg (evalKey ends pt paths) h).trans (raw_key ends pt paths v).symm))
  continuous_toFun := continuous_quot_lift _ <| continuous_sum_dom.mpr
    ⟨continuous_sigma_iff.mpr (fun v => (continuous_const : Continuous (fun _ : Unit => pt v))),
      continuous_sigma_iff.mpr (fun e => (paths e).continuous)⟩

@[simp] theorem realize_vertex (v : V) : realize ends pt paths (vertex ends v)=pt v := rfl
@[simp] theorem realize_edge (e : E) (t : unitInterval) : realize ends pt paths (edge ends e t)=paths e t := rfl

theorem realize_range : range (realize ends pt paths)=range pt ∪ ⋃ e, range (paths e) := by
  ext x; constructor
  · rintro ⟨w,rfl⟩; induction w using Quotient.inductionOn with
    | _ w => rcases w with ⟨v,⟨⟩⟩|⟨e,t⟩
             · exact Or.inl ⟨v,rfl⟩
             · exact Or.inr (mem_iUnion.mpr ⟨e,t,rfl⟩)
  · rintro (⟨v,rfl⟩|h)
    · exact ⟨vertex ends v,rfl⟩
    · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp h; exact ⟨edge ends e t,rfl⟩

/-- The interior point criterion checks injectivity on the entire quotient
even when the two ends of an edge are glued to the same vertex. -/
theorem realize_injective (vertices : Function.Injective pt)
    (apart : ∀ e t, t≠0 → t≠1 → ∀ v, paths e t≠pt v)
    (unique : ∀ e t, t≠0 → t≠1 → ∀ f u, paths e t=paths f u → e=f ∧ t=u) :
    Function.Injective (realize ends pt paths) := by
  intro x y; induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  intro eq
  apply Quotient.sound
  change key ends x=key ends y
  have same : evalKey ends pt paths (key ends x)=evalKey ends pt paths (key ends y) :=
    (raw_key ends pt paths x).symm.trans (eq.trans (raw_key ends pt paths y))
  have interior (z : Parts V E) {e t} (h : key ends z=.inr (e,t)) : t≠0 ∧ t≠1 := by
    rcases z with ⟨v,w⟩|⟨f,u⟩
    · cases h
    · by_cases h₀ : u=0
      · simp [key,h₀] at h
      · by_cases h₁ : u=1
        · simp [key,h₁] at h
        · simp only [key,ite_eq_right h₀,ite_eq_right h₁,Sum.inr.injEq,Prod.mk.injEq] at h
          exact h.2 ▸ And.intro h₀ h₁
  generalize hx : key ends x=k at same ⊢
  generalize hy : key ends y=l at same ⊢
  rcases k with v|⟨e,t⟩ <;> rcases l with w|⟨f,u⟩
  · exact congrArg Sum.inl (vertices same)
  · exact (apart f u (interior y hy).1 (interior y hy).2 v same.symm).elim
  · exact (apart e t (interior x hx).1 (interior x hx).2 w same).elim
  · obtain ⟨rfl,rfl⟩ := unique e t (interior x hx).1 (interior x hx).2 f u same; rfl

theorem compact_space [Finite V] [Finite E] : CompactSpace (Space ends) :=
  Quotient.mk_surjective.compactSpace continuous_quotient_mk'

theorem embedding [Finite V] [Finite E] [T2Space X] (vertices : Function.Injective pt)
    (apart : ∀ e t, t≠0 → t≠1 → ∀ v, paths e t≠pt v)
    (unique : ∀ e t, t≠0 → t≠1 → ∀ f u, paths e t=paths f u → e=f ∧ t=u) :
    IsEmbedding (realize ends pt paths) := by
  let := compact_space ends
  exact ((realize ends pt paths).continuous.isClosedEmbedding (realize_injective ends pt paths vertices apart unique)).isEmbedding

/-- Compatible vertex tracks and edge squares give a homotopy on the whole graph.
The first coordinate of each square is the edge parameter and the second is time. -/
def deformation (track : V → C(unitInterval,X))
    (sweep : E → C(unitInterval × unitInterval,X))
    (left : ∀ e t, sweep e (0,t)=track (ends e false) t)
    (right : ∀ e t, sweep e (1,t)=track (ends e true) t) :
    C(unitInterval × Space ends,X) :=
  let p (e) : Path (track (ends e false)) (track (ends e true)) :=
    ⟨(sweep e).curry,ContinuousMap.ext (left e),ContinuousMap.ext (right e)⟩
  ((realize ends track p).uncurry).comp ⟨Prod.swap,continuous_swap⟩

@[simp] theorem deformation_edge (track : V → C(unitInterval,X)) (sweep : E → C(unitInterval × unitInterval,X))
    (left : ∀ e t, sweep e (0,t)=track (ends e false) t)
    (right : ∀ e t, sweep e (1,t)=track (ends e true) t) (t : unitInterval) (e : E) (u : unitInterval) :
    deformation ends track sweep left right (t,edge ends e u)=sweep e (u,t) := rfl

end Maps
end
end Toroidal.TopologicalGraph
