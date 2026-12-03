import Toroidal.Main

namespace Toroidal
open Chains Dir

/-- Changed edges, as an undirected relation on actual honeycomb vertices. -/
def ActiveEdge {a b : ℤ} (c : Labels a b) (u v : Vertex (TorusCell a b)) : Prop :=
  ∃ x d, c x d≠d ∧ ((u=(false,x) ∧ v=(true,x+project a b (offset d))) ∨
                     (v=(false,x) ∧ u=(true,x+project a b (offset d))))

namespace Support
variable {a b : ℤ} [Fintype (TorusCell a b)]

private def wedge (u v : Cell) := u.1*v.2-u.2*v.1
private def total (c : Labels a b) (j : Dir → Dir → ℤ) : Cell :=
  (∑ x,j up (c x up),∑ x,j left (c x left))

private theorem mixed_zero (c g : Labels a b) (hc : Proper c) (hg : Proper g)
    (disA : ∀ x, c x=id ∨ g x=id) (disB : ∀ x, atB c x=id ∨ atB g x=id)
    (j k : Dir → Dir → ℤ) (fj : LocalCycle j) (gk : LocalCycle k)
    (j0 : ∀ d, j d d=0) (k0 : ∀ d, k d d=0) : wedge (total c j) (total g k)=0 := by
  let f := dual c hc j fj
  let h := dual g hg k gk
  have localZero (u v : Dir → Dir) (sep : u=id ∨ v=id) :
      j up (u up)*k left (v left)-j left (u left)*k up (v up)=0 := by
    rcases sep with rfl|rfl <;> simp [j0,k0]
  have same : Flux.cup f h-Flux.cup h f=0 := by
    unfold Flux.cup; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro x _
    have A := localZero _ _ (disA x)
    have B := localZero _ _ (disB x)
    simp only [f,h,dual,add_sub_cancel_right]
    change j up (c x up)*k left (g x left)-j left (c x left)*k up (g x up)=0 at A
    change j up (c (x-Vstep a b) up)*k left (g (x-project a b (offset left)) left)-
      j left (c (x-project a b (offset left)) left)*k up (g (x-Vstep a b) up)=0 at B
    have l : project a b (offset left) = -Hstep a b := by rw [← map_neg]; rfl
    rw [l,sub_neg_eq_add] at B
    linarith only [A,B]
  have fg := Flux.cup_average generators f h
  have gf := Flux.cup_average generators h f
  change _ = (∑ x,(dual c hc j fj).P x)*_ - _*(∑ x,(dual g hg k gk).P x) at fg
  change _ = (∑ x,(dual g hg k gk).P x)*_ - _*(∑ x,(dual c hc j fj).P x) at gf
  rw [totals,totals] at fg gf
  change _ = (total c j).1*(total g k).2-(total c j).2*(total g k).1 at fg
  change _ = (total g k).1*(total c j).2-(total g k).2*(total c j).1 at gf
  unfold wedge
  rw [sub_eq_zero.mp same] at fg
  linarith only [fg,gf]

private theorem no_disjoint (cop : IsCoprime a b) (c g : Labels a b) (hc : Proper c) (hg : Proper g)
    (ce : ¬Relation.ReflTransGen Kempe (global 1) c) (ge : ¬Relation.ReflTransGen Kempe (global 1) g)
    (A : ∀ x, c x=id ∨ g x=id) (B : ∀ x, atB c x=id ∨ atB g x=id) : False := by
  have zero := mixed_zero c g hc hg A B
  have f0 : ∀ d, F d d=0 := by decide
  have g0 : ∀ d, G d d=0 := by decide
  have relation (u v w z : Cell) :
      wedge u v*wedge w z=wedge u w*wedge v z-wedge u z*wedge v w := by unfold wedge; ring
  have product := relation (total c F) (total c G) (total g F) (total g G)
  rw [zero F F cycleF cycleF f0 f0,zero G G cycleG cycleG g0 g0,
    zero F G cycleF cycleG f0 g0,zero G F cycleG cycleF g0 f0] at product
  have positive (z : Labels a b) (hz : Proper z) (ez : ¬Relation.ReflTransGen Kempe (global 1) z) :
      0<wedge (total z F) (total z G) := by
    have h := branch_area z hz
    change _=2*wedge (total z F) (total z G) at h
    have k : (0:ℤ)<Fintype.card (TorusCell a b) := by exact_mod_cast Fintype.card_pos
    linarith [mul_pos k (escape_positive cop z hz ez)]
  have := mul_pos (positive c hc ce) (positive g hg ge)
  linarith

/-- Every pair of changed A-incidences is connected by changed edges. Every
changed B-incidence belongs to such an edge, so this covers the whole support. -/
theorem connected (cop : IsCoprime a b) (c : Labels a b) (hc : Proper c)
    (x y : TorusCell a b) (d e : Dir) (xd : c x d≠d) (ye : c y e≠e) :
    Relation.ReflTransGen (ActiveEdge c) (false,x) (false,y) := by
  classical
  let P := Relation.ReflTransGen (ActiveEdge c) (false,x)
  have root : P (false,x) := Relation.ReflTransGen.refl
  by_contra out
  change ¬P (false,y) at out
  let f : Labels a b := fun z => if P (false,z) then c z else id
  let g : Labels a b := fun z => if P (false,z) then id else c z
  have side (z i) (act : c z i≠i) : P (false,z) ↔ P (true,z+project a b (offset i)) := by
    constructor <;> intro h <;> apply Relation.ReflTransGen.tail h
    · exact ⟨z,i,act,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨z,i,act,Or.inr ⟨rfl,rfl⟩⟩
  have inB (z) : atB f z = (if P (true,z) then atB c z else id) ∧
      atB g z = (if P (true,z) then id else atB c z) := by
    constructor <;> funext i <;> by_cases hA : P (false,z-project a b (offset i)) <;>
      by_cases hB : P (true,z) <;> simp only [atB,f,g,hA,hB,ite_true,ite_false,id_eq]
    all_goals
      by_contra ne
      have act : c (z-project a b (offset i)) i ≠ i := by first | exact ne | exact Ne.symm ne
      have E := side _ i act
      rw [sub_add_cancel] at E
      tauto
  have pf : Proper f := by
    constructor
    · intro z; dsimp only [f]; split <;> first | exact hc.A _ | exact Function.bijective_id
    · intro z; rw [(inB z).1]; split <;> first | exact hc.B _ | exact Function.bijective_id
  have pg : Proper g := by
    constructor
    · intro z; dsimp only [g]; split <;> first | exact hc.A _ | exact Function.bijective_id
    · intro z; rw [(inB z).2]; split <;> first | exact hc.B _ | exact Function.bijective_id
  apply no_disjoint cop f g pf pg
  · intro h; obtain ⟨π,eq⟩ := (singleton_class cop _).1 h
    have a1 := congrFun (congrFun eq x) d
    have a2 := congrFun (congrFun eq y) d
    simp only [f,root,out,if_true,if_false,global] at a1 a2
    exact xd (a1.trans a2.symm)
  · intro h; obtain ⟨π,eq⟩ := (singleton_class cop _).1 h
    have a1 := congrFun (congrFun eq x) e
    have a2 := congrFun (congrFun eq y) e
    simp only [g,root,out,if_true,if_false,global] at a1 a2
    exact ye (a2.trans a1.symm)
  · intro z; by_cases h : P (false,z) <;> simp only [f,g,h,ite_true,ite_false,true_or,or_true]
  · intro z; rw [(inB z).1,(inB z).2]; split <;> simp

end Support
end Toroidal
