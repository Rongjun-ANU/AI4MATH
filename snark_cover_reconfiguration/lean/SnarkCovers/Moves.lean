-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Physical
import SnarkCovers.Switch
set_option autoImplicit false
namespace SnarkCovers.Completion
open Relation Flower
open scoped Classical
variable {V E : Type} {I : V → E → Prop} {x y z t : Mark E}

def switchAt (I : V → E → Prop) (x y z t : Mark E) :=
  ∃ a, x a ≠ y a ∧ z = splice I x y a ∧
    t = swapOn (fun b => decide (EqvGen (adj I x y) a b)) y x

theorem exactly_one (hx : perfect I x) (hy : perfect I y) (hz : perfect I z) :
    (connected I x z ∧ ∀ e, exchange (x e) (y e) (z e) (t e)) ↔ switchAt I x y z t := by
  constructor
  · rintro ⟨⟨⟨a,ha⟩,p⟩,g⟩
    have both (i) (h : x i ≠ z i) : x i ≠ y i := by
      rcases g i with r|r
      · exact (h r.1).elim
      · exact fun e => h (e.trans r.2)
    have next {b c} (f : adj I x y b c) (h : x b ≠ z b) : x c ≠ z c := by
      by_cases e : c = b
      · exact e.symm ▸ h
      obtain ⟨i,u,v⟩ := f.2.2
      obtain ⟨d,⟨id',ne,diff⟩,_⟩ := opposite hx hz u h
      obtain ⟨l,_,unique⟩ := opposite hx hy u f.1
      have eq := (unique c ⟨v,e,f.2.1⟩).trans (unique d ⟨id',ne,both _ diff⟩).symm
      rwa [eq]
    have transport {b c} (h : EqvGen (adj I x y) b c) : x b ≠ z b ↔ x c ≠ z c := by
      induction h with
      | rel i j e =>
        obtain ⟨u,v,w,l,r⟩ := e
        exact ⟨next ⟨u,v,w,l,r⟩,next ⟨v,u,w,r,l⟩⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i j => exact i.trans j
    have lift {b c} (h : EqvGen (adj I x z) b c) : EqvGen (adj I x y) b c := by
      induction h with
      | rel i j e => exact .rel _ _ ⟨both _ e.1,both _ e.2.1,e.2.2⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
    have eq (b) : x b ≠ z b ↔ EqvGen (adj I x y) a b :=
      ⟨fun h => lift (p a b ha h),fun h => (transport h).mp ha⟩
    refine ⟨a,both _ ha,?_ ,?_⟩
    · funext b
      unfold splice
      split
      · rename_i h
        exact ((g b).resolve_left fun e => (eq b).mpr h e.1).2.symm
      · rename_i h
        exact (of_not_not fun ne => h ((eq b).mp ne)).symm
    · funext b
      simp only [swapOn,decide_eq_true_eq]
      split
      · rename_i h
        exact ((g b).resolve_left fun e => (eq b).mpr h e.1).1.symm
      · rename_i h
        have e : x b = z b := of_not_not fun ne => h ((eq b).mp ne)
        rcases g b with u|u
        · exact u.2.symm
        · exact (u.1.symm.trans e).trans u.2.symm
  · rintro ⟨a,h,rfl,rfl⟩
    refine ⟨splice_flip I h,fun e => ?_⟩
    simp only [splice,swapOn,decide_eq_true_eq]
    split
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
end SnarkCovers.Completion

namespace SnarkCovers.Flower
open Completion
variable {k n : Nat}
theorem physical_pair {w v : Walk k n} (hk : 2 ≤ k) (h : cover w) (g : cover v) :
    pair w v ↔ ∃ a b : Fin n, a ≠ b ∧ outside {a,b} w v ∧
       switchAt incident (used (layers w a)) (used (layers w b))
         (used (layers v a)) (used (layers v b)) := by
  have p {u : Walk k n} (hu : cover u) (j : Fin n) : Perfect (layers u j) :=
    encode _ (cover_legal hu j)
  have q {u : Walk k n} (hu : cover u) (j : Fin n) :=
    ((physical_iff hk _).mp (p hu j)).2
  constructor
  · rintro ⟨a,b,e,o,c,l,s⟩
    refine ⟨a,b,e,o,(exactly_one (q h a) (q h b) (q g a)).mp ⟨(physical_cycle _ _).mp c,?_⟩⟩
    rintro ⟨i,_|_,u⟩
    · exact l i.castSucc u
    · exact s i u
  · rintro ⟨a,b,e,o,sw⟩
    obtain ⟨c,t⟩ := (exactly_one (q h a) (q h b) (q g a)).mpr sw
    refine ⟨a,b,e,o,(physical_cycle _ _).mpr c,?_,fun i u => t (i,true,u)⟩
    intro i u
    induction i using Fin.lastCases with
    | cast j => exact t (j,false,u)
    | last =>
      rw [(p h a).1,(p h b).1,(p g a).1,(p g b).1]
      exact t (⟨0,by omega⟩,false,-u)

end SnarkCovers.Flower
