/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutValue

/-! Two adjacent moves cannot use the same coloring of their
common web. This is an obstruction on the four exterior ends, before
specialization or choice of a spanning list. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
noncomputable section
open Set Topology Rays Radial Roots Interface

def Shape (j : ℕ) (l : List ℕ) := ∃ a b, l = Middle.layout j a b ∧ (a = b ↔ j = 2)

theorem Shape.next {j : ℕ} {l : List ℕ} (u : Shape j l) (hj : j < 4) :
    ¬ Shape ((j+1)%4) l := by
  obtain ⟨a,b,rfl,e⟩ := u
  rintro ⟨c,d,h,t⟩
  interval_cases j <;> simp [Middle.layout] at h e t <;> omega

variable {a : Input} {j : ℕ} {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!}
  (P : Strip a j X Y)

theorem Ready.pattern (R : Ready a j) {i : Interface.Link} (h : i ∈ interfaces a j) :
    Shape j i.ends := by
  obtain ⟨p,v,t⟩ := R.middle _ h
  rw [← t]
  have len : (Middle.trace j p).length = 4 := by
    simp only [Middle.trace,List.length_map]
    have k := R.side
    interval_cases j <;> rfl
  obtain ⟨b,c,w,e,_⟩ := Middle.shaped R.side len (Middle.accepted R.side v).1
  exact ⟨b,c,w,e⟩

theorem Strip.shape (o : Bool) (D : Body (diagram (a:=a) (j:=j) X Y o))
    (R : Ready a j) (d : Stack.Label (graph a j (!o))) (F : P.Color o D d.val) :
    Shape j (Strip.signature a j (!o) d.val).1 := by
  obtain ⟨k,hk,q⟩ := tag_exists d
  have f : P.Color o D (tag a j (!o) k) := ⟨F.val,by rw [q]; exact F.property⟩
  obtain ⟨i,h,r,_⟩ := P.hit o D R hk f
  obtain ⟨l,t⟩ := R.both h
  rw [← q,← r,t]
  exact R.pattern h

theorem empty_sheet (S : Sheet) (h : S.Color → False) : S.ordinary = 0 := by
  let _ := S.enumeration
  have z : S.Divides 0 := by
    rw [Sheet.Divides,zero_mul,Sheet.KR.cleared]
    exact Fintype.sum_eq_zero _ fun f => (h f).elim
  rw [Sheet.ordinary,Sheet.quotient_eq z,map_zero]

theorem no_color {Z : View a.web[((j+1)%4+1)%4]!}
    (Q : Strip a ((j+1)%4) Y Z) (D : Body X) (E : Body Z) (d : D.Traced) (e : E.Traced)
    (r : Ready a j) (s : Ready a ((j+1)%4))
    (l : (P.attach false D d).Traced) (u : (Q.attach true E e).Traced)
    (y : Exhaust.Exact a.web[(j+1)%4]! (enumerate a.web[(j+1)%4]!).toList)
    (f : Stack.Color (P.attach false D d) (Q.attach true E e)) : False := by
  obtain ⟨c,p,q⟩ := Stack.restriction _ _ l u y f
  have g := P.shape false D r c ⟨_,p⟩
  exact g.next r.side (Q.shape true E s c ⟨_,q⟩)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
