import Toroidal.FaceCorners

namespace Toroidal.RayDisplacement
open Dir Rays
variable {a b : ℤ}

def firstStep : Dir → Cell | flat => (-1,0) | left => (0,1) | up => 0
def secondStep : Dir → Cell | flat => (0,-1) | left => 0 | up => (1,0)
def drift : Dir → Cell | flat => (-1,-1) | left => (0,1) | up => (1,0)
def increment (k : Dir) (side : Bool) := if side then secondStep k else firstStep k

private theorem ports : ∀ (s : Bool) (f : Dir → Dir) (k d), port s false f k d →
    (if s then -offset d else offset d)=increment k s := by unfold port positive; decide

theorem ray_step (c : Labels a b) {k u w} (e : RayStep c false k u w) :
    w.1= !u.1 ∧ w.2=u.2+project a b (increment k u.1) := by
  obtain ⟨d,p,rfl⟩ := e
  rw [← ports _ _ _ _ p]
  obtain ⟨s,x⟩ := u; cases s <;> simp [neighbor,sub_eq_add_neg]

/-- A lifted directed ray stores the actual sum of its physical cell steps.
Input is a path of edges in the original, unsuppressed honeycomb. -/
inductive Lift (c : Labels a b) (k : Dir) (u : Vertex (TorusCell a b)) :
    Vertex (TorusCell a b) → ℕ → Cell → Prop
  | nil : Lift c k u u 0 0
  | snoc {v w n z} : Lift c k u v n z → RayStep c false k v w →
      Lift c k u w (n+1) (z+increment k v.1)

theorem lifts (c : Labels a b) {k u w} (p : Relation.ReflTransGen (RayStep c false k) u w) :
    ∃ n z, Lift c k u w n z := by
  induction p with
  | refl => exact ⟨_,_,.nil⟩
  | tail _ e ih => obtain ⟨_,_,h⟩ := ih; exact ⟨_,_,h.snoc e⟩

private def potential (k : Dir) (s : Bool) : Cell :=
  if s then firstStep k-secondStep k else 0

private theorem twice_step : ∀ k s, (2:ℤ) • increment k s=drift k+potential k (!s)-potential k s := by decide

/-- The odd-step correction is half the signed sum of the two alternating
A-to-B offsets. It vanishes for equal endpoint sublattices. -/
theorem displacement (c : Labels a b) {k u w n z} (p : Lift c k u w n z) :
    w.2=u.2+project a b z ∧
    (2:ℤ) • z=(n:ℤ) • drift k+potential k w.1-potential k u.1 ∧
    w.1=(if Even n then u.1 else !u.1) := by
  induction p with
  | nil => simp
  | @snoc v w n z _ e ih =>
    obtain ⟨side,cell⟩ := ray_step c e
    refine ⟨by rw [cell,ih.1,map_add,add_assoc],?_,?_⟩
    · rw [smul_add,ih.2.1,twice_step,side,Nat.cast_add_one,add_smul,one_smul]
      abel
    · rw [side,ih.2.2]
      by_cases he : Even n <;> simp [Nat.even_add_one,he]

theorem correction_bound : ∀ k i j,
    |(potential k i-potential k j).1|≤1 ∧ |(potential k i-potential k j).2|≤1 := by decide

theorem actual_ray [Finite (TorusCell a b)] (c : Labels a b) (hc : Proper c) (s : BranchOn c false) (k) :
    ∃ n z, Lift c k s.1 (opposite c hc k s).1 n z ∧
      (opposite c hc k s).1.2=s.1.2+project a b z ∧
      |2*z.1-(n:ℤ)*(drift k).1|≤1 ∧ |2*z.2-(n:ℤ)*(drift k).2|≤1 := by
  obtain ⟨n,z,p⟩ := lifts c ((opposite_iff c hc k s _).1 rfl)
  obtain ⟨endCell,eq,_⟩ := displacement c p
  have e1 := congrArg Prod.fst eq
  have e2 := congrArg Prod.snd eq
  have bnd := correction_bound k (opposite c hc k s).1.1 s.1.1
  change 2*z.1=(n:ℤ)*(drift k).1+(potential k (opposite c hc k s).1.1).1-(potential k s.1.1).1 at e1
  change 2*z.2=(n:ℤ)*(drift k).2+(potential k (opposite c hc k s).1.1).2-(potential k s.1.1).2 at e2
  refine ⟨n,z,p,endCell,?_,?_⟩
  · rw [e1]; convert bnd.1 using 2 <;> dsimp <;> ring
  · rw [e2]; convert bnd.2 using 2 <;> dsimp <;> ring

end Toroidal.RayDisplacement
