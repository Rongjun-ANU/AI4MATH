import Toroidal.HoneycombEuler
import Toroidal.Support

namespace Toroidal.FaceCorners
open Dir Rays HoneycombEuler
variable {a b : ℤ}

/-- Face on the right of the outgoing physical half-edge, in the uncompressed mesh. -/
def corner (c : Labels a b) (u : Vertex (X a b)) (d : Dir) : Region c :=
  region c (if u.1 then match d with
    | flat => u.2 | left => u.2+h a b+v a b | up => u.2+h a b
    else match d with | flat => u.2+h a b+v a b | left => u.2 | up => u.2+v a b)

private theorem offset_left : step a b left= -h a b := by
  change project a b (-((1,0):Cell)) = _; rw [map_neg]; rfl

theorem across (c : Labels a b) (u : Vertex (X a b)) (d) :
    corner c u d=corner c (neighbor u d) (rotate d) := by
  obtain ⟨s,x⟩ := u
  cases s <;> cases d <;> simp only [corner,neighbor,rotate,Bool.false_eq_true,ite_false,ite_true,
    show project a b (offset left)= -h a b from offset_left,
    show project a b (offset flat)=0 from map_zero _,show project a b (offset up)=v a b from rfl]
  all_goals apply congrArg (region c); abel

theorem omitted (c : Labels a b) (u : Vertex (X a b)) (d) (same : frameAt c u d=d) :
    corner c u d=corner c u (rotate d) := by
  obtain ⟨s,x⟩ := u
  cases s
  · have eq := (cross_omitted c (x,d) same).symm
    cases d <;> exact eq
  · have eq := cross_omitted c (x-step a b d,d) same
    cases d <;> simp only [corner,rotate,ite_true,mesh,offset_left,show step a b flat=0 from map_zero _,
      show step a b up=v a b from rfl,sub_zero,sub_neg_eq_add,sub_add_cancel] at eq ⊢
    all_goals simpa only [show x-v a b+h a b+v a b=x+h a b by abel] using eq

private theorem turn_cases : ∀ s r f, Function.Bijective f → ∀ k i j,
    port s (!r) f k i → port s r f k j →
    j=rotate i ∨ (j=rotate (rotate i) ∧ f (rotate i)=rotate i) := by
  unfold port positive; decide

private theorem rotate_port : ∀ s r f, Function.Bijective f → (∀ d, f d≠d) →
    ∀ k d, port s r f k d → port s r f (rotate k) (rotate d) := by
  unfold port positive; decide

variable (c : Labels a b) (hc : Proper c)
private def Along (z : Region c) (u : Vertex (X a b)) (rev : Bool) (k : Dir) :=
  (∀ d, port u.1 rev (frameAt c u) k d → corner c u d=z) ∧
  (∀ d, port u.1 (!rev) (frameAt c u) k d → corner c u (rotate d)=z)

include hc
private theorem turn {u : Vertex (X a b)} {rev k i j}
    (pin : port u.1 (!rev) (frameAt c u) k i) (pout : port u.1 rev (frameAt c u) k j) :
    corner c u (rotate i)=corner c u j := by
  rcases turn_cases _ _ _ (frame_good c hc u) _ _ _ pin pout with rfl|⟨rfl,e⟩
  · rfl
  · exact omitted c u _ e

private theorem at_out {z : Region c} {u : Vertex (X a b)} {rev k i}
    (p : port u.1 rev (frameAt c u) k i) :
    Along c z u rev k ↔ corner c u i=z := by
  refine ⟨fun h => h.1 i p,fun h => ⟨?_,?_⟩⟩
  · intro j q
    exact (unique_port _ _ _ (frame_good c hc u) _ _ _ q p) ▸ h
  · intro j q; exact (turn c hc q p).trans h

private theorem at_in {z : Region c} {u : Vertex (X a b)} {rev k i}
    (p : port u.1 (!rev) (frameAt c u) k i) :
    Along c z u rev k ↔ corner c u (rotate i)=z := by
  refine ⟨fun h => h.2 i p,fun h => ⟨?_,?_⟩⟩
  · intro j q; exact (turn c hc p q).symm.trans h
  · intro j q
    exact (unique_port _ _ _ (frame_good c hc u) _ _ _ q p) ▸ h

private theorem propagate (z : Region c) {u w : Vertex (X a b)} {rev k}
    (path : Relation.ReflTransGen (RayStep c rev k) u w) :
    Along c z u rev k → Along c z w rev k := by
  induction path with
  | refl => exact id
  | tail _ edge ih =>
    obtain ⟨d,p,rfl⟩ := edge
    intro hu
    apply (at_in c hc ((other_end c _ _ _ _).2 p)).2
    exact (across c _ _).symm.trans ((ih hu).1 _ p)

variable [Finite (X a b)]
def vertex : End c → Vertex (X a b) | .inl u => u.1 | .inr u => u.1

private theorem emitted (u : End c) (k) :
    ∃ d, port (vertex c u).1 (side u) (frameAt c (vertex c u)) k d := by
  cases u with
  | inl u => exact (initial_ports _ false _ (frame_good c hc _) u.2.1 u.2.2 k).1
  | inr u => exact (initial_ports _ true _ (frame_good c hc _) u.2.1 u.2.2 k).1

noncomputable def direction (u : End c) (k) := (emitted c hc u k).choose
theorem direction_port (u : End c) (k) :
    port (vertex c u).1 (side u) (frameAt c (vertex c u)) k (direction c hc u k) :=
  (emitted c hc u k).choose_spec

private theorem following (u : End c) (k) :
    direction c hc u (rotate k)=rotate (direction c hc u k) := by
  have br : branch c (vertex c u) := by cases u with | inl u | inr u => exact u.2.1
  exact unique_port _ _ _ (frame_good c hc _) _ _ _ (direction_port c hc _ _)
    (rotate_port _ _ _ (frame_good c hc _) br _ _ (direction_port c hc u k))

theorem traversal (u : End c) (k) :
    Relation.ReflTransGen (RayStep c (side u) k) (vertex c u) (vertex c (cross c hc k u)) := by
  cases u with
  | inl u => exact (opposite_iff c hc k u _).1 rfl
  | inr u => exact reverse_path c false k ((opposite_iff c hc k _ _).1 ((opposite c hc k).apply_symm_apply u))

noncomputable def mark (dart : End c × Dir) :=
  corner c (vertex c dart.1) (direction c hc dart.1 dart.2)

/-- Every physical half-edge traversed from a dart keeps that dart's region on its right. -/
theorem traced_corner (s : End c) (k : Dir) {u : Vertex (X a b)} {d : Dir}
    (path : Relation.ReflTransGen (RayStep c (side s) k) (vertex c s) u)
    (out : port u.1 (side s) (frameAt c u) k d) : corner c u d=mark c hc (s,k) :=
  (propagate c hc _ path ((at_out c hc (direction_port c hc s k)).2 rfl)).1 d out

theorem mark_face (dart : End c × Dir) : mark c hc (face c hc dart)=mark c hc dart := by
  obtain ⟨u,k⟩ := dart
  let w := cross c hc k u
  have flip : side w= !(side u) := by cases u <;> rfl
  have path := traversal c hc u k
  have start := (at_out c hc (direction_port c hc u k)).2 (Eq.refl _)
  have finish := propagate c hc _ path start
  have pin := direction_port c hc w k
  rw [flip] at pin
  change corner c (vertex c w) (direction c hc w (rotate k))=_
  rw [following]
  exact finish.2 _ pin

noncomputable def regionOfBoundary : Boundary c hc → Region c :=
  Quot.lift (mark c hc) (fun x y h => h ▸ (mark_face c hc x).symm)

end Toroidal.FaceCorners
