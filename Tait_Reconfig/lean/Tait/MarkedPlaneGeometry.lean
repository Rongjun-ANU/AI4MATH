import Tait.FourCut
import FourColorTheorem.Math.Coloring
import FourColorTheorem.Math.HypermapGraph
import FourColorTheorem.Math.Topology.K5Obstruction

/-! # A marked edge in a plane cubic graph

The graph is given by its edge involution and vertex rotation on darts.
Deleting the marked edge leaves two degree-two vertices. A face coloring
gives identical edge differences at each of them and three distinct
differences at every remaining cubic vertex.
-/

namespace Tait.FourCut.Plane
open Hypermap

/-! ## From four face colors to three edge colors -/

private def colorIndex : _root_.Color → Fin 4
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3

private theorem colorIndex_inj {a b : _root_.Color} (h : colorIndex a = colorIndex b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- The nonzero Klein-group difference on a pair of adjacent faces. -/
def dartColor {H : Hypermap} (f : H.FaceColoring) (d : H.Dart) : Nat :=
  edgeColor (colorIndex (f.color d)) (colorIndex (f.color (H.edge.f d)))

theorem dartColor_range {H : Hypermap} (f : H.FaceColoring) (d : H.Dart) :
    0 < dartColor f d ∧ dartColor f d < 4 := by
  exact (by decide : ∀ a b : Fin 4, a ≠ b → 0 < edgeColor a b ∧ edgeColor a b < 4) _ _
    (fun h => f.edge_proper d (colorIndex_inj h).symm)

theorem dartColor_flip {H : Hypermap} (f : H.FaceColoring) (d : H.Dart) :
    dartColor f (H.edge.f d) = dartColor f d := by
  simp [dartColor, H.edge_involution, edgeColor, Nat.xor_comm]

private theorem opposite_at_next {H : Hypermap} (f : H.FaceColoring) {x y : H.Dart}
    (h : H.node.f x = y) : f.color (H.edge.f y) = f.color x := by
  subst y
  have hface := f.face_invariant (H.edge.f (H.node.f x))
  rw [H.face_edge_node_id] at hface
  exact hface.symm

/-- At a degree-two vertex the two Klein differences coincide. -/
theorem dartColor_two {H : Hypermap} (f : H.FaceColoring) {x y : H.Dart}
    (hxy : H.node.f x = y) (hyx : H.node.f y = x) : dartColor f x = dartColor f y := by
  simp only [dartColor, opposite_at_next f hxy, opposite_at_next f hyx]
  exact Nat.xor_comm _ _

/-- Around a degree-three vertex the three Klein differences are pairwise distinct. -/
theorem dartColor_three {H : Hypermap} (f : H.FaceColoring) {x y z : H.Dart}
    (hxy : H.node.f x = y) (hyz : H.node.f y = z) (hzx : H.node.f z = x) :
    dartColor f x ≠ dartColor f y ∧ dartColor f y ≠ dartColor f z ∧ dartColor f z ≠ dartColor f x := by
  let k := fun d => colorIndex (f.color d)
  have distinct {u v : H.Dart} (h : H.node.f u = v) : k u ≠ k v := by
    intro heq
    exact f.edge_proper v ((opposite_at_next f h).trans (colorIndex_inj heq))
  obtain ⟨_, _, _, _, _, _, xz, zy, yx⟩ := face_to_tait (k x) (k z) (k y) (Ne.symm (distinct hzx))
    (Ne.symm (distinct hyz)) (Ne.symm (distinct hxy))
  simp only [dartColor, opposite_at_next f hxy, opposite_at_next f hyz, opposite_at_next f hzx]
  exact ⟨Ne.symm yx, Ne.symm zy, Ne.symm xz⟩

/-! ## Original cuts and bridge detection on the sphere -/

/-- All vertex rotations have length exactly three. -/
def Cubic (H : Hypermap) : Prop :=
  ∀ d, H.node.f (H.node.f (H.node.f d)) = d ∧ H.node.f d ≠ d

/-- No edge is a loop, and no two outgoing darts at one vertex
have their reverse darts at the same vertex. -/
def Simple (H : Hypermap) : Prop :=
  (∀ d, ¬ SameOrbit H.node d (H.edge.f d)) ∧
  ∀ d t, SameOrbit H.node d t → SameOrbit H.node (H.edge.f d) (H.edge.f t) → d = t

/-- Removing any two original unoriented edges leaves the graph connected.
A vertex set is represented by a predicate closed under the vertex rotation.
Closure across every undeleted edge then forces the set to be empty or full. -/
def ThreeEdgeConnected (H : Hypermap) : Prop :=
  ∀ a b (S : H.Dart → Prop),
    (∀ x, S x → S (H.node.f x)) →
    (∀ x, x ≠ a → x ≠ H.edge.f a → x ≠ b → x ≠ H.edge.f b → S x → S (H.edge.f x)) →
    ∀ x y, S x → S y

/-- In a planar rotation system an edge whose deletion keeps the graph connected
has distinct incident faces. Uncoupling a putative same-face edge splits its
edge orbit and face orbit while leaving the number of components fixed. -/
theorem bridgeless_of_deletions (H : Hypermap) [DecidableEq H.Dart] (ds : List H.Dart)
    (nd : ds.Nodup) (all : ∀ x, x ∈ ds) (planar : H.isPlanar ds.length ds = true)
    (connected : ∀ b x y, ReachEN (swapCompLeft H.edge b (H.edge.f b)) H.node x y) :
    Math.Hypermap.isBridgeless H ds := by
  intro b _
  rw [Bool.eq_false_iff]
  intro hb
  change (getOrbit H.face ds.length b).contains (H.edge.f b) = true at hb
  have hface := List.contains_iff_mem.mp hb
  let T := H.hypermapToTriple
  let U := uncoupleEdge T b (H.edge.f b)
  obtain ⟨zero, free⟩ := (eulerChar_le_two_mul_numComponents H ds nd all (Nat.le_refl _)).2.mp planar
  have NE : b ≠ H.edge.f b := Ne.symm (free b)
  have edgeMem : H.edge.f b ∈ getOrbit H.edge ds.length b :=
    iter_mem_getOrbit_of_closes H.edge ds.length b (orbitClosesWithin_of_complete H.edge ds all b) 1
  have E : countOrbits U.e ds.length ds = countOrbits T.e ds.length ds + 1 :=
    countOrbits_swapCompLeft_same H.edge ds all (Nat.le_refl _) NE edgeMem
  have F : countOrbits U.f ds.length ds = countOrbits T.f ds.length ds + 1 :=
    countOrbits_swapCompRight_same H.face ds all (Nat.le_refl _) NE hface
  have nonempty : ds ≠ [] := by intro he; have := all b; simp_all
  have one (e n : Perm H.Dart) (conn : ∀ x, ReachEN e n b x) :
      countRelClasses (ReachEN e n) ds = 1 :=
    countRelClasses_eq_one_of_forall _ b (fun x _ => conn x) nonempty
      (fun h => reachEN_symm _ _ h) (fun h k => reachEN_trans _ _ h k)
  have C : countRelClasses (ReachEN T.e T.n) ds = 1 :=
    one _ _ (fun x => reachEN_uncouple_mono H.edge H.node rfl (connected b b x))
  have C' : countRelClasses (ReachEN U.e U.n) ds = 1 := one _ _ (connected b b)
  have lower := genusDeficit_nonneg U ds nd all (Nat.le_refl ds.length)
  change genusDeficit T ds.length ds = 0 at zero
  unfold genusDeficit at zero lower
  rw [C] at zero
  rw [C', E, F] at lower
  have N : countOrbits U.n ds.length ds = countOrbits T.n ds.length ds := rfl
  rw [N] at lower
  omega

private theorem left_next_live (H : Hypermap) [DecidableEq H.Dart] (a : H.Dart)
    (cu : Cubic H) (simple : Simple H) : H.node.f a ∉ [a, H.edge.f a] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨(cu a).2, fun h => simple.1 a (sameOrbit_step _ h)⟩

private theorem right_next_live (H : Hypermap) [DecidableEq H.Dart] (a : H.Dart)
    (cu : Cubic H) (simple : Simple H) : H.node.f (H.edge.f a) ∉ [a, H.edge.f a] := by
  have h := left_next_live H (H.edge.f a) cu simple
  simpa [H.edge_involution, or_comm] using h

/-- A surviving representative of every original vertex. -/
private def rep (H : Hypermap) [DecidableEq H.Dart] (a : H.Dart)
    (cu : Cubic H) (simple : Simple H) (x : H.Dart) : (H.deleteEdgeSubtype a).Dart :=
  if hx : x ∈ [a, H.edge.f a] then
    ⟨H.node.f x, by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact left_next_live H _ cu simple
      · obtain rfl : x = H.edge.f a := by simpa using hx
        exact right_next_live H _ cu simple⟩
  else ⟨x, hx⟩

private theorem rep_live (H : Hypermap) [DecidableEq H.Dart] (a : H.Dart)
    (cu : Cubic H) (simple : Simple H) (x : (H.deleteEdgeSubtype a).Dart) :
    rep H a cu simple x.val = x := by simp [rep, x.property]

private theorem rep_orbit (H : Hypermap) [DecidableEq H.Dart] (a : H.Dart)
    (cu : Cubic H) (simple : Simple H) (x : H.Dart) :
    SameOrbit H.node x (rep H a cu simple x).val := by
  unfold rep
  split
  · exact sameOrbit_step _ rfl
  · exact sameOrbit_refl _ _

/-- The original two-edge deletion condition gives the walks required to
test each edge of the once-deleted graph for being a bridge. -/
theorem connected_after_two (H : Hypermap) [DecidableEq H.Dart] (ds : List H.Dart)
    (all : ∀ x, x ∈ ds) (cu : Cubic H) (simple : Simple H) (three : ThreeEdgeConnected H)
    (a : H.Dart) (b start target : (H.deleteEdgeSubtype a).Dart) :
    let K := H.deleteEdgeSubtype a
    ReachEN (swapCompLeft K.edge b (K.edge.f b)) K.node start target := by
  let K := H.deleteEdgeSubtype a
  let e := swapCompLeft K.edge b (K.edge.f b)
  let r := rep H a cu simple
  let S := fun x => ReachEN e K.node start (r x)
  have nodeClosed (x : H.Dart) (hx : S x) : S (H.node.f x) := by
    have orbit : SameOrbit H.node (r x).val (r (H.node.f x)).val :=
      sameOrbit_trans _ (sameOrbit_symm_of_complete _ ds all (rep_orbit H a cu simple x))
        (sameOrbit_trans _ (sameOrbit_step _ rfl) (rep_orbit H a cu simple (H.node.f x)))
    obtain ⟨k,hk⟩ := (deleteEdgeSubtype_node_sameOrbit_iff H a _ _).mpr orbit
    apply reachEN_trans _ _ hx
    rw [← hk]
    exact ⟨walkEN_of_permIter e K.node K.node
      (fun u => WalkEN.step (StepEN.n_fwd u) (WalkEN.refl _)) k (r x)⟩
  have edgeClosed (x : H.Dart) (ha : x ≠ a) (ha' : x ≠ H.edge.f a)
      (hb : x ≠ b.val) (hb' : x ≠ H.edge.f b.val) (hx : S x) : S (H.edge.f x) := by
    let u : K.Dart := ⟨x, by simp [ha,ha']⟩
    have ru : r x = u := rep_live H a cu simple u
    have eu : (K.edge.f u).val = H.edge.f x := deleteEdgeSubtype_edge_val H a u
    have rv : r (H.edge.f x) = K.edge.f u := eu ▸ rep_live H a cu simple (K.edge.f u)
    have avoidB : K.edge.f u ≠ b := by
      intro eq
      have he : H.edge.f x = b.val := eu.symm.trans (congrArg Subtype.val eq)
      exact hb' ((H.edge_involution x).symm.trans (congrArg H.edge.f he))
    have avoidE : K.edge.f u ≠ K.edge.f b := by
      intro eq
      have e1 := congrArg K.edge.inv eq
      rw [K.edge.left_inv,K.edge.left_inv] at e1
      exact hb (congrArg Subtype.val e1)
    have ee : e.f u = K.edge.f u := swapFun_of_ne avoidB avoidE
    change ReachEN e K.node start (r x) at hx
    change ReachEN e K.node start (r (H.edge.f x))
    rw [ru] at hx
    rw [rv, ← ee]
    exact reachEN_trans _ _ hx ⟨WalkEN.step (StepEN.e_fwd u) (WalkEN.refl _)⟩
  have allS := three a b.val S nodeClosed edgeClosed start.val target.val
  change ReachEN e K.node start (r start.val) → ReachEN e K.node start (r target.val) at allS
  rw [show r start.val = start from rep_live H a cu simple start,
      show r target.val = target from rep_live H a cu simple target] at allS
  exact allS (reachEN_refl _ _ _)

/-! ## The four exposed half-edges -/

/-- A dart belongs to the four-pole precisely when its original vertex survives. -/
def Outside (H : Hypermap) (a x : H.Dart) : Prop :=
  ¬ SameOrbit H.node x a ∧ ¬ SameOrbit H.node x (H.edge.f a)

abbrev OpenDart (H : Hypermap) (a : H.Dart) := {x : H.Dart // Outside H a x}

def turn (H : Hypermap) (a : H.Dart) (x : OpenDart H a) : OpenDart H a :=
  ⟨H.node.f x.val, fun h => x.property.1 (sameOrbit_trans _ (sameOrbit_step _ rfl) h),
    fun h => x.property.2 (sameOrbit_trans _ (sameOrbit_step _ rfl) h)⟩

/-- A proper 3-edge coloring of the actual open four-pole. The two surviving
darts of an internal edge agree, and the three darts at each vertex differ. -/
def OpenTait (H : Hypermap) (a : H.Dart) (c : OpenDart H a → Nat) : Prop :=
  (∀ x, 0 < c x ∧ c x < 4) ∧
  (∀ x y : OpenDart H a, H.edge.f x.val = y.val → c x = c y) ∧
  ∀ x, let y := turn H a x; let z := turn H a y
    c x ≠ c y ∧ c y ≠ c z ∧ c z ≠ c x

/-- At each deleted endpoint, both named outgoing darts on the surviving side
of its two other edges exist in the open graph and have the same color. -/
def EqualPairs (H : Hypermap) (a : H.Dart) (c : OpenDart H a → Nat) : Prop :=
  ∀ t, t = a ∨ t = H.edge.f a → ∃ l r : OpenDart H a,
    l.val = H.edge.f (H.node.f t) ∧ r.val = H.edge.f (H.node.f (H.node.f t)) ∧ c l = c r

private def liftOpen (H : Hypermap) [DecidableEq H.Dart] (a : H.Dart)
    (x : OpenDart H a) : (H.deleteEdgeSubtype a).Dart :=
  ⟨x.val, by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun he => x.property.1 (sameOrbit_step_of_eq he),
           fun he => x.property.2 (sameOrbit_step_of_eq he)⟩⟩
where
  sameOrbit_step_of_eq {u v : H.Dart} (h : u = v) : SameOrbit H.node u v := h ▸ sameOrbit_refl _ _

private theorem surviving_ne {H : Hypermap} [DecidableEq H.Dart] {a : H.Dart}
    (x : (H.deleteEdgeSubtype a).Dart) : x.val ≠ a ∧ x.val ≠ H.edge.f a := by
  simpa using x.property

private theorem node_step {H : Hypermap} [DecidableEq H.Dart] {a : H.Dart}
    (x y : (H.deleteEdgeSubtype a).Dart) (h : H.node.f x.val = y.val) :
    (H.deleteEdgeSubtype a).node.f x = y := by
  apply Subtype.ext
  have hx := surviving_ne x
  have hy := surviving_ne y
  change (bypass (bypass H.node a) (H.edge.f a)).f x.val = y.val
  simp [bypass, hx.1, hx.2, hy.1, hy.2, h]

private theorem node_skip {H : Hypermap} [DecidableEq H.Dart] {a : H.Dart}
    (free : H.edge.f a ≠ a) (x y : (H.deleteEdgeSubtype a).Dart) (t : H.Dart)
    (ht : t = a ∨ t = H.edge.f a) (h : H.node.f x.val = t) (j : H.node.f t = y.val) :
    (H.deleteEdgeSubtype a).node.f x = y := by
  apply Subtype.ext
  have hx := surviving_ne x
  have hy := surviving_ne y
  change (bypass (bypass H.node a) (H.edge.f a)).f x.val = y.val
  rcases ht with rfl | rfl <;> simp [bypass, hx.1, hx.2, hy.1, hy.2, h, j, free]

private theorem reverse_outside (H : Hypermap) [DecidableEq H.Dart]
    (ds : List H.Dart) (all : ∀ x, x ∈ ds) (simple : Simple H)
    (t z : H.Dart) (same : SameOrbit H.node t z) (ne : z ≠ t) :
    Outside H t (H.edge.f z) := by
  constructor
  · intro h
    exact simple.1 z (sameOrbit_symm_of_complete _ ds all (sameOrbit_trans _ h same))
  · intro h
    exact ne (simple.2 z t (sameOrbit_symm_of_complete _ ds all same) h)

private theorem terminal_equality (H : Hypermap) [DecidableEq H.Dart] (ds : List H.Dart)
    (all : ∀ x, x ∈ ds) (cu : Cubic H) (simple : Simple H) (a : H.Dart)
    (f : (H.deleteEdgeSubtype a).FaceColoring) :
    EqualPairs H a (fun x => dartColor f (liftOpen H a x)) := by
  intro t ht
  let K := H.deleteEdgeSubtype a
  let u := H.node.f t
  let v := H.node.f u
  have su : SameOrbit H.node t u := sameOrbit_step _ rfl
  have sv : SameOrbit H.node t v := sameOrbit_trans _ su (sameOrbit_step _ rfl)
  have ut : u ≠ t := (cu t).2
  have vt : v ≠ t := by
    intro eq
    have h := congrArg H.node.f eq
    exact ut (h.symm.trans (cu t).1)
  have live (z : H.Dart) (same : SameOrbit H.node t z) (ne : z ≠ t) :
      z ∉ [a, H.edge.f a] := by
    have other : z ≠ H.edge.f t := fun eq => simple.1 t (eq ▸ same)
    rcases ht with rfl | rfl
    · simp [ne, other]
    · have oz : z ≠ a := by simpa [H.edge_involution] using other
      simp [ne, oz]
  have outside (z : H.Dart) (same : SameOrbit H.node t z) (ne : z ≠ t) :
      Outside H a (H.edge.f z) := by
    have h := reverse_outside H ds all simple t z same ne
    rcases ht with rfl | rfl
    · exact h
    · exact ⟨by simpa [H.edge_involution] using h.2, h.1⟩
  let x : K.Dart := ⟨u, live u su ut⟩
  let y : K.Dart := ⟨v, live v sv vt⟩
  have xy : K.node.f x = y := node_step x y rfl
  have free : H.edge.f a ≠ a := fun h => simple.1 a (by rw [h]; exact sameOrbit_refl _ _)
  have yx : K.node.f y = x := node_skip free y x t ht (cu t).1 rfl
  let l : OpenDart H a := ⟨H.edge.f u, outside u su ut⟩
  let r : OpenDart H a := ⟨H.edge.f v, outside v sv vt⟩
  refine ⟨l, r, rfl, rfl, ?_⟩
  have hl : liftOpen H a l = K.edge.f x := Subtype.ext (deleteEdgeSubtype_edge_val H a x).symm
  have hr : liftOpen H a r = K.edge.f y := Subtype.ext (deleteEdgeSubtype_edge_val H a y).symm
  change dartColor f (liftOpen H a l) = dartColor f (liftOpen H a r)
  rw [hl, hr, dartColor_flip, dartColor_flip]
  exact dartColor_two f xy yx

/-- Pull the edge differences from the once-deleted map onto the darts of
the four-pole cut from the original map. -/
theorem cut_from_deleted_faces (H : Hypermap) [DecidableEq H.Dart] (ds : List H.Dart)
    (all : ∀ x, x ∈ ds) (cu : Cubic H) (simple : Simple H) (a : H.Dart)
    (f : (H.deleteEdgeSubtype a).FaceColoring) :
    ∃ c : OpenDart H a → Nat, OpenTait H a c ∧ EqualPairs H a c := by
  let K := H.deleteEdgeSubtype a
  let c := fun x => dartColor f (liftOpen H a x)
  refine ⟨c, ⟨fun x => dartColor_range f _, ?_, ?_⟩, terminal_equality H ds all cu simple a f⟩
  · intro x y he
    have hj : K.edge.f (liftOpen H a x) = liftOpen H a y :=
      Subtype.ext ((deleteEdgeSubtype_edge_val H a (liftOpen H a x)).trans he)
    change dartColor f (liftOpen H a x) = dartColor f (liftOpen H a y)
    rw [← hj, dartColor_flip]
  · intro x
    let y := turn H a x
    let z := turn H a y
    exact dartColor_three f
      (node_step (liftOpen H a x) (liftOpen H a y) rfl)
      (node_step (liftOpen H a y) (liftOpen H a z) rfl)
      (node_step (liftOpen H a z) (liftOpen H a x) (cu x.val).1)

end Tait.FourCut.Plane
