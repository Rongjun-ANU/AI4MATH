import Tait.ThetaParity
import Tait.EulerSphere
import Tait.TreeCotree

namespace Tait.Sphere

def PlaneMap.inc (m : PlaneMap V F E) : CubicIncidence E :=
  ⟨m.triangles.map Triangle.edges,m.edges,by simpa [List.flatMap_map,Function.comp_def] using m.twice⟩

private def shift (x : K) : Color := Fin.ofNat 3 (x.val-1)
private theorem properShift : ∀ a b c : K, valid a b c →
    colors (frame ⟨shift a,shift b,shift c⟩) = ⟨shift a,shift b,shift c⟩ := by decide

private theorem at_vertex : ∀ a b c d e f : K, valid a b c → valid d e f →
    branch (frame ⟨shift a,shift b,shift c⟩) (frame ⟨shift d,shift e,shift f⟩) =
      (a != d && b != e && c != f).toNat := by
  intro a b c d e f habc hdef
  have row : ∀ p q : Frame, branch p q =
      ((colors p).a != (colors q).a && (colors p).b != (colors q).b &&
        (colors p).c != (colors q).c).toNat := by decide
  have test : ∀ x y : K, x ≠ 0 → y ≠ 0 → (shift x != shift y) = (x != y) := by decide
  rw [row,properShift _ _ _ habc,properShift _ _ _ hdef]
  change (shift a != shift d && shift b != shift e && shift c != shift f).toNat = _
  rw [test _ _ habc.1 hdef.1,test _ _ habc.2.1 hdef.2.1,test _ _ habc.2.2.1 hdef.2.2.1]

theorem plane_even (m : PlaneMap V F E) (c d : E → K) (hc : proper m.toMesh c) (hd : proper m.toMesh d) :
    Theta.branching m.toMesh c d % 2 = 0 := by
  have good (f : E → K) (hf : proper m.toMesh f) : IsProper m.inc (shift ∘ f) := by
    intro t ht
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp ht
    exact properShift _ _ _ (hf v mem)
  have eq := even_branching m.inc _ _ (good c hc) (good d hd)
  have sum (vs : List (Triangle F E)) (sub : vs ⊆ m.triangles) :
      ((vs.map Triangle.edges).map (fun v => branch (frame (readStar (shift ∘ c) v))
        (frame (readStar (shift ∘ d) v)))).sum =
      (vs.filter (fun t => c t.edges.a != d t.edges.a && c t.edges.b != d t.edges.b && c t.edges.c != d t.edges.c)).length := by
    induction vs with
    | nil => rfl
    | cons t ts ih =>
      have ht := sub (show t ∈ t::ts by simp)
      have row := at_vertex _ _ _ _ _ _ (hc t ht) (hd t ht)
      have rest := ih (fun _ h => sub (by simp [h]))
      simp only [List.map_cons,List.sum_cons,rest]
      rw [show branch (frame (readStar (shift ∘ c) t.edges)) (frame (readStar (shift ∘ d) t.edges)) = _ from row]
      cases h : (c t.edges.a != d t.edges.a && c t.edges.b != d t.edges.b && c t.edges.c != d t.edges.c) <;> simp [h,Nat.add_comm]
  have e : n₃ m.inc (shift ∘ c) (shift ∘ d) = Theta.branching m.toMesh c d := sum m.triangles (fun _ h => h)
  rwa [←e]

def rename (s : Frame) (x : K) : K := if x=0 then 0 else Fin.ofNat 4 (((colors s).get (shift x)).val + 1)

private theorem row_rename : ∀ s a b c, valid a b c →
    ccw (rename s a) (rename s b) (rename s c) = (positive s == ccw a b c) := by decide

theorem relabel_invariant (m : PlaneMap V F E) (c : E → K) (hc : proper m.toMesh c) (s : Frame) :
    (signs m.toMesh (rename s ∘ c)).count true % 4 = (signs m.toMesh c).count true % 4 := by
  have eq : signs m.toMesh (rename s ∘ c) = (signs m.toMesh c).map (positive s == ·) := by
    unfold signs; rw [List.map_map]; apply List.map_congr_left; intro t ht
    exact row_rename _ _ _ _ (hc _ ht)
  rw [eq]
  have parity := (static_parity m.toMesh m.sphere_exact c hc).1
  have tally (xs : List Bool) : (xs.map (false == ·)).count true = xs.count false := by
    induction xs with | nil => rfl | cons x xs ih => cases x <;> simp at ih ⊢ <;> omega
  cases h : positive s
  · rw [tally]; exact parity.symm
  · simp

/-- Both parity conclusions, the colour-permutation statement, and invariance
across every move of cost at most two, on a finite spherical cubic map. -/
theorem vigneron_theta (m : PlaneMap V F E) (c : E → K) (hc : proper m.toMesh c) :
    ((signs m.toMesh c).count true % 4 = (signs m.toMesh c).count false % 4 ∧
     (signs m.toMesh c).count true % 2 = m.vertices.length/2 % 2) ∧
    (∀ s, (signs m.toMesh (rename s ∘ c)).count true % 4 = (signs m.toMesh c).count true % 4) ∧
    ∀ d, proper m.toMesh d → Theta.branching m.toMesh c d ≤ 2 →
      (signs m.toMesh c).count true % 4 = (signs m.toMesh d).count true % 4 := by
  have sphere := m.sphere_exact
  refine ⟨?_,relabel_invariant m c hc,fun d hd => Theta.small_preserves _ sphere c d hc hd⟩
  simpa only [m.triangleList,List.length_map] using static_parity _ sphere c hc

abbrev Coloring (m : PlaneMap V F E) := {c : E → K // proper m.toMesh c}
def mapCost (m : PlaneMap V F E) (x y : Coloring m) := Theta.branching m.toMesh x.val y.val
def residue (m : PlaneMap V F E) (x : Coloring m) := (signs m.toMesh x.val).count true % 4

theorem dual_parity_lower_bound (m : PlaneMap V F E) (both : ∃ x y : Coloring m, residue m x ≠ residue m y)
    {k} (connected : ConnectedAt (mapCost m) k) : 4 ≤ k :=
  dual_parity_obstruction _ _ (fun x y => plane_even m _ _ x.property y.property)
    (fun x y => (vigneron_theta m x.val x.property).2.2 y.val y.property) both connected

/-- A budget equal to the order of the graph joins every pair in one step,
so a least connecting budget exists for every finite plane cubic map. -/
private theorem exists_least_connecting (m : PlaneMap V F E) :
    ∃ k, LeastAt (ConnectedAt (mapCost m)) k := by
  have upper : ConnectedAt (mapCost m) m.vertices.length := by
    intro x y
    apply Walk.step (Walk.refl x)
    change (m.triangles.filter _).length ≤ m.vertices.length
    calc
      _ ≤ m.triangles.length := List.length_filter_le _ _
      _ = m.vertices.length := by rw [m.triangleList, List.length_map]
  generalize h : m.vertices.length = n at upper
  clear h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ j, j < n ∧ ConnectedAt (mapCost m) j
    · obtain ⟨j, hj, connected⟩ := earlier
      exact ih j hj connected
    · exact ⟨n, upper, fun j hj connected => earlier ⟨j, hj, connected⟩⟩

/-- The reconfiguration branching threshold of the plane map. -/
noncomputable def betaConn (m : PlaneMap V F E) : Nat := (exists_least_connecting m).choose

theorem betaConn_spec (m : PlaneMap V F E) :
    LeastAt (ConnectedAt (mapCost m)) (betaConn m) := (exists_least_connecting m).choose_spec

/-- Taking the minimum over the manuscript's even budgets gives the same threshold. -/
theorem betaConn_even_spec (m : PlaneMap V F E) :
    LeastAt (fun k => k % 2 = 0 ∧ ConnectedAt (mapCost m) k) (betaConn m) := by
  have least := betaConn_spec m
  have even : betaConn m % 2 = 0 := by
    apply Classical.byContradiction
    intro odd
    have smaller : betaConn m - 1 < betaConn m := by omega
    apply least.2 _ smaller
    intro a b
    apply (least.1 a b).map id
    intro x y bound
    change mapCost m x y ≤ betaConn m - 1
    have costEven : mapCost m x y % 2 = 0 := plane_even m _ _ x.property y.property
    omega
  exact ⟨⟨even, least.1⟩, fun j hj h => least.2 j hj h.2⟩

/-- Corollary 3.2 directly in terms of the manuscript's threshold. -/
theorem four_le_betaConn (m : PlaneMap V F E)
    (both : ∃ x y : Coloring m, residue m x ≠ residue m y) : 4 ≤ betaConn m :=
  dual_parity_lower_bound m both (betaConn_spec m).1

end Tait.Sphere
