import Toroidal.DevelopedHeights

namespace Toroidal.RegionRows
open Dir HoneycombEuler PhysicalTiles RegionDevelopment DevelopedHeights
noncomputable section
variable {a b : ℤ}

/-- The actual lifted tiles of one specific component of the omitted dual graph. -/
def centers (c : Labels a b) (P : X a b → Cell) (r : Region c) : Set Cell :=
  {z | P (project a b z)=z ∧ region c (project a b z)=r}

private theorem adjacency (c : Labels a b) (P : X a b → Cell)
    (across : ∀ e : RegionEuler.Mesh.Omitted (keep c),
      P ((mesh a b).left e)-P ((mesh a b).right e)=delta e.val.2)
    (z : Cell) (d) (om : c (project a b (anchor z d)) d=d) :
    P (project a b (neighborCenter z d))-P (project a b z)=neighborCenter z d-z ∧
      region c (project a b (neighborCenter z d))=region c (project a b z) := by
  let e := (project a b (anchor z d),d)
  have keep0 : keep c e=false := decide_eq_false (not_not.mpr om)
  have diff := across ⟨e,keep0⟩
  have equal := cross_omitted c e om
  rcases incidence (a:=a) (b:=b) z d with ⟨hl,hr,hd⟩|⟨hr,hl,hd⟩
  · rw [hl,hr,hd] at diff; rw [hl,hr] at equal
    exact ⟨by simpa using congrArg Neg.neg diff,equal.symm⟩
  · rw [hl,hr,hd] at diff; rw [hl,hr] at equal
    exact ⟨diff,equal⟩

private theorem shift_project (z w : Cell) (eq : project a b z=project a b w) (d : Dir) :
    project a b (anchor z d)=project a b (anchor w d) ∧
    project a b (neighborCenter z d)=project a b (neighborCenter w d) := by
  cases d <;> simp only [anchor,neighborCenter,map_sub,map_add,eq,and_self]

private theorem region_height (c : Labels a b) (H : Cell → Cell)
    (phi : X a b → Cell) (hproj : ∀ x, project a b (phi x)=x)
    (across : ∀ e : RegionEuler.Mesh.Omitted (keep c),
      phi ((mesh a b).left e)-phi ((mesh a b).right e)=delta e.val.2)
    (step : ∀ z d, H (neighborCenter z d)=H z ↔ c (project a b (anchor z d)) d=d) :
    ∃ k : Region c → Cell, ∀ x, k (region c x)=H (phi x) := by
  refine ⟨Quot.lift (fun x => H (phi x)) ?_,fun _ => rfl⟩
  rintro _ _ ⟨⟨⟨x,d⟩,h⟩,rfl,rfl⟩
  have unused : c x d=d := not_not.mp (decide_eq_false_iff_not.mp h)
  let z := if d=up then phi x+(0,1) else phi x
  have anchor_eq : project a b (anchor z d)=x := by
    cases d <;> simp [z,anchor,hproj]
  let w := phi (project a b z)
  have hw : project a b w=project a b z := hproj _
  obtain ⟨ha,hn⟩ := shift_project w z hw d
  have om : c (project a b (anchor w d)) d=d := by simpa only [ha,anchor_eq] using unused
  have along := (adjacency c phi across w d om).1
  have start : phi (project a b w)=w := congrArg phi hw
  rw [start] at along
  have finish := sub_left_inj.mp along
  have equal : H (phi (project a b (neighborCenter z d)))=H (phi (project a b z)) := by
    rw [← hn,finish]; exact (step w d).2 om
  rcases incidence (a:=a) (b:=b) z d with ⟨hl,hr,_⟩|⟨hr,hl,_⟩
  · rw [anchor_eq] at hl hr; rw [hl,hr]; exact equal.symm
  · rw [anchor_eq] at hl hr; rw [hl,hr]; exact equal

/-- Every planar row of lifted tiles of a given region is an interval. All the
shared sides between successive tiles in that interval are genuinely omitted. -/
theorem row_convex [Fintype (X a b)] (c : Labels a b) (hc : Proper c) (cop : IsCoprime a b)
    (pos : 0<nBranch c) :
    ∃ phi : X a b → Cell, (∀ x, project a b (phi x)=x) ∧
      (∀ e : RegionEuler.Mesh.Omitted (keep c), phi ((mesh a b).left e)-phi ((mesh a b).right e)=delta e.val.2) ∧
      ∀ r z d n,
      z ∈ centers c phi r → advance d z n ∈ centers c phi r →
        (∀ i≤n, advance d z i ∈ centers c phi r) ∧
        ∀ i<n, c (project a b (anchor (advance d z i) d)) d=d := by
  classical
  obtain ⟨phi,hp,across⟩ := develop c hc cop pos
  obtain ⟨H,step,rows⟩ := straight_rows c hc
  obtain ⟨k,hk⟩ := region_height c H phi hp across step
  refine ⟨phi,hp,across,fun r z d n h₀ hₙ => ?_⟩
  have atHeight {p : Cell} (h : p ∈ centers c phi r) : H p=k r := by
    rw [← h.1,← hk,h.2]
  have omitted := rows z d n ((atHeight hₙ).trans (atHeight h₀).symm)
  refine ⟨?_,omitted⟩
  intro i hi
  induction i with
  | zero => simpa [advance] using h₀
  | succ i ih =>
    obtain ⟨located,label⟩ := ih (by omega)
    obtain ⟨diff,eq⟩ := adjacency c phi across (advance d z i) d (omitted i (by omega))
    rw [located] at diff
    rw [advance_succ]
    exact ⟨sub_left_inj.mp diff,eq.trans label⟩

end
end Toroidal.RegionRows
