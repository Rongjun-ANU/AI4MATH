import Tait.SphereParity

namespace Tait.Sphere

/-- A genus-zero tree-cotree certificate. The parent edges are a rooted forest
in the dual. The complementary primal edges can be peeled at vertices in order
of rank (two known ports determine the third). For a sphere map one may take
a dual spanning tree and its complementary primal spanning tree. -/
structure TreeCotree (m : Mesh F E) where
  parent : F → Option (E × F)
  height : F → Nat
  descends : ∀ v e u, parent v=some (e,u) → height u < height v
  joins : ∀ v e u, parent v=some (e,u) → either (m.ends e) v u
  rank : E → Nat
  cert : ∀ e, (∃ v u, parent v=some (e,u)) ∨ ∃ t∈m.triangles,
      (t.edges.a=e ∧ rank t.edges.b < rank e ∧ rank t.edges.c < rank e) ∨
      (t.edges.b=e ∧ rank t.edges.c < rank e ∧ rank t.edges.a < rank e) ∨
      (t.edges.c=e ∧ rank t.edges.a < rank e ∧ rank t.edges.b < rank e)

private def colorTree {m : Mesh F E} (p : TreeCotree m) (z : E → Bool) (v : F) : Bool :=
  match _h : p.parent v with
  | none => false
  | some (e,u) => z e != colorTree p z u
termination_by p.height v
decreasing_by exact p.descends _ _ _ _h

private def diff (m : Mesh F E) (f : F → Bool) (e : E) := f (m.ends e).1 != f (m.ends e).2

private theorem on_triangle (m : Mesh F E) (f : F → Bool) (t : Triangle F E) (ht : t∈m.triangles) :
    ((diff m f t.edges.a != diff m f t.edges.b) != diff m f t.edges.c) = false := by
  have get (e : E) (x y : F) (h : either (m.ends e) x y) : diff m f e = (f x != f y) := by
    rcases h with h|h <;> rw [diff,h] <;> cases f x <;> cases f y <;> rfl
  have ⟨a,b,c⟩ := m.incidence t ht
  rw [get _ _ _ a,get _ _ _ b,get _ _ _ c]
  cases f t.faces.a <;> cases f t.faces.b <;> cases f t.faces.c <;> decide

theorem tree_cotree_exact (m : Mesh F E) (p : TreeCotree m) : SimplyCoclosed m := by
  intro z closed
  let f := colorTree p z
  refine ⟨f,?_⟩
  have fromParent {v e u} (h : p.parent v=some (e,u)) : z e = diff m f e := by
    have eq : f v = (z e != f u) := by change colorTree p z v = _; rw [colorTree.eq_def p z v,h]
    rcases p.joins _ _ _ h with j|j <;> rw [diff,j] <;>
      dsimp only <;> rw [eq] <;> cases z e <;> cases f u <;> decide
  have vertex (a b c x y z : Bool) : ((a != b) != c)=false → ((x != y) != z)=false →
      ((b=y ∧ c=z) → a=x) ∧ ((c=z ∧ a=x) → b=y) ∧ ((a=x ∧ b=y) → c=z) := by
    cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> decide
  intro e
  change z e = diff m f e
  generalize hn : p.rank e = n
  induction n using Nat.strongRecOn generalizing e with
  | ind n ih =>
    rcases p.cert e with ⟨v,u,h⟩|⟨t,ht,h⟩
    · exact fromParent h
    · have rule := vertex _ _ _ _ _ _ (closed t ht) (on_triangle m f t ht)
      rcases h with ⟨he,hb,hc⟩|⟨he,hc,ha⟩|⟨he,ha,hb⟩ <;> subst e
      · exact rule.1 ⟨ih _ (by omega) _ rfl,ih _ (by omega) _ rfl⟩
      · exact rule.2.1 ⟨ih _ (by omega) _ rfl,ih _ (by omega) _ rfl⟩
      · exact rule.2.2 ⟨ih _ (by omega) _ rfl,ih _ (by omega) _ rfl⟩

end Tait.Sphere
