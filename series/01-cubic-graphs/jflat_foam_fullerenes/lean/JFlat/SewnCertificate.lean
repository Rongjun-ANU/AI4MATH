/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnSeams
import JFlat.SewnRetained

/-! Geometry, component labels and the retained subcomplex on one
    and the same triangulation. The local assertions describe all
    points of the support, including the two boundary levels. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Rays Set

variable {a : Input} {j : Nat} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}

structure Triangulated (P : Strip a j V W) : Prop where
  carrier : P.support = support (scene a j)
  smooth : P.regular = regular a j (scene a j)
  labels : ∀ A ∈ scene a j, ∀ x ∈ Closed A, ∀ m : x ∈ P.regular, atom m = P.face A.owner
  embedded : test (scene a j) = true
  joined : Film.joined a j = true
  product : rails a j = true
  links : stars a j = true
  count : tally a j = true
  seams : branching a j = true

namespace Triangulated
variable {P : Strip a j V W} (B : Triangulated P)
include B

theorem regular_locus : P.regular = P.support \ singular (scene a j) := by
  rw [B.carrier,B.smooth,regular_complement B.embedded B.product B.joined B.links B.seams]

theorem triangles :
    (scene a j).Nodup ∧ ∀ A ∈ scene a j, Independent A.p.point A.q.point A.r.point :=
  ⟨no_duplicates (stars_named B.links),fun _ m => independent B.embedded (stars_named B.links) m⟩

theorem neighborhoods {x : XYZ} {L : List Cell} (h : Incident (scene a j) x L) :
    ∃ U : Set XYZ, IsOpen U ∧ x ∈ U ∧ U ∩ P.support = U ∩ support L := by
  rw [B.carrier]
  exact local_union h

theorem exhaustive (x : XYZ) (m : x ∈ P.support) : Stratum (scene a j) x :=
  strata (B.carrier ▸ m)

theorem vertices {p : Node} (hp : p ∈ pool (scene a j)) :
    let L := atVertex (scene a j) p
    let l := shape j (centerNode a j) p
    Incident (scene a j) p.point L ∧
    (arms p L).length = (if border p then 3 else 0) ∧
    Germ.Model (graphAt p L) l ∧
    (incidentLines (tripleLines (scene a j)) p).length = arity p l ∧
    (p.point ∈ P.regular ↔ l = .regular) := by
  obtain ⟨m,r,g,k⟩ := at_node B.embedded B.product B.joined B.links hp
  exact ⟨m,r,g,arity_eq B.seams hp,by rwa [B.smooth]⟩

theorem edges {e : Node × Node} {x : XYZ} (he : e ∈ bars (scene a j)) (m : OpenBar e x) :
    let L := atBar (scene a j) e
    Incident (scene a j) x L ∧
    (L.length = 1 ∨ L.length = 2 ∨ L.length = 3) ∧
    (L.length = 1 ↔ border e.1 ∧ e.1.h = e.2.h) ∧
    (x ∈ P.regular ↔ L.length ≠ 3) := by
  rw [B.smooth]
  exact at_edge B.embedded B.product B.joined B.links he m

theorem faces {A : Cell} {x : XYZ} (ha : A ∈ scene a j) (m : Interior A x) :
    Incident (scene a j) x [A] ∧ x ∈ P.regular := by
  rw [B.smooth]
  exact at_interior B.embedded B.links ha m

theorem central :
    let z := centerNode a j
    z ∈ pool (scene a j) ∧
    Germ.Model (graphAt z (atVertex (scene a j) z))
      (if j = 0 then .tetra else if j = 2 then .regular else .seam) ∧
    ∀ p ∈ pool (scene a j), p ≠ z →
      Germ.Model (graphAt p (atVertex (scene a j) p)) .seam := by
  have m := stars_center B.links
  refine ⟨m,?_,?_⟩
  · simpa [shape] using (B.vertices m).2.2.1
  · intro p hp ne
    simpa [shape,ne] using (B.vertices hp).2.2.1

theorem attachment (k : Nat) (H : Model a) (o : Bool) (D : Body (diagram (a:=a) (j:=j) V W o))
    (R : Ready a j) (src : Exhaust.Exact (graph a j o) (enumerate (graph a j o)).toList)
    (dst : Exhaust.Exact (graph a j (!o)) (enumerate (graph a j (!o))).toList)
    (tr : D.Traced) {d : Paint} (U : P.Color o D d) (hk : k < 3) :
    let b := P.restrict o D U
    let F := P.strip o D U.val
    (P.attach o D tr).count d U k = D.count b.1.val b.2 k +
      euler (scene a j) (F ∘ P.face) k - webEuler (graph a j o) (hue b.1.val) k :=
  counted P B.links B.count B.joined k H o D R src dst tr U hk

end Triangulated

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
