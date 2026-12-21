/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripLocalBar
import JFlat.StripLocalVertex

/-! The only remaining link comparisons are at interior vertices.
The two end slices are handled by the product collars. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Set Topology Filter Tri
open Unbounded.Shell.Joint
open Rays (XYZ)
open scoped Classical
namespace StripChart

variable {p : Node} {x : XYZ}

theorem inner_node (m : PL.up p.point ∈ Ioo (0:ℝ) 3) : border p = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have i := m.1
  have j := m.2
  simp only [border,Bool.or_eq_true,beq_iff_eq] at e
  rcases e with h|h
  · norm_num [PL.up,Node.point,h] at i
  norm_num [PL.up,Node.point,h] at j

theorem inner_bar {e : Node × Node} (m : PL.up x ∈ Ioo (0:ℝ) 3)
    (g : OpenBar e x) : ¬(border e.1 ∧ e.1.h = e.2.h) := by
  rintro ⟨b,a⟩
  obtain ⟨t,_,_,rfl⟩ := g
  have f : PL.up (mix e.1.point e.2.point t) = PL.up e.1.point := by
    change (1-t) * e.1.point.2.2 + t * e.2.point.2.2 = e.1.point.2.2
    rw [same_level.mpr a]
    ring
  rw [f] at m
  exact Bool.eq_false_iff.mp (inner_node m) b

theorem sheet : Local.Same (sheets 2) (Set.univ : Set PL.Plane) := by
  have h := Local.packed (Local.valid Site.edge)
  rw [Local.vertical .edge [0,1] rfl rfl rfl] at h
  exact (h.back (Local.origin (by simp [Site.star,Star.graph]))).then_map Local.flat

theorem ordinary_vertex {S U : Set XYZ} {l : Spherical.Link}
    (m : x ∈ S) (r : x ∈ U ↔ l = .regular)
    (n : Neighborhood S x (Local.fan (Local.normal l)) 0) :
    Local.Ordinary S (S \ U) x := by
  cases l with
  | regular => exact .inl ⟨fun t => t.2 (r.mpr rfl),.inr (Local.carry n Local.flat)⟩
  | seam => exact .inr ⟨⟨m,fun i => by cases r.mp i⟩,.inl (Local.carry n Local.spine)⟩
  | tetra => exact .inr ⟨⟨m,fun i => by cases r.mp i⟩,.inr n⟩

end StripChart

namespace Triangulated
open StripChart
variable {a : Input} {j : ℕ} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
  {P : Strip a j V W}

theorem ordinaryOfLinks (B : Triangulated P)
    (h : ∀ p ∈ pool (scene a j), border p = false →
      Local.Same (Local.fan (graphAt p (atVertex (scene a j) p)))
        (Local.fan (Local.normal (shape j (centerNode a j) p))))
    (x : PL.Space) (hx : x ∈ P.support) (m : PL.up x ∈ Set.Ioo (0:ℝ) 3) :
    Local.Ordinary P.support (P.support \ P.regular) x := by
  have nm := stars_named B.links
  rcases B.exhaustive x hx with ⟨p,hp,rfl⟩|⟨e,he,g⟩|⟨A,a,g⟩
  · have k := inner_node m
    have l := Local.carry (vertex_chart B.embedded nm hp k) (h p hp k)
    rw [← B.carrier] at l
    exact ordinary_vertex hx (B.vertices hp).2.2.2.2 l
  · obtain ⟨_,n,a,r⟩ := B.edges he g
    have q := mt a.mp (inner_bar m g)
    have c := bar_chart B.embedded nm he (by omega) g
    rw [← B.carrier] at c
    rcases n.resolve_left q with n|n
    · rw [n] at c
      exact .inl ⟨fun t => t.2 (r.mpr (by omega)),.inr (Local.carry c sheet)⟩
    rw [n] at c
    exact .inr ⟨⟨hx,fun v => r.mp v n⟩,.inl c⟩
  · have c := face_chart B.embedded nm a g
    rw [← B.carrier] at c
    exact .inl ⟨fun t => t.2 (B.faces a g).2,.inr c⟩

end Triangulated

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
