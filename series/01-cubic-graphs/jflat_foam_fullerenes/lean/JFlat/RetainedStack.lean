/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RetainedCut

/-! Both pieces and their exact intersection in the closed stack.
The statements range over all extensions on both sides of the cut. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Stack
noncomputable section
open Set Topology Rays Radial Roots
variable {w : Web} {V : View w} (D E : Body V) (a : D.Traced) (b : E.Traced)
  (ok : Exhaust.Exact w (enumerate w).toList) (F : Color D E) (k : ℕ)

theorem retained_union :
    let p := splitPair D E a b ok F
    band F.val (· ≠ k) = D.retained p.2.1 k ∪ turn D E '' E.retained p.2.2 k := by
  let _ := D.finite
  let _ := E.finite
  let _ := finite_parts D E
  exact band_join (u:=smooth D E) (s:=D.regular) (t:=E.regular) (turn D E) rfl F.val k

theorem retained_inter (lo : D.Collared) :
    let p := splitPair D E a b ok F
    D.retained p.2.1 k ∩ turn D E '' E.retained p.2.2 k = closure (D.traceSet p.1.val k) := by
  let p := splitPair D E a b ok F
  apply D.intersection p.2.1 k a lo _
    ((turn D E).isClosedMap _ (E.retained_closed p.2.2 k))
  · rintro x ⟨m,y,n,t⟩
    obtain ⟨u,_,e,_⟩ := contact D E m (E.contained p.2.2 k n) t
    exact ⟨u,e⟩
  · rintro _ ⟨u,e,he,r,n,rfl⟩
    have v := (b.top u).mpr ⟨e,he,r⟩
    have ne : p.2.2.val (atom v) ≠ k := by rwa [b.agrees p.2.2 e he _ r v]
    exact ⟨_,mem_iUnion.mpr ⟨⟨_,ne⟩,subset_closure (mem_connectedComponentIn v)⟩,at_lid D E u⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Stack

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip
noncomputable section
open Set Topology Rays Radial Roots
variable {a : Input} {j : ℕ} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
  (P : Strip a j V W) (o : Bool) (D : Body (diagram (a:=a) (j:=j) V W o)) {c : Paint}
  (F : P.Color o D c) (k : ℕ)

theorem retained_union :
    band F.val (· ≠ k) = D.retained (P.restrict o D F).2 k ∪
      dock D o '' band (P.strip o D F.val) (· ≠ k) := by
  let _ := D.finite
  let _ := P.finite
  let _ := P.finite_whole o D
  exact band_join (u:=P.smooth o D) (s:=D.regular) (t:=P.regular) (dock D o) rfl F.val k

theorem retained_inter (h : D.Traced) (lo : D.Collared) :
    let p := P.restrict o D F
    D.retained p.2 k ∩ dock D o '' band (P.strip o D F.val) (· ≠ k) =
      closure (D.traceSet p.1.val k) := by
  let _ := P.finite
  let p := P.restrict o D F
  apply D.intersection p.2 k h lo _ ((dock D o).isClosedMap _ (closed_band _ _))
  · rintro x ⟨m,y,n,t⟩
    obtain ⟨u,e,_⟩ := P.seam o D m (band_inside _ _ P.subset P.compact.isClosed n) t
    exact ⟨u,e⟩
  · rintro _ ⟨u,e,he,r,n,rfl⟩
    have v := (P.openEdge o u 0 le_rfl zero_le_one).mpr ⟨e,he,r⟩
    have ne : P.strip o D F.val (atom v) ≠ k := by
      rw [P.contact o e he _ r v]
      have t : P.reads o p.1.val (P.strip o D F.val) := F.property.2.2.choose_spec.2
      rwa [t e he]
    exact ⟨_,mem_iUnion.mpr ⟨⟨_,ne⟩,subset_closure (mem_connectedComponentIn v)⟩,at_floor D o u⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Strip
