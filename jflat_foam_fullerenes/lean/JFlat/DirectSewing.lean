/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.NoOverlap
import JFlat.RetainedUnion

/-! Construct the four induced maps before using the closed-foam
input. The equality of sums follows from a bijection preserving each
retained surface and its count. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
noncomputable section
open Set Topology Rays Radial Roots Interface

namespace Cut

theorem Same.retained {S T : Sheet} (h : Same S T) :
    ∃ e : S.Color ≃ T.Color, ∀ f, Agrees S T f.val (e f).val ∧
      ∀ k < 3, band f.val (· ≠ k) = band (e f).val (· ≠ k) ∧ S.chi f k = T.chi (e f) k := by
  let _ := S.finite
  let _ := T.finite
  obtain ⟨e,u⟩ := h.colors
  refine ⟨e,fun f => ⟨(u f).1,fun k hk => ⟨?_,(u f).2.1 k hk⟩⟩⟩
  rw [← closure_chosen,← closure_chosen]
  apply congrArg closure
  ext x
  constructor
  · rintro ⟨m,n⟩
    have t : x ∈ T.regular := h.regular ▸ m
    exact ⟨t,by rwa [← (u f).1 x x m t rfl]⟩
  · rintro ⟨m,n⟩
    have t : x ∈ S.regular := h.regular.symm ▸ m
    exact ⟨t,by rwa [(u f).1 x x t m rfl]⟩
end Cut

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open MarkedInput Sewn

theorem zero_of_closed {A B C : Boundary} (f : Saddle A B) (g : Saddle B C)
    (h : ∀ x y, B.closed (f.glue x) (g.reflect y) = 0) :
    g.induced.comp f.induced = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := A.radical.mkQ_surjective v
  change g.induced (f.induced (A.classOf z)) = 0
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => simp only [map_add,a,b,add_zero]
  | single x k =>
    have e : Finsupp.single x k = k • A.gen x := by simp [Boundary.gen]
    rw [e,map_smul,map_smul,map_smul]
    suffices g.induced (f.induced (A.classOf (A.gen x))) = 0 by rw [this,smul_zero]
    apply C.inspect_injective
    funext y
    rw [f.induced_class,g.induced_class,C.inspect_class,g.slide_free,f.slide_free,
      A.close_gen,map_zero,Pi.zero_apply]
    exact (f.slide x (g.reflect y)).symm.trans (h x y)

namespace Foam
variable {t : Frame} {j : ℕ} {G : Geometry t.input} {X : View t.input.web[j]!}
  {Y : View t.input.web[(j+1)%4]!}
  (m : MarkedInput.Active t.input j) (n : MarkedInput.Active t.input ((j+1)%4))
  (P : Strip t.input j X Y) (use : Uses G P) (ok : Interface.allFour t = true) (hj : j < 4)

def junction (D : Foam G X) (E : Foam G Y) : Sewn.Cut :=
  ⟨t.input,j,X,Y,P,D.body,E.body,D.traced,E.traced,
   (forward m n P use ok hj D).traced,(backward m n P use ok hj E).traced,
   Exhaust.all_eight m.marked,Exhaust.all_eight n.marked,edge_twice m.marked,edge_twice n.marked,
   ready m.colors n.colors hj (Roots.cert_at ok hj)⟩

theorem change_cut (D : Foam G X) (E : Foam G Y) :
    Cut.Same ((forward m n P use ok hj D).sheet E (Exhaust.all_eight n.marked))
      (D.sheet (backward m n P use ok hj E) (Exhaust.all_eight m.marked)) :=
  (junction m n P use ok hj D E).same

def direct :
    Saddle (boundary G X (Exhaust.all_eight m.marked)) (boundary G Y (Exhaust.all_eight n.marked)) :=
  ⟨forward m n P use ok hj,backward m n P use ok hj,
   fun D E => (change_cut m n P use ok hj D E).scalar⟩

theorem adjacent {Z : View t.input.web[((j+1)%4+1)%4]!}
    (o : MarkedInput.Active t.input (((j+1)%4+1)%4)) (Q : Strip t.input ((j+1)%4) Y Z)
    (q : Uses G Q) (h : (j+1)%4 < 4) :
    (direct n o Q q ok h).induced.comp (direct m n P use ok hj).induced = 0 := by
  apply zero_of_closed
  intro D E
  let U := forward m n P use ok hj D
  let V := backward n o Q q ok h E
  exact empty_sheet (U.sheet V (Exhaust.all_eight n.marked))
    (no_color P Q D.body E.body D.traced E.traced (ready m.colors n.colors hj (Roots.cert_at ok hj))
      (ready n.colors o.colors h (Roots.cert_at ok h)) U.traced V.traced (Exhaust.all_eight n.marked))

end Foam

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
