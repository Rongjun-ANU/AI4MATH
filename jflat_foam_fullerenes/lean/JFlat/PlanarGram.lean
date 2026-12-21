/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.CollaredSum
import JFlat.GeometricGram

/-! Read every selected Gram bit on the actual collared planar
carrier. One viewpoint serves the entire block. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Roots

variable {w : Web} {b : Bool} {e l : Expression} {t : Frame} {j n : Nat}
  {K : Type} [Field K] (r : Roots K) {a : Bits} {d : Quad} {s : Square}

namespace Supported
variable (P : Supported w b e) (Q : Supported w b l) (V : View w)

def planarRecords := e.terms.attach.flatMap fun u => l.terms.attach.flatMap fun v =>
  (P.cutAt Q u v).planeList V u.val.dots v.val.dots

theorem plan_perm : (P.planarRecords Q V).Perm (P.records Q) :=
  List.Perm.flatMap_left e.terms.attach fun u _ =>
    List.Perm.flatMap_left l.terms.attach fun v _ =>
      (P.cutAt Q u v).permutation V u.val.dots v.val.dots

end Supported

def PlanarGram (t : Frame) (j n : Nat) (a : Bits) : Prop :=
  ∃ H : Rows t j n, ∃ V : View t.input.web[j]!, ∀ i k : Fin n,
    measured r ((H.supported k).planarRecords (H.supported i) V)
      ((t.v j k.val).degree + (t.v j i.val).degree)
      ((bitsAt a k.val).testBit i.val)

theorem move_record {x y : List Term} {d : Int} {b : Bool} (p : x.Perm y)
    (q : measured r y d b) : measured r x d b := by
  unfold measured
  rw [(p.map r.closedTerm).sum_eq]
  exact ⟨fun v hv => q.1 v (p.mem_iff.mp hv),q.2⟩

theorem on_plane (pos : 0 < n) (m : PhysicalGram r t j n a) : PlanarGram r t j n a := by
  obtain ⟨H,h⟩ := m
  obtain ⟨V⟩ := View.marked_view (H.supported ⟨0,pos⟩).marked
  exact ⟨H,V,fun i k => move_record r ((H.supported k).plan_perm (H.supported i) V) (h i k)⟩

structure PlanarGrams (t : Frame) (d : Quad) (s : Square) : Prop where
  l0 : PlanarGram r t 0 d.a s.g[0]!
  l1 : PlanarGram r t 1 d.b s.g[1]!
  k0 : PlanarGram r t 2 d.c s.g[2]!
  k1 : PlanarGram r t 3 d.d s.g[3]!

theorem planes_of_grams (pos : 0 < d.a ∧ 0 < d.b ∧ 0 < d.c ∧ 0 < d.d)
    (h : PhysicalGrams r t d s) : PlanarGrams r t d s :=
  ⟨on_plane r pos.1 h.l0,on_plane r pos.2.1 h.l1,on_plane r pos.2.2.1 h.k0,
    on_plane r pos.2.2.2 h.k1⟩

theorem planar_c30 :
    ∃ t s, cFrame = some t ∧ c30FromRotation = some s ∧ PlanarGrams r t cDims s := by
  obtain ⟨t,s,e,k,h⟩ := grams_c30 r
  exact ⟨t,s,e,k,planes_of_grams r (by decide) h⟩

theorem planar_w4 :
    ∃ raw t u z, wFrames = some (raw,t,u) ∧ w4FromRotation = some z ∧
      PlanarGram r raw 0 180 z.base[0]! ∧ PlanarGrams r t wSmall z.small ∧
      PlanarGrams r u wDims z.one := by
  obtain ⟨raw,t,u,z,e,k,x,y,g⟩ := grams_w4 r
  exact ⟨raw,t,u,z,e,k,on_plane r (by decide) x,planes_of_grams r (by decide) y,
    planes_of_grams r (by decide) g⟩

end
end JFlat.Disk.Spherical.Fixed
