/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.GlobalPL
import JFlat.Push

/-! Conditions on individual incoming foams and on the incidence of
their facets. Construct the four evaluation laws from these conditions. -/
namespace JFlat.Disk.Roots
noncomputable section
open PL Topology

variable {K : Type} [Field K] {A B : Boundary} {t : Frame} {j : ℕ}
    {X : Inventory A} {r : Roots K}

/-- An index distinguishes actual colorings even if all of their
numerical invariants happen to coincide. -/
structure Incidence (w : Web) (u : Word) (c : Paint) (l : List Term) where
  restriction : Fin l.length ≃ {f : Facet w u.path → ℕ // Agrees w u.path c f}
  euler0 : ∀ i, (l.get i).c0 = euler u.path c 0
  euler1 : ∀ i, (l.get i).c1 = euler u.path c 1
  euler2 : ∀ i, (l.get i).c2 = euler u.path c 2
  marks : ∀ i, (l.get i).dots = ((u.path.flatMap dotLabels).map (hue c)).zip u.dots

theorem Incidence.read {w : Web} {u : Word} {c : Paint} {l : List Term}
    (D : Incidence w u c l) (act : Active w u.path) :
    l = record u.dots (sewn u.path c) := by
  have unique (i k : Fin l.length) : i = k :=
    D.restriction.injective (Subtype.ext (extension_unique
      (D.restriction i).property (D.restriction k).property))
  have ub : l.length ≤ 1 := by
    by_contra h
    have eq := congrArg Fin.val (unique ⟨0,by omega⟩ ⟨1,by omega⟩)
    contradiction
  unfold sewn
  split
  next ok =>
    obtain ⟨f,hf⟩ := (extension_iff act).mp ok
    let i := D.restriction.symm ⟨f,hf⟩
    have len : l.length = 1 := by have := i.isLt; omega
    have elem : l = [l.get i] := by
      obtain ⟨x,h⟩ := List.length_eq_one_iff.mp len
      subst l
      have eq : i = ⟨0,by simp⟩ := unique _ _
      rw [eq]
      rfl
    conv_lhs => rw [elem]
    simp [record,← D.euler0 i,← D.euler1 i,← D.euler2 i,← D.marks i]
  next ok =>
    have len : l.length = 0 := by
      by_contra h
      obtain ⟨f,hf⟩ := D.restriction ⟨0,by omega⟩
      exact ok ((extension_iff act).mpr ⟨f,hf⟩)
    exact List.length_eq_zero_iff.mp len

/-- The registration of a dotted, collared plan in the incoming
category has to come with its grading and its facet incidences. -/
structure DrawingData (t : Frame) (j : ℕ) (X : Inventory A) where
  atlas : PolygonAtlas
  U : Set Plane
  top : atlas.drawn t.input.web[j]! U
  register : ∀ u : Word, ∀ f : Plan t.input.web[j]! u.path U,
    f.tiled → IsClosedEmbedding f.build.2.pt → f.build.2.toSurface.flat →
    f.build.2.toSurface.slice 0 = ∅ →
    f.build.2.toSurface.slice ((u.path.length:ℝ)+1) = U →
    u.dots ∈ dots (u.path.countP fun z => z.r.length == 2) →
    ∃ x, X.degree x = u.deg ∧ Active t.input.web[j]! u.path ∧
      ∀ i < t.input.colors[j]!.size, Nonempty
        (Incidence t.input.web[j]! u (t.input.colors[j]!)[i]! (X.colors x i))

theorem DrawingData.disks (H : DrawingData t j X) : DiskData t j X where
  fill := by
    intro u m ds
    obtain ⟨f,hf⟩ := H.atlas.realize m H.top
    obtain ⟨a,b,c⟩ := f.embedding
    obtain ⟨x,d,act,colors⟩ := H.register u f hf a (f.built_flat hf) b c ds
    refine ⟨x,d,fun i hi => ?_⟩
    obtain ⟨D⟩ := colors i hi
    rw [D.read act]

structure Attachment (r : Roots K) (D : Saddle A B) (t : Frame) (j : ℕ) (lift : Bool)
    (x : r.CutData A t.input.colors[j]!.size)
    (y : r.CutData B t.input.colors[(j+1)%4]!.size) where
  drawing : DrawingData t j x.toInventory
  middle : MiddleData D t j x.toInventory y.toInventory
  integral : lift = true → ∃ z, x.evaluation.represents z (t.original j 127).deg
    (r.coordinates t j (t.original j 127))

theorem Attachment.glue {D : Saddle A B} {lift : Bool}
    {x : r.CutData A t.input.colors[j]!.size}
    {y : r.CutData B t.input.colors[(j+1)%4]!.size}
    (H : r.Attachment D t j lift x y) (ok : Interface.check t j = true) :
    r.Glue D t j lift x.evaluation y.evaluation :=
  ⟨DiskData.disk r H.drawing.disks,fun _ _ _ h => MiddleData.push r H.middle ok h,H.integral⟩

structure Drawings (r : Roots K) (D : Diagram) (t : Frame) (lift : Bool) where
  x : r.CutData D.L0 t.input.colors[0]!.size
  y : r.CutData D.L1 t.input.colors[1]!.size
  z : r.CutData D.K0 t.input.colors[2]!.size
  w : r.CutData D.K1 t.input.colors[3]!.size
  a : r.Attachment D.a t 0 lift x y
  b : r.Attachment D.b t 1 false y z
  c : r.Attachment D.c t 2 false z w
  d : r.Attachment D.d t 3 false w x

variable {D : Diagram}

def Drawings.field {lift : Bool} (X : r.Drawings D t lift) (ok : Interface.allFour t = true) :
    r.RealizesField D t lift := by
  simp only [Interface.allFour,Bool.and_eq_true] at ok
  exact ⟨X.x.evaluation,X.y.evaluation,X.z.evaluation,X.w.evaluation,
    X.a.glue ok.1.1.1,X.b.glue ok.1.1.2,X.c.glue ok.1.2,X.d.glue ok.2⟩

theorem embedded_c30 (e : cFrame = some t) (X : r.Drawings D t false)
    (bound : Reductions D cDims) : D.Ordinary cDims cRanks cHom ∧
    HasProfile ((X.field (Interface.c30 e)).geometric (Interface.c30 e)) cProfile :=
  field_c30 e (X.field (Interface.c30 e)) bound

theorem embedded_w4 {raw u : Frame} (e : wFrames = some (raw,t,u))
    (bound : Reduced D.L1 168 ∧ Reduced D.K0 72 ∧ Reduced D.K1 84) :
    (Generated D.L0 raw → ∀ X : r.Drawings D t false, D.Ordinary wSmall wRanks wHom ∧
      HasProfile ((X.field (Interface.w4 e).2.1).geometric (Interface.w4 e).2.1) wProfile) ∧
    (Reduced D.L0 180 → ∀ X : r.Drawings D u true, D.Ordinary wDims wGeneric acyclic ∧
      HasProfile ((X.field (Interface.w4 e).2.2).geometric (Interface.w4 e).2.2) emptyProfile) :=
  ⟨fun g X => (field_w4 e bound).1 g (X.field (Interface.w4 e).2.1),
   fun g X => (field_w4 e bound).2 g (X.field (Interface.w4 e).2.2)⟩

end
end JFlat.Disk.Roots
