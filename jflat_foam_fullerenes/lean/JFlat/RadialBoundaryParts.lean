/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialBoundaryLink
import JFlat.ShellAtlas
import JFlat.CollarParts

/-! Connected components on the actual regular locus and finite wires
on the actual singular locus, including the added vertical seams. -/
namespace JFlat.Disk.Unbounded.Shell.Boundary
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane xy up atLevel)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space} {r : ℝ}
open Spherical.Fixed (Components atom)
open Extension (flatten)
variable {R : Sketch} {w : Web} {p : Path} {b : Bool} {A : Tape} {V Z : Set Space}
  {c : Paint} {k : ℕ} {C : Camera (radius p)}

namespace Camera
variable (F : Camera r)

private def pre (r : ℝ) (S : Set Space) := {x : solid r | x.val ∈ S}

private theorem forget (s : S ⊆ solid r) : Subtype.val '' pre r S = S := by
  ext x
  exact ⟨fun ⟨_,m,e⟩ => e ▸ m,fun m => ⟨⟨x,s m⟩,m,rfl⟩⟩

private theorem push (s : S ⊆ solid r) : (fun x : solid r => F.map x.val) '' pre r S = F.map '' S := by
  conv => rhs; rw [← forget s,image_image]

def parts (s : S ⊆ solid r) : Components S ≃ Components (F.collared S) :=
  ((Spherical.Fixed.transfer IsEmbedding.subtypeVal (forget s)).symm.trans
    (Spherical.Fixed.transfer F.embedding.isEmbedding (F.push s))).trans
  (Extension.extend (F.below s) rfl)

theorem at_point (s : S ⊆ solid r) (m : x ∈ S) (n : y ∈ F.collared S)
    (e : F.map x = flatten 3 y) : F.parts s (atom m) = atom n := by
  let z : solid r := ⟨x,s m⟩
  have u : z ∈ pre r S := m
  have j : F.map x ∈ F.map '' S := mem_image_of_mem _ m
  have a := Spherical.Fixed.transfer_at IsEmbedding.subtypeVal (forget s) u m
  have b := Spherical.Fixed.transfer_at F.embedding.isEmbedding (F.push s) u j
  change (Extension.extend (F.below s) rfl)
    (Spherical.Fixed.transfer F.embedding.isEmbedding (F.push s)
      ((Spherical.Fixed.transfer IsEmbedding.subtypeVal (forget s)).symm (atom m))) = _
  have a' : (Spherical.Fixed.transfer IsEmbedding.subtypeVal (forget s)).symm (atom m) =
      atom u := (Equiv.symm_apply_eq _).mpr a.symm
  have b' : Spherical.Fixed.transfer F.embedding.isEmbedding (F.push s) (atom u) = atom j := b
  have q : atom j = atom (Extension.contracted n) := Subtype.ext (by simp [Spherical.Fixed.atom,e])
  rw [a',b',q]
  exact Extension.extend_back (F.below s) rfl n.2 n

theorem basic (s : S ⊆ solid r) (m : x ∈ S) : F.map x ∈ F.collared S :=
  Extension.into (F.below s) (mem_image_of_mem _ m)

theorem base (s : S ⊆ solid r) (m : x ∈ S) :
    F.parts s (atom m) = atom (F.basic s m) :=
  F.at_point s m (F.basic s m) (Extension.fixed (F.bounds (s m)).2).symm

theorem difference (s : S ⊆ solid r) (t : T ⊆ S) :
    F.collared S \ F.collared T = F.collared (S \ T) := by
  rw [collared,collared,collared,Extension.remove,(F.inj.mono s).image_sdiff,
    inter_eq_self_of_subset_right t]

theorem mono (s : S ⊆ T) : F.collared S ⊆ F.collared T :=
  fun _ m => ⟨m.1,image_mono s m.2⟩

theorem near (s : S ⊆ solid r) (f : Components (F.collared S) → ℕ) (k : ℕ) :
    MapsTo F.map (nearColor (f ∘ F.parts s) k) (nearColor f k) := by
  have m : MapsTo F.map {x | ∃ h : x ∈ S, (f ∘ F.parts s) (atom h) = k}
      {x | ∃ h : x ∈ F.collared S, f (atom h) = k} := by
    rintro x ⟨h,u⟩
    exact ⟨F.basic s h,by rw [← F.base s h]; exact u⟩
  exact m.closure_of_continuousOn (F.cont.mono
    (closure_minimal (fun _ ⟨h,_⟩ => s h) (compact_solid _).isClosed))

theorem finite {S : Set Space} (s : S ⊆ solid r) [Finite (Components S)] :
    Finite (Components (F.collared S)) := Finite.of_equiv _ (F.parts s)

end Camera

namespace Lift
variable (D : StackProof w b p R A V Z)
  (H : C.Fits (region A all) (rim R p all))

theorem source (H : C.Fits (region A all) (rim R p all)) (Z : Set Space) :
    openPart A Z ⊆ solid (radius p) := sdiff_subset.trans H.inside

include H D in
theorem regular : C.collared (region A all) \ C.collared Z = C.collared (openPart A Z) :=
  C.difference H.inside D.parts.inside

include H D in
theorem finite : Finite (Components (C.collared (openPart A Z))) := by
  let _ := D.finite
  exact C.finite (source H _)

include H D in
theorem top_sites : {u | atLevel u 3 ∈ C.map '' Z}.Finite := by
  apply (D.graph.finite.image (fun v => xy (C.map (radius p • v)))).subset
  rintro u ⟨x,m,e⟩
  have g : x ∈ rim R p all := H.iff_top.mpr ⟨D.parts.inside m,congrArg PL.up e⟩
  obtain ⟨v,n,rfl⟩ := g
  exact ⟨v,(D.parts.rim _ ((D.wires.part all).2 _ n)).mp m,congrArg xy e⟩

private theorem vertical {U : Set Plane} (h : U.Finite) :
    Wires (⋃ u ∈ U, Between (atLevel u 3) (atLevel u 4)) := by
  induction U, h using Set.Finite.induction_on with
  | empty => simp; exact .nil
  | insert _ _ ih =>
    rw [biUnion_insert]
    exact Pieces.cons ⟨_,_,rfl⟩ ih

include H D in
theorem wires : Wires (C.collared Z) := by
  let U := {u | atLevel u 3 ∈ C.map '' Z}
  have eq : Extension.column 3 (C.map '' Z) =
      ⋃ u ∈ U, Between (atLevel u 3) (atLevel u 4) := by
    have g (u : Plane) (t : ℝ) :
        ray (atLevel u 3) (atLevel u 4) t = atLevel u (3+t) := by
      ext <;> simp [ray,atLevel] <;> ring
    ext y
    simp only [mem_iUnion,Between,mem_image]
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨xy y,c,PL.up y-3,⟨by linarith,by linarith⟩,?_⟩
      rw [g,add_sub_cancel]
      rfl
    · rintro ⟨u,c,t,⟨a,b⟩,rfl⟩
      rw [g]
      change 3 ≤ 3+t ∧ 3+t ≤ 3+1 ∧ _
      exact ⟨by linarith,by linarith,c⟩
  have s := D.parts.inside.trans H.inside
  rw [C.collar_points s,eq]
  exact Pieces.join (C.wires D.parts.wires s) (vertical (top_sites D H))

end Lift
end
end JFlat.Disk.Unbounded.Shell.Boundary
