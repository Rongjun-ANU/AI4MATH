/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.HalfMotion

/-! The quotient identifies representatives related by an ambient
motion of the original half-space. Intermediate stages are continuous
in both directions. Only the endpoint needs affine charts. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Extension
open PL (xy atLevel)

structure Travel {l : ℝ} (r : Relative l) where
  stage : ℝ → Relative l
  continuous : ContinuousOn (fun p : ℝ × XYZ => (stage p.1).f p.2) {p | PL.up p.2 ≤ l}
  inverse : ContinuousOn (fun p : ℝ × XYZ => (stage p.1).g p.2) {p | PL.up p.2 ≤ l}
  start : ∀ x ∈ half l, (stage 0).f x = x
  finish : stage 1 = r

structure Match (A B : Half V) where
  level : A.level = B.level
  map : Relative A.level
  pieces : map.Domains A.support
  support : map.f '' A.support = B.support
  singular : map.f '' A.singular = B.singular

namespace Match
variable {A B : Half V} (s : Match A B) (h : PL.Polygonal V.diagram)

def change : Change (A.collar h) (B.collar h) where
  map := s.map.paste
  charts := s.map.collar_charts s.pieces (PL.Cone.uniform A.poly 0).1 A.below
    (Sweep.covered (A.surface h))
  support := by
    change s.map.paste '' pad A.level A.support = pad B.level B.support
    rw [← s.level]
    exact s.map.padded A.below (by rw [s.level]; exact B.below) s.support
  singular := by
    change s.map.paste '' pad A.level A.singular = pad B.level B.singular
    rw [← s.level]
    exact s.map.padded A.wires (by rw [s.level]; exact B.wires) s.singular
  lid u := by
    change s.map.paste (atLevel u (A.level+1)) = atLevel u (B.level+1)
    rw [← s.level]
    exact s.map.upper (show A.level ≤ A.level+1 by linarith)

def motion (t : Travel s.map) : Motion (s.change h) where
  stage u := (t.stage u).paste
  continuous := continuous_if_le (Relative.low.comp continuous_snd) continuous_const
    t.continuous continuous_snd.continuousOn (fun p e => (t.stage p.1).lid_f p.2 e)
  inverse := continuous_if_le (Relative.low.comp continuous_snd) continuous_const
    t.inverse continuous_snd.continuousOn (fun p e => (t.stage p.1).lid_g p.2 e)
  start x := by
    rcases le_total (PL.up x) A.level with a|a
    · exact ((t.stage 0).lower a).trans (t.start x a)
    exact (t.stage 0).upper a
  finish := by rw [t.finish]; rfl
  fixed u _ v := (t.stage u).upper (show A.level ≤ A.level+1 by linarith)

theorem member {x : XYZ} (m : x ∈ A.regular) : s.map.f x ∈ B.regular := by
  refine ⟨s.support ▸ mem_image_of_mem s.map.f m.1,?_⟩
  intro q
  obtain ⟨y,k,e⟩ := (show s.map.f x ∈ s.map.f '' A.singular by rwa [s.singular])
  have a : y = x := s.map.paste.injective
    (by rw [s.map.lower (A.wires _ k),s.map.lower (A.flat _ m),e])
  exact m.2 (a ▸ k)

def send (x : ↥A.regular) : ↥B.regular := ⟨s.map.f x.val,s.member x.property⟩

def marked := (A.dots.map fun x => atom (s.member x.property)).Perm
  (B.dots.map fun y => atom y.property)

theorem carry (p : (A.dots.map s.send).Perm B.dots) : s.marked := by
  have z := p.map fun x => atom x.property
  rw [List.map_map] at z
  exact z

theorem dotted (p : s.marked) : (s.change h).dotted := by
  let j := B.parts h
  have e (x : ↥A.regular) :
      (s.change h).parts (atom (A.appendDot x).property) = j (atom (s.member x.property)) := by
    have m := (s.change h).mem.mpr (show x.val ∈ (A.collar h).regular from (A.appendDot x).property)
    have n := (B.appendDot (s.send x)).property
    refine (transfer_at (s.change h).map.isEmbedding (s.change h).regular (A.appendDot x).property m).trans (Eq.trans ?_
      (extend_at B.flat (B.padded h) (s.member x.property) n).symm)
    apply Subtype.ext
    change connectedComponentIn _ (s.map.paste x.val) = connectedComponentIn _ (s.map.f x.val)
    rw [s.map.lower (A.flat _ x.property)]
  unfold Change.dotted
  change ((A.dots.map A.appendDot).map _).Perm ((B.dots.map B.appendDot).map _)
  erw [List.map_map,List.map_map]
  have z := p.map j
  rw [List.map_map,List.map_map] at z
  refine List.Perm.trans (List.Perm.of_eq (List.map_congr_left (fun x _ => e x)))
    (z.trans (List.Perm.of_eq (List.map_congr_left ?_)))
  exact fun y _ => extend_at B.flat (B.padded h) y.property (B.appendDot y).property

theorem pairing (d : s.marked) (k : AtRim V) (T : Body V) (p : T.Traced)
    {b : Bool} (m : (w,b) ∈ Disk.marked) :
    (Stack.close (A.collar h).body T ((A.collar h).trace k) p k.2.2).ordinary =
      (Stack.close (B.collar h).body T ((B.collar h).trace k) p k.2.2).ordinary :=
  (s.change h).pairing (s.dotted h d) k T p m

end Match

structure Selection where
  accepts : ∀ {w : Web} {V : View w}, Half V → Prop

def Selection.extend (R : Selection) : Class where
  accepts D := ∃ (A : Half _) (h : PL.Polygonal _), R.accepts A ∧ A.collar h = D

theorem Selection.admits {R : Selection} {A : Half V} (p : R.accepts A)
    (h : PL.Polygonal V.diagram) : R.extend.accepts (A.collar h) := ⟨A,h,p,rfl⟩

variable {a : Input} {G : Geometry a} {R : Selection} {b : Bool} (m : (w,b) ∈ Disk.marked)
  (k : AtRim V) (g : Realized G) (l : Corners a)
  (H : InputAt (family G R.extend V m)) (P : Points.Expansion (family G R.extend V m))

theorem identifies {A B : Half V} (p : R.accepts A) (q : R.accepts B)
    (h : PL.Polygonal V.diagram) (s : Match A B) (d : s.marked) (t : Travel s.map) :
    Quot.mk (identify m g l H P isotopy k).step (generator m k G (A.collar h) (Selection.admits p h)) =
      Quot.mk (identify m g l H P isotopy k).step (generator m k G (B.collar h) (Selection.admits q h)) :=
  represented m k g l H P (Selection.admits p h) (Selection.admits q h) (s.change h)
    (s.dotted h d) isotopy ⟨s.motion h t⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
