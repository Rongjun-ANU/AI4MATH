import ParityTunneling.ProtectedRotation
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Faces are the cycles of turn after dart reversal. Expansion lengthens
old facial walks and creates one triangular face for each selected vertex. -/
namespace ParityTunneling.ProtectedFaces
open Tait Tait.Truncation
open Tait.Nanotube.Connectivity (Path)
open Truncation ProtectedIterates ProtectedRotation
def step {G : Graph V} (R : Rotation G) (d : Dart V) := turn (R.twin d)
def faces {G : Graph V} (R : Rotation G) : Setoid (Dart V) where
  r := Path (fun a b => step R a=b)
  iseqv := ⟨Path.refl,Path.symm,Path.trans⟩
abbrev Face {G : Graph V} (R : Rotation G) := Quotient (faces R)
def face {G : Graph V} (R : Rotation G) (d : Dart V) : Face R := Quotient.mk _ d
theorem face_step {G : Graph V} (R : Rotation G) (d : Dart V) : face R d=face R (step R d) :=
  Quotient.sound (Path.edge rfl)
private theorem constant {X B : Type} (f : X → X) (g : X → B) (one : ∀ x, g x=g (f x)) {a b}
    (p : Path (fun x y => f x=y) a b) : g a=g b := by
  induction p with
  | refl => rfl
  | edge h => exact h ▸ one _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
private theorem extStep {G : Graph V} (R : Rotation G) (s : V → Bool) (d : Dart V) :
    step (growRotation R s) (pack (.ext d)) =
      if h : s (R.twin d).1=true then pack (.pos ⟨_,h⟩ (R.twin d).2) else pack (.ext (step R d)) := by
  change turn (grownTwin R s (pack (.ext d)))=_
  rw [twin_pack,reverse]; by_cases h : s (R.twin d).1=true <;> simp [step,turn,pack,outerPort,attach,h]
private theorem posStep {G : Graph V} (R : Rotation G) {s : V → Bool} (v : Selected s) (i : Port) :
    step (growRotation R s) (pack (.pos v i))=pack (.ext (v.val,i+1)) := by
  change turn (grownTwin R s (pack (.pos v i)))=_
  rw [twin_pack]; simp [turn,pack,reverse,outerPort,v.property]
private theorem negStep {G : Graph V} (R : Rotation G) {s : V → Bool} (v : Selected s) (i : Port) :
    step (growRotation R s) (pack (.neg v i))=pack (.neg v (i-1)) := by
  change turn (grownTwin R s (pack (.neg v i)))=_
  rw [twin_pack]; rfl
private def tag {G : Graph V} (R : Rotation G) {s : V → Bool} : Dir s → Face R ⊕ Selected s
  | .ext d => .inl (face R d)
  | .pos v i => .inl (face R (v.val,i+1))
  | .neg v _ => .inr v
private theorem tagStep {G : Graph V} (R : Rotation G) (s : V → Bool) (d : Dart (Point s)) :
    tag R (unpack d)=tag R (unpack (step (growRotation R s) d)) := by
  rw [← pack_unpack d]
  cases unpack d with
  | ext x =>
    rw [unpack_pack,extStep]; split <;> rw [unpack_pack] <;> exact congrArg Sum.inl (face_step R x)
  | pos v i => rw [unpack_pack,posStep,unpack_pack]; rfl
  | neg v i => rw [unpack_pack,negStep,unpack_pack]; rfl
private def project {G : Graph V} (R : Rotation G) (s : V → Bool) : Face (growRotation R s) → Face R ⊕ Selected s :=
  Quotient.lift (fun d => tag R (unpack d)) (fun _ _ p => constant _ _ (tagStep R s) p)
private theorem oldStep {G : Graph V} (R : Rotation G) (s : V → Bool) (d : Dart V) :
    face (growRotation R s) (pack (.ext d))=face (growRotation R s) (pack (.ext (step R d))) := by
  have h := face_step (growRotation R s) (pack (.ext d))
  rw [extStep] at h
  split at h
  · rename_i hv
    have p := face_step (growRotation R s) (pack (.pos ⟨(R.twin d).1,hv⟩ (R.twin d).2))
    rw [posStep] at p
    exact h.trans p
  · exact h
private def includeOld {G : Graph V} (R : Rotation G) (s : V → Bool) : Face R → Face (growRotation R s) :=
  Quotient.lift (fun d => face _ (pack (.ext d))) (fun _ _ p => constant _ _ (oldStep R s) p)
private theorem triangle {G : Graph V} (R : Rotation G) {s : V → Bool} (v : Selected s) (i : Port) :
    face (growRotation R s) (pack (.neg v 0))=face (growRotation R s) (pack (.neg v i)) := by
  have e (i : Port) := (face_step (growRotation R s) (pack (.neg v i))).trans (congrArg (face _) (negStep R v i))
  rcases ports i with rfl|rfl|rfl
  · rfl
  · exact (e 1).symm
  · exact e 0
private def includeFace {G : Graph V} (R : Rotation G) (s : V → Bool) : Face R ⊕ Selected s → Face (growRotation R s) :=
  Sum.elim (includeOld R s) (fun v => face _ (pack (.neg v 0)))
def growth {G : Graph V} (R : Rotation G) (s : V → Bool) : Face (growRotation R s) ≃ Face R ⊕ Selected s where
  toFun := project R s
  invFun := includeFace R s
  left_inv q := by
    induction q using Quotient.inductionOn with | _ d =>
      change includeFace R s (tag R (unpack d))=face _ d
      rw [← pack_unpack d,unpack_pack]
      cases unpack d with
      | ext x => rfl
      | pos v i =>
        exact ((face_step (growRotation R s) (pack (.pos v i))).trans (congrArg (face _) (posStep R v i))).symm
      | neg v i => exact triangle R v i
  right_inv q := by
    cases q with
    | inl q =>
      induction q using Quotient.inductionOn with | _ d =>
        change tag R (unpack (pack (.ext d)))=_
        rw [unpack_pack]; rfl
    | inr v =>
      change tag R (unpack (pack (.neg v 0)))=_
      rw [unpack_pack]; rfl

private def walk : Nat → Dart ProtectedSeed.V → Dart ProtectedSeed.V
  | 0,d => d
  | n+1,d => step seed (walk n d)
private def code (d : Dart ProtectedSeed.V) := d.1.val*3+d.2.val
private def root (d : Dart ProtectedSeed.V) : Dart ProtectedSeed.V :=
  ((List.range 6).map (fun i => walk i d)).foldl (fun a b => if code a≤code b then a else b) d
private def roots := Finset.univ.image root
private theorem constant_root : ∀ d, root d=root (step seed d) := by native_decide
private theorem reaches : ∀ d, ∃ i : Fin 6, walk i.val d=root d := by native_decide
private theorem root_face (d : Dart ProtectedSeed.V) : face seed d=face seed (root d) := by
  have follows (n : Nat) : face seed d=face seed (walk n d) := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (face_step seed _)
  obtain ⟨i,e⟩ := reaches d
  rw [← e]; exact follows _
private def baseTag (d : Dart ProtectedSeed.V) : ↥roots := ⟨root d,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩
private theorem idempotent : ∀ d, root (root d)=root d := by native_decide
attribute [local irreducible] root
private theorem fixed (x : ↥roots) : root x.val=x.val := by
  have h : x.val∈Finset.univ.image root := x.property
  obtain ⟨a,_,e⟩ := Finset.mem_image.mp h
  exact (congrArg root e).symm.trans ((idempotent a).trans e)
attribute [local irreducible] roots seed
set_option maxHeartbeats 1800000 in
private def baseEquiv : Face seed ≃ ↥roots where
  toFun := Quotient.lift baseTag (fun _ _ p => constant (step seed) baseTag (fun d => Subtype.ext (constant_root d)) p)
  invFun := fun d => face seed d.val
  left_inv q := by
    induction q using Quotient.inductionOn with | _ d =>
      change face seed (root d)=face seed d
      exact (root_face d).symm
  right_inv x := Subtype.ext (fixed x)
theorem seed_faces : Nat.card (Face seed)=22 := by
  rw [Nat.card_congr baseEquiv,Nat.card_eq_fintype_card,Fintype.card_coe]
  native_decide
private theorem selected_count (A : Stage) : Nat.card (Selected A.active)=weight A true (fun _ => 1) := by
  classical
  let xs := A.graph.vertices.filter A.active
  let f : Selected A.active ≃ ↥xs.toFinset := Equiv.subtypeEquivRight (fun v => by simp [xs,A.graph.allVertices v])
  rw [Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup (A.graph.nodup.filter _)]
  unfold weight
  change (A.graph.vertices.filter A.active).length=_
  induction A.graph.vertices with
  | nil => rfl
  | cons x xs ih => cases h : A.active x <;> simp [h,ih,Nat.add_comm]
/-- Euler's genus-zero equation for a connected cubic rotation system. -/
def Spherical (A : Stage) (R : Rotation A.graph) := 2*Nat.card (Face R)=A.graph.vertices.length+4
private theorem preserve (A : Stage) (R : Rotation A.graph) (h : Spherical A R) : Spherical (grow A) (growRotation R A.active) := by
  classical
  let : Fintype A.V := Fintype.ofList A.graph.vertices A.graph.allVertices
  unfold Spherical at *
  have count := Nat.card_congr (growth R A.active)
  rw [Nat.card_sum,selected_count] at count
  have a := vertex_count A 0
  have b := vertex_count A 1
  change A.graph.vertices.length=_ at a
  change (grow A).graph.vertices.length=_ at b
  simp only [pow_zero,one_mul,pow_one] at a b
  calc
    _ = 2*(Nat.card (Face R)+weight A true (fun _ => 1)) := congrArg (2*·) count
    _ = _ := by omega
theorem spherical : ∀ m, Spherical (iterate ProtectedSeed.stage m) (atStage m)
  | 0 => by change 2*Nat.card (Face seed)=40+4; rw [seed_faces]
  | m+1 => preserve _ _ (spherical m)
end ParityTunneling.ProtectedFaces
