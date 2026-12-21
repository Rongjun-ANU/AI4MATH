/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IntrinsicMesh
import JFlat.SurfaceAssembly
import JFlat.GeneratorQuotient

/-! Follow every retained surface from an arbitrary stratified input
or projected disk through all subsequent markings, saddles and
reflection. Only the input needs the intrinsic integral. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn

inductive Count : Piece → ℤ → Prop
  | integral {U z} (h : Sweep.Measure 3 (Sweep.char U) z) : Count U z
  | cellular {U z} (h : Calculation U z) : Count U z
  | turn (e : XYZ ≃ₜ XYZ) (ax : ∃ c s, (s = 1 ∨ s = -1) ∧ ⇑e = PL.axis c s)
      {U z} (h : Count U z) : Count (e '' U) z
  | join {S T : Piece} {n m : ℤ} {w : Web} {b : Bool} {V : View w}
      (D : Body V) (c : Paint) (k : ℕ) (hk : k < 3) (named : (w,b) ∈ Disk.marked)
      (tait : Exhaust.Tait w (hue c))
      (left : Count S n) (right : Count T m)
      (cut : S ∩ T = closure (D.traceSet c k)) :
      Count (S ∪ T) (n + m - webEuler w (hue c) k)

def Measured (D : Body V) := ∀ {c : Paint} (f : D.Color c) (k : ℕ), k < 3 →
  Count (D.retained f k) (D.count c f k)

variable {a : Input} {G : Geometry a} {C : Class} {D : Body V}
  (g : Realized G) (l : Corners a)

include g l in
theorem measured (h : Registered (G.sources (start C)) D) : Measured D := by
  induction h with
  | initial B p =>
    obtain ⟨A,_,e⟩ := p
    exact e ▸ (show Measured A.body from fun f k _ => .integral (A.counted f k))
  | disk P u => exact fun f k d => .cellular (principal P u f k d)
  | mark _ _ ih => exact ih
  | @join p j X Y P use r o U h tr out ih =>
    obtain ⟨b,v⟩ := named P o l use
    obtain ⟨B,M,_⟩ := allowed P g l use
    intro d F k hk
    change P.Color o U d at F
    let src := Exhaust.all_eight v
    change Count (band F.val (· ≠ k)) _
    rw [P.retained_union o U F k,B.attachment k M o U r src out.2.2 tr F hk]
    let L := P.restrict o U F
    have ax : ∃ c s, (s = 1 ∨ s = -1) ∧ ⇑(dock U o) = PL.axis c s := by
      refine ⟨U.height + 1 + level o 0,if o then -1 else 1,by split <;> simp,?_⟩
      funext x
      cases o <;> simp [dock,level,PL.axis,PL.atLevel,PL.xy,PL.up]
      ring
    exact .join U L.1.val k hk v (src.sound _ L.1.property)
      (ih L.2 k hk) (.turn (dock U o) ax (.cellular (film_count B (P.strip o U F.val) k)))
      (P.retained_inter o U F k tr (collared G h))

def Verified (S : Sheet) :=
  S.SeamChart ∧ Sheet.KR.Uniform S ∧
  ∀ (f : S.Color) (k : ℕ), k < 3 → Count (band f.val (· ≠ k)) (S.chi f k)

abbrev family (G : Geometry a) (C : Class) (V : View w) {b : Bool} (m : (w,b) ∈ Disk.marked) :=
  (G.sources (start C)).family V m

variable {b : Bool} (m : (w,b) ∈ Disk.marked)

include g l in
theorem checked (X Y : (family G C V m).Generator) : Verified ((family G C V m).sheet X Y) := by
  let D := X.val
  let E := Y.val
  have α := Registered.properties X.property
  have β := Registered.properties Y.property
  let d := α.1
  let e := β.1
  let ok := Exhaust.all_eight m
  have cd := collared G X.property
  have ce := collared G Y.property
  refine ⟨⟨w,V,D.height + 1,Stack.joint_at_lid D E cd ce,?_⟩,
    Stack.uniform _ _ d e ok α.2.1 β.2.1,?_⟩
  · intro z hz
    change z ∈ Stack.sites D E at hz
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact (D.interior _ hv).ne
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      change D.height + 1 + (E.height + 1) - PL.up v.val ≠ _
      linarith [E.interior _ hv]
  intro F k hk
  change Stack.Color D E at F
  change Count (band F.val (· ≠ k)) (Stack.counts D E d e ok F k)
  rw [Stack.retained_union D E d e ok F k]
  let p := Stack.splitPair D E d e ok F
  have ax : ∃ c s, (s = 1 ∨ s = -1) ∧ ⇑(Stack.turn D E) = PL.axis c s := by
    refine ⟨D.height + 1 + (E.height + 1),-1,Or.inr rfl,?_⟩
    funext x
    simp [Stack.turn,PL.axis,sub_eq_add_neg]
  exact .join D p.1.val k hk m (ok.sound _ p.1.property)
    (measured g l X.property p.2.1 k hk)
    (.turn (Stack.turn D E) ax (measured g l Y.property p.2.2 k hk))
    (Stack.retained_inter D E d e ok F k cd)

def InputAt (F : Family V) :=
  ∀ X Y, Verified (F.sheet X Y) → Sheet.KR.ClosedFormula (F.sheet X Y)

abbrev KR (G : Geometry a) (C : Class) (l : Corners a) :=
  AtCorners G (start C) l InputAt

include g l in
theorem formula (H : InputAt (family G C V m)) (X Y : (family G C V m).Generator) :
    ((family G C V m).sheet X Y).Admissible ∧ Sheet.KR.Symmetric ((family G C V m).sheet X Y) :=
  Sheet.KR.standard _ (H X Y (checked g l m X Y))

def laws (g : Realized G) (l : Corners a) (H : KR G C l) : Laws G (start C) l :=
  MarkedInput.laws ⟨Family.of_symmetric _ (formula g l l.x.marked H.x),
    Family.of_symmetric _ (formula g l l.y.marked H.y),
    Family.of_symmetric _ (formula g l l.z.marked H.z),
    Family.of_symmetric _ (formula g l l.w.marked H.w)⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
