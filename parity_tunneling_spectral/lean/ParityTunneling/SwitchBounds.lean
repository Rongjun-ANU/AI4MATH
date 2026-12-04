import ParityTunneling.Truncation
import Tait.Finite

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Uniform cut degree for equality of two distinguished spoke colors and
distinctness of interior switches in the quotient by global color names. -/
namespace ParityTunneling.SwitchBounds
open Tait Tait.Truncation
open Tait.Nanotube.Connectivity (Path)
open ParityTunneling.Truncation (Move OrbitAdjacent SameOrbit)

private def swap (o : Color) : Frame := (⟨1,5,2⟩ : Triple Frame).get o

/-- The color names are fixed by the three incident colors at the reference vertex. -/
def normalized (r : V) (x : V → Frame) : V → Frame :=
  fun v => permute (Tait.Finite.inverseFrame (x r)) (x v)

private theorem renamed (σ : Frame) (r : V) (x : V → Frame) :
    normalized r (fun v => permute σ (x v)) = normalized r x := by
  have h : ∀ a b s : Frame, permute (Tait.Finite.inverseFrame (permute s a)) (permute s b) =
      permute (Tait.Finite.inverseFrame a) b := by decide
  exact funext fun v => h _ _ _

def portColor (x : V → Frame) (e : V × Port) := (colors (x e.1)).get e.2
def polarEvent (x : V → Frame) (e f : V × Port) : Prop := portColor x e = portColor x f

private theorem polar_rename (σ : Frame) (x : V → Frame) (e f : V × Port) :
    polarEvent (fun v => permute σ (x v)) e f ↔ polarEvent x e f := by
  have h : ∀ (s a b : Frame) (i j : Port),
      (colors (permute s a)).get i = (colors (permute s b)).get j ↔
      (colors a).get i = (colors b).get j := by decide
  exact h _ _ _ _ _

private noncomputable def switched (edge : Color → V → V → Prop) (x : V → Frame)
    (o : Color) (r : V) : V → Frame := by
  classical
  exact fun v => if Path (edge o) r v then permute (swap o) (x v) else x v

private theorem at_root {edge : Color → V → V → Prop} {x z : V → Frame} {o : Color} {r v : V}
    (yes : ∀ t, Path (edge o) r t → z t = permute (swap o) (x t))
    (no : ∀ t, ¬Path (edge o) r t → z t = x t) (inside : Path (edge o) r v) :
    z = switched edge x o v := by
  classical
  funext t
  unfold switched
  split
  · rename_i h
    exact yes _ (.trans inside h)
  · rename_i h
    exact no _ (fun t => h (.trans (.symm inside) t))

private def other (c : Color) := Tait.Finite.ports.filter (fun o => o != c)

private theorem changed {edge : Color → V → V → Prop} {x z : V → Frame} {o : Color} {r : V}
    (yes : ∀ t, Path (edge o) r t → z t = permute (swap o) (x t))
    (no : ∀ t, ¬Path (edge o) r t → z t = x t) (e : V × Port)
    (diff : portColor z e ≠ portColor x e) :
    o ∈ other (portColor x e) ∧ z = switched edge x o e.1 := by
  classical
  have inc : Path (edge o) r e.1 := by
    exact Classical.byContradiction (fun outside =>
      diff (congrArg (fun p => (colors p).get e.2) (no _ outside)))
  have keep : ∀ (j : Color) (t : Frame) (i : Port),
      (colors t).get i = j → (colors (permute (swap j) t)).get i = (colors t).get i := by decide
  have ne : o ≠ portColor x e := by
    intro eq
    apply diff
    unfold portColor
    rw [yes _ inc]
    exact keep _ _ _ eq.symm
  have mem : ∀ a b : Color, a ≠ b → a ∈ other b := by decide
  exact ⟨mem _ _ ne,at_root yes no inc⟩

/-- At most four distinct normalized single-switch neighbors can change
the equality of any chosen two port colors. This applies in particular to
the pair of opposite north spokes in a six-fold tube. -/
theorem polar_four {V : Type} (edge : Color → V → V → Prop) (r : V)
    (x : V → Frame) (e f : V × Port) :
    ∃ targets : List (V → Frame), targets.length=4 ∧ ∀ y,
      OrbitAdjacent edge x y → ¬(polarEvent x e f ↔ polarEvent y e f) →
        normalized r y ∈ targets := by
  classical
  let choices (p : V × Port) := (other (portColor x p)).map (fun o =>
    normalized r (switched edge x o p.1))
  have size : ∀ a : Color, (other a).length=2 := by decide
  refine ⟨choices e ++ choices f,by simp [choices,size],?_⟩
  rintro y ⟨_,σ,o,root,yes,no⟩ cut
  let z := fun v => permute σ (y v)
  have noSame : portColor z e ≠ portColor x e ∨ portColor z f ≠ portColor x f := by
    by_cases h : portColor z e = portColor x e
    · right
      intro j
      apply cut
      rw [← polar_rename σ y]
      change _ ↔ portColor z e = portColor z f
      rw [h,j]
      rfl
    · exact Or.inl h
  have atPort (p) (hd : portColor z p ≠ portColor x p) : normalized r y ∈ choices p := by
    obtain ⟨belongs,eq⟩ := changed yes no p hd
    exact List.mem_map.mpr ⟨o,belongs,(congrArg (normalized r) eq).symm.trans (renamed σ r y)⟩
  exact List.mem_append.mpr (noSame.imp (atPort e) (atPort f))

/-- Two nonempty disjoint interior switches that fix the reference frame
give distinct color orbits. -/
theorem disjoint_fixed_switches {V : Type} {r : V} {x y z : V → Frame}
    (yr : y r=x r) (zr : z r=x r) (nonempty : ∃ v, y v ≠ x v)
    (disjoint : ∀ v, y v ≠ x v → z v=x v) : ¬ SameOrbit y z := by
  rintro ⟨σ,eq⟩
  have free : ∀ a s : Frame, a=permute s a → s=0 := by decide
  have id : ∀ a : Frame, permute 0 a=a := by decide
  have fixed := eq r
  rw [yr,zr] at fixed
  have zero := free _ _ fixed
  obtain ⟨v,h⟩ := nonempty
  have coincide := eq v
  rw [zero,id,disjoint v h] at coincide
  exact h coincide.symm

end ParityTunneling.SwitchBounds
