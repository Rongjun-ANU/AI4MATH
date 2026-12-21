import Toroidal.HexagonCover
import Toroidal.FlatHexagons

/-! Exact topological statements for the original honeycomb drawing. -/
namespace Toroidal.EmbeddedHoneycomb
open Dir Rays TorusCover FlatHexagons
noncomputable section
abbrev Realization (K : AddSubgroup Cell) := Plane ⧸ K.map integerGrid

def cellOrigin (K : AddSubgroup Cell) : Cell ⧸ K →+ Realization K :=
  QuotientAddGroup.lift K ((QuotientAddGroup.mk' _).comp integerGrid)
    (fun x hx => (QuotientAddGroup.eq_zero_iff _).2 ⟨x,hx,rfl⟩)

abbrev Time := Set.Icc (0:ℝ) 1

def segment (K : AddSubgroup Cell) (x : Cell ⧸ K) (p q : Plane) (t : Time) : Realization K :=
  cellOrigin K x+QuotientAddGroup.mk' _ (p+t.val • (q-p))

theorem continuous_segment (K : AddSubgroup Cell) (x : Cell ⧸ K) (p q : Plane) :
    Continuous (segment K x p q) :=
  continuous_const.add (QuotientAddGroup.continuous_mk.comp
    (continuous_const.add (continuous_subtype_val.smul continuous_const)))

/-- These coordinates put the three hexagon centers at x, x+v and x+h+v around A(x).
The endpoints of the flat, left and up edges agree with the original cell offsets. -/
def physA : Plane := (1/3,2/3)
def physB : Plane := (2/3,1/3)

def point {a b : ℤ} (u : Vertex (TorusCell a b)) : Realization (lattice a b) :=
  cellOrigin _ u.2+QuotientAddGroup.mk' _ (if u.1 then physB else physA)

def edgePath {a b : ℤ} (x : TorusCell a b) (d : Dir) :=
  segment (lattice a b) x physA (physB+integerGrid (offset d))

theorem endpoints {a b : ℤ} (x : TorusCell a b) (d : Dir) :
    edgePath x d ⟨0,by constructor <;> norm_num⟩=point (false,x) ∧
    edgePath x d ⟨1,by constructor <;> norm_num⟩=point (true,x+project a b (offset d)) := by
  constructor
  · simp [edgePath,segment,point]
  · change cellOrigin _ x+QuotientAddGroup.mk' _ (physA+(1:ℝ) • (_-physA))=
      cellOrigin _ (x+project a b (offset d))+QuotientAddGroup.mk' _ physB
    simp only [one_smul,add_sub_cancel,add_sub_cancel_left,map_add]
    change _=cellOrigin _ x+QuotientAddGroup.mk' _ (integerGrid (offset d))+QuotientAddGroup.mk' _ physB
    abel_nf

def changed {a b : ℤ} (c : Labels a b) (k : Dir) : Set (Realization (lattice a b)) :=
  ⋃ e : {p : TorusCell a b × Dir // c p.1 p.2≠p.2 ∧ other p.2 (c p.1 p.2)=k},
    Set.range (edgePath e.1.1 e.1.2)

def support {a b : ℤ} (c : Labels a b) := ⋃ k, changed c k

theorem compact_support {a b : ℤ} [Finite (TorusCell a b)] (c : Labels a b) : IsCompact (support c) :=
  isCompact_iUnion (fun _ => isCompact_iUnion (fun e => isCompact_range (continuous_segment _ e.1.1 _ _)))

/-- Literal open-disk conclusion for the complement in the original real torus. -/
def DiskComplement {a b : ℤ} (c : Labels a b) : Prop :=
  ∀ x ∈ (support c)ᶜ, Nonempty (connectedComponentIn (support c)ᶜ x ≃ₜ Plane)

def standardA : Plane := (-1/3,-1/3)
def standardB : Plane := (-2/3,-2/3)
def modelColor (K : AddSubgroup Cell) (d : Dir) : Set (Realization K) :=
  ⋃ x : Cell ⧸ K, Set.range (segment K x standardA (standardB+integerGrid (HexagonCover.generator d)))

/-- A color-preserving homeomorphism realizing the particular sheet chart in the
original ambient torus. This is the bridge needed to transport the lattice cover. -/
def Realizes {a b : ℤ} [Finite (TorusCell a b)] (c : Labels a b) (hc : Proper c)
    (K : AddSubgroup Cell) (chart : Cell ⧸ K ≃ BranchOn c false)
    (g : Realization (lattice a b) ≃ₜ Realization K) : Prop :=
  (∀ d, g '' changed c d=modelColor K d) ∧
    ∀ x, g (point (chart x).val)=cellOrigin K x+QuotientAddGroup.mk' _ standardA ∧
      g (point ((opposite c hc flat) (chart x)).val)=cellOrigin K x+QuotientAddGroup.mk' _ standardB

theorem transport_cover {a b : ℤ} (K : AddSubgroup Cell) [Finite (Cell ⧸ K)]
    (g : Realization (lattice a b) ≃ₜ Realization K) :
    IsCoveringMap ((projection integerGrid K) ∘ g) :=
  (real_torus_cover K).1.comp_homeomorph g

end
end Toroidal.EmbeddedHoneycomb
