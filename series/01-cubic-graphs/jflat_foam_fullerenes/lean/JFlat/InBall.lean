/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.BallMap
import JFlat.GlobalPL

/-! Use one common scale for two stacks. The entire prescribed web
lands in a single face of an octahedral ball. Only the roof touches
the boundary, so the boundary identification can now be extended. -/
namespace JFlat.PL.BallMap
noncomputable section
open Set Topology JFlat.Disk

variable {U V W : Set Plane} {h k n : ℝ}

def Fits (s : Band V U h) (n : ℝ) : Prop :=
  h ≤ n ∧ ∀ x, |(s.pt x).1| ≤ n ∧ |(s.pt x).2.1| ≤ n

theorem bounded (s : Band V U h) : ∃ n, Fits s n := by
  obtain ⟨a,ha⟩ := (isCompact_range s.cont.fst.abs).bddAbove
  obtain ⟨b,hb⟩ := (isCompact_range s.cont.snd.fst.abs).bddAbove
  refine ⟨max h (max a b),le_max_left _ _,fun x => ?_⟩
  have p : |(s.pt x).1| ≤ a := ha (mem_range_self x)
  have q : |(s.pt x).2.1| ≤ b := hb (mem_range_self x)
  exact ⟨p.trans ((le_max_left _ b).trans (le_max_right _ _)),
    q.trans ((le_max_right a _).trans (le_max_right _ _))⟩

theorem Fits.increase {s : Band V U h} (hs : Fits s n) (le : n ≤ k) : Fits s k :=
  ⟨hs.1.trans le,fun x => ⟨(hs.2 x).1.trans le,(hs.2 x).2.trans le⟩⟩

def width (n : ℝ) := 6*(n+1)
def place (n h : ℝ) (x : Space) : Space :=
  ((n+1+x.1)/width n,(n+1+x.2.1)/width n,(4*(n+1)-x.1-x.2.1+(x.2.2-h))/width n)

def panel (n : ℝ) (u : Plane) := place n 0 (atLevel u 0)

theorem roof_place (n h : ℝ) (u : Plane) : place n h (atLevel u h) = panel n u := by
  simp [panel,place,atLevel]

theorem faithful (pos : 0 < n) (h : ℝ) : Function.Injective (place n h) := by
  have nz : width n ≠ 0 := ne_of_gt (by unfold width; linarith)
  intro x y e
  simp only [place,Prod.mk.injEq,div_left_inj₀ nz,add_right_inj] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 (by linarith [e.2.2]))

variable {s : Band V U h}

theorem extent (hs : Fits s n) (x : s.Dom) :
    size (place n h (s.pt x)) = (width n + (up (s.pt x) - h))/width n := by
  have nn := s.positive.trans_le hs.1
  have pos : 0 < width n := by unfold width; linarith
  obtain ⟨a,b⟩ := abs_le.mp (hs.2 x).1
  obtain ⟨c,d⟩ := abs_le.mp (hs.2 x).2
  have z : 0 ≤ (s.pt x).2.2 := (s.level x).1
  unfold size place
  rw [abs_of_nonneg (div_nonneg (by linarith) pos.le),
      abs_of_nonneg (div_nonneg (by linarith) pos.le),
      abs_of_nonneg (div_nonneg (by linarith [hs.1]) pos.le),← add_div,← add_div]
  unfold width up
  ring

theorem inside (hs : Fits s n) (x : s.Dom) :
    size (place n h (s.pt x)) ≤ 1 ∧
    (size (place n h (s.pt x)) = 1 ↔ up (s.pt x) = h) := by
  have pos : 0 < width n := by unfold width; linarith [s.positive,hs.1]
  rw [extent hs,(div_le_one pos),div_eq_one_iff_eq pos.ne']
  constructor
  · linarith [(s.level x).2]
  · constructor <;> intro e <;> linarith

def pack (hs : Fits s n) (x : s.Dom) : Ball := ⟨_,(inside hs x).1⟩
def trace (n : ℝ) (U : Set Plane) : Set Sphere := {x | x.val ∈ panel n '' U}

theorem exact_trace (hs : Fits s n) (z : Sphere) :
    boundary z ∈ range (pack hs) ↔ z ∈ trace n U := by
  constructor
  · rintro ⟨x,e⟩
    have eq : place n h (s.pt x) = z.val := congrArg Subtype.val e
    have top := (inside hs x).2.mp (eq.symm ▸ z.property)
    have pt : s.pt x = atLevel (xy (s.pt x)) h := Prod.ext rfl (Prod.ext rfl top)
    have mem : xy (s.pt x) ∈ s.toSurface.slice h := ⟨x,pt⟩
    refine ⟨_,s.roof.le mem,?_⟩
    rw [← roof_place n h,← pt,eq]
  · rintro ⟨y,hy,e⟩
    obtain ⟨x,hx⟩ := s.roof.ge hy
    refine ⟨x,Subtype.ext ?_⟩
    change place n h (s.pt x) = z.val
    rw [hx,roof_place,e]

theorem in_ball (hs : Fits s n) (g : Sphere ≃ₜ Sphere) :
    IsClosedEmbedding (extend g ∘ pack hs) ∧
    ∀ z, boundary z ∈ range (extend g ∘ pack hs) ↔ z ∈ g '' trace n U := by
  apply transport _ _ _ (exact_trace hs)
  · apply Continuous.subtype_mk
    have c := s.cont
    unfold place
    fun_prop
  · intro x y e
    exact s.inj (faithful (s.positive.trans_le hs.1) h (congrArg Subtype.val e))

def DrawnInBall (X : Type) [TopologicalSpace X] (T : Set Sphere) :=
  ∃ f : X → Ball, IsClosedEmbedding f ∧ ∀ z, boundary z ∈ range f ↔ z ∈ T

theorem common (s : Band V U h) (t : Band W U k) :
    ∃ n : ℝ, 0 < n ∧ ∀ g : Sphere ≃ₜ Sphere,
      DrawnInBall s.Dom (g '' trace n U) ∧ DrawnInBall t.Dom (g '' trace n U) := by
  obtain ⟨a,ha⟩ := bounded s
  obtain ⟨b,hb⟩ := bounded t
  refine ⟨max a b,s.positive.trans_le (ha.1.trans (le_max_left _ _)),fun g => ?_⟩
  exact ⟨⟨_,in_ball (ha.increase (le_max_left a b)) g⟩,
    ⟨_,in_ball (hb.increase (le_max_right a b)) g⟩⟩

theorem marked (A : PolygonAtlas) {w : Web} {p q : Path} {b : Bool}
    (hw : (w,b) ∈ Disk.marked) (hp : p ∈ paths w b) (hq : q ∈ paths w b) (u : A.drawn w U) :
    ∃ (f : Plan w p U) (i : Plan w q U), f.tiled ∧ i.tiled ∧
      ∃ n : ℝ, 0 < n ∧ ∀ g : Sphere ≃ₜ Sphere,
        DrawnInBall f.build.2.straighten.Dom (g '' trace n U) ∧
        DrawnInBall i.build.2.straighten.Dom (g '' trace n U) := by
  obtain ⟨f,hf⟩ := A.realize (marked_assembly hw hp) u
  obtain ⟨i,hi⟩ := A.realize (marked_assembly hw hq) u
  exact ⟨f,i,hf,hi,common f.build.2.straighten i.build.2.straighten⟩

end
end JFlat.PL.BallMap
