import ParityTunneling.ProtectedThresholds

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Branching thresholds on Kempe classes. A pair of classes is joined at
budget k exactly when some named representatives have cost at most k. -/
namespace ParityTunneling.ProtectedQuotient
open Tait Tait.Truncation
open Tait.Nanotube.Connectivity (Path)
open Truncation ProtectedIterates ProtectedSeed ProtectedThresholds
variable {V : Type}
theorem pathMap {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop} (f : X → Y)
    (step : ∀ {a b}, R a b → Path S (f a) (f b)) {a b} (p : Path R a b) : Path S (f a) (f b) := by
  induction p with
  | refl => exact .refl _
  | edge h => exact step h
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

def namesOrSwitch (G : Graph V) (a b : Coloring G) := SameOrbit a.val b.val ∨ originalAdjacent G a b
def classSetoid (G : Graph V) : Setoid (Coloring G) where
  r := Path (namesOrSwitch G)
  iseqv := ⟨Path.refl,Path.symm,Path.trans⟩
abbrev Class (G : Graph V) := Quotient (classSetoid G)
def classOf {G : Graph V} (x : Coloring G) : Class G := Quotient.mk _ x
def jump {G : Graph V} (R : Coloring G → Coloring G → Prop) (q r : Class G) :=
  ∃ a b, classOf a=q ∧ classOf b=r ∧ R a b
private def rename {G : Graph V} (σ : Frame) (a : Coloring G) : Coloring G :=
  ⟨fun v => permute σ (a.val v),fun v i w j h =>
    (by decide : ∀ (σ a b : Frame) (i j : Port), (colors a).get i=(colors b).get j →
      (colors (permute σ a)).get i=(colors (permute σ b)).get j) _ _ _ _ _ (a.property _ _ _ _ h)⟩
private theorem cost_zero {G : Graph V} {a b : Coloring G} (e : ∀ v, branch (a.val v) (b.val v)=0) : cost G a b=0 := by
  unfold cost
  simp [e]
private theorem names_free {G : Graph V} {a b : Coloring G} (h : SameOrbit a.val b.val) :
    Path (fun x y => cost G x y=0) a b := by
  obtain ⟨σ,p⟩ := h
  obtain ⟨μ,t⟩ := (by decide : ∀ σ : Frame, ∃ μ : Frame, ∀ f : Frame,
    branch f (permute μ f)=0 ∧ branch (permute μ f) (permute σ f)=0) σ
  exact .trans (y:=rename μ a) (.edge (cost_zero (fun v => (t _).1)))
    (.edge (cost_zero (fun v => by rw [p]; exact (t _).2)))
private theorem generator_free {G : Graph V} {a b : Coloring G} (h : namesOrSwitch G a b) :
    Path (fun x y => cost G x y=0) a b := by
  rcases h with names|⟨_,σ,o,r,yes,no⟩
  · exact names_free names
  · have zero : cost G a (rename σ b)=0 := by
      apply cost_zero
      intro v
      change branch _ (permute σ (b.val v))=0
      by_cases mem : Path (baseEdge G a.val o) r v
      · have eq := yes v mem
        dsimp only at eq
        rw [eq]
        exact (by decide : ∀ (o : Color) (f : Frame), branch f (permute ((⟨1,5,2⟩ : Triple Frame).get o) f)=0) _ _
      · have eq := no v mem
        dsimp only at eq
        rw [eq]; exact (by decide : ∀ f : Frame, branch f f=0) _
    exact .trans (.edge zero) (.symm (names_free (show SameOrbit b.val (rename σ b).val from ⟨σ,fun _ => rfl⟩)))
theorem class_free {G : Graph V} {a b : Coloring G} (h : classOf a=classOf b) :
    Path (fun x y => cost G x y=0) a b :=
  pathMap id (fun e => generator_free e) (show Path (namesOrSwitch G) a b from Quotient.exact h)

private theorem project {G : Graph V} {R : Coloring G → Coloring G → Prop} {a b}
    (p : Path R a b) : Path (jump R) (classOf a) (classOf b) :=
  pathMap classOf (fun {a b} e => .edge ⟨a,b,rfl,rfl,e⟩) p
private theorem recover {G : Graph V} {R : Coloring G → Coloring G → Prop}
    (free : ∀ {a b}, cost G a b=0 → R a b) {q r} (p : Path (jump R) q r) :
    ∀ a b, classOf a=q → classOf b=r → Path R a b := by
  have within {a b : Coloring G} (e : classOf a=classOf b) : Path R a b :=
    pathMap id (fun h => .edge (free h)) (class_free e)
  induction p with
  | refl => exact fun _ _ h j => within (h.trans j.symm)
  | edge h =>
    obtain ⟨a,b,ha,hb,e⟩ := h
    exact fun _ _ h j => .trans (within (h.trans ha.symm)) (.trans (.edge e) (within (hb.trans j.symm)))
  | symm _ ih => exact fun a b h j => .symm (ih b a j h)
  | @trans q t r _ _ ih jh =>
    obtain ⟨v,hv⟩ := Quotient.exists_rep t
    exact fun a b h j => .trans (ih a v h hv) (jh v b hv j)

def residueAt (S : Stage) (x : Coloring S.graph) := positiveCount S x%4
def FreeParity (S : Stage) := ∀ {a b : Coloring S.graph}, cost S.graph a b=0 → residueAt S a=residueAt S b
def classResidue (S : Stage) (free : FreeParity S) : Class S.graph → Nat :=
  Quotient.lift (residueAt S) (by
    intro a b e
    have p := class_free (G:=S.graph) (Quotient.sound e)
    clear e
    induction p with
    | refl => rfl
    | edge h => exact free h
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh)
def globalAt (S : Stage) (k : Nat) := ∀ q r : Class S.graph,
  Path (jump (fun a b => cost S.graph a b≤k)) q r
def withinAt (S : Stage) (free : FreeParity S) (k : Nat) := ∀ q r : Class S.graph,
  classResidue S free q=classResidue S free r →
  Path (fun u v => jump (fun a b => cost S.graph a b≤k) u v ∧ classResidue S free u=classResidue S free q ∧
    classResidue S free v=classResidue S free q) q r
theorem global_iff (S : Stage) (k : Nat) : globalAt S k ↔ Global S k := by
  constructor
  · intro h a b
    exact recover (fun e => e ▸ Nat.zero_le _) (h _ _) a b rfl rfl
  · intro h q r
    induction q using Quotient.inductionOn with | _ a =>
      induction r using Quotient.inductionOn with | _ b => exact project (h a b)
theorem restrict_path {X : Type} {R : X → X → Prop} {f : X → Nat} {x y}
    (p : Path (fun a b => R a b ∧ f a=f b) x y) : f x=f y ∧ ∀ s, f x=s →
      Path (fun a b => R a b ∧ f a=s ∧ f b=s) x y := by
  induction p with
  | refl => exact ⟨rfl,fun _ _ => .refl _⟩
  | edge h => exact ⟨h.2,fun _ eq => .edge ⟨h.1,eq,h.2.symm.trans eq⟩⟩
  | symm _ ih => exact ⟨ih.1.symm,fun s eq => .symm (ih.2 s (ih.1.trans eq))⟩
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,fun s eq => .trans (ih.2 s eq) (jh.2 s (ih.1.symm.trans eq))⟩
theorem within_iff (S : Stage) (free : FreeParity S) (k : Nat) : withinAt S free k ↔ Within S k := by
  constructor
  · intro h a b same
    let R := fun (x y : Coloring S.graph) => cost S.graph x y≤k ∧ residueAt S x=residueAt S y
    have p := h (classOf a) (classOf b) same
    have weak : Path (jump R) (classOf a) (classOf b) := by
      apply pathMap id _ p
      rintro q r ⟨⟨x,y,hx,hy,c⟩,left,right⟩
      apply Path.edge
      refine ⟨x,y,hx,hy,c,?_⟩
      exact (congrArg (classResidue S free) hx).trans ((left.trans right.symm).trans (congrArg (classResidue S free) hy).symm)
    have raw := recover (R:=R) (fun e => ⟨e ▸ Nat.zero_le _,free e⟩) weak a b rfl rfl
    exact (restrict_path (R:=fun x y => cost S.graph x y≤k) (f:=residueAt S) raw).2 _ rfl
  · intro h q r
    induction q using Quotient.inductionOn with | _ a =>
      induction r using Quotient.inductionOn with | _ b =>
        intro same
        exact pathMap classOf (fun {x y} e => .edge ⟨⟨x,y,rfl,rfl,e.1⟩,e.2⟩) (h a b same)

abbrev A (m : Nat) := iterate stage m
abbrev side (m : Nat) := residueAt (A m)
private theorem free_side (m : Nat) : FreeParity (A m) :=
  fun h => cheap_side m (h.trans_lt (by decide))
abbrev classSide (m : Nat) := classResidue (A m) (free_side m)
abbrev globalBudget (m : Nat) := globalAt (A m)
abbrev withinBudget (m : Nat) := withinAt (A m) (free_side m)

/-- The least budgets in the manuscript's Kempe class graph. Its edges
range over all representatives, including all global color relabelings. -/
theorem thresholds (m : Nat) : LeastAt (globalBudget m) 4 ∧
    LeastAt (withinBudget m) (4*3^m+2) := by
  obtain ⟨⟨g,gl⟩,⟨w,wl⟩⟩ := ProtectedThresholds.thresholds m
  exact ⟨⟨(global_iff (A m) _).mpr g,fun k hk h => gl k hk ((global_iff (A m) k).mp h)⟩,
    ⟨(within_iff (A m) _ _).mpr w,fun k hk h => wl k hk ((within_iff (A m) _ k).mp h)⟩⟩
end ParityTunneling.ProtectedQuotient
