/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FilmCut
import JFlat.ExposedTests

/-! All geometric operations in the state construction preserve the
intrinsic Euler formula. The leaf condition concerns only the projected
principal disks. In particular it places no requirements on any of the
additional half-space testers. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

def Value (U : Piece) (n : ℤ) :=
  Sweep.Covered U ∧ Sweep.Measure 3 (Sweep.char U) n

theorem Value.axis {U : Piece} {n : ℤ} (p : Value U n) (e : XYZ ≃ₜ XYZ)
    (ax : ∃ c s, ⇑e = PL.axis c s) : Value (e '' U) n := by
  have h (x y : XYZ) (u : ℝ) : e (PL.Cone.ray x y u) = PL.Cone.ray (e x) (e y) u := by
    obtain ⟨c,s,v⟩ := ax
    simp [v,PL.axis,PL.atLevel,PL.up,PL.xy,PL.Cone.ray]
    ring
  have c := p.1
  have d : Sweep.Charts e U := c.mono fun _ b => ⟨b,fun _ _ _ _ _ _ => h _ _ _⟩
  have q : Sweep.Covered (e '' U) := by
    clear p d
    induction c with
    | nil => rw [image_empty]; exact .nil
    | cons m _ ih =>
      rw [image_union]
      refine Sweep.Pieces.cons ⟨m.1.image e.continuous,?_⟩ ih
      rintro _ ⟨x,xm,rfl⟩ _ ⟨y,ym,rfl⟩ u hu
      exact ⟨_,m.2 x xm y ym u hu,h _ _ _⟩
  exact ⟨q,by rw [← Sweep.read p.2,← d.invariant c subset_rfl]; exact q.count⟩

theorem Value.join {U W : Piece} {m n r : ℤ} (p : Value U m) (q : Value W n)
    (cut : Sweep.Measure 3 (Sweep.char (U ∩ W)) r) : Value (U ∪ W) (m+n-r) :=
  ⟨p.1.join q.1,p.2.union q.2 cut⟩

theorem triangle_union (L : Set Film.Cell) (p : L.Finite) :
    Sweep.Covered (⋃ A ∈ L, Film.Closed A) := by
  induction L,p using Set.Finite.induction_on with
  | empty => simp; exact .nil
  | @insert A L _ _ ih =>
    rw [biUnion_insert]
    exact Sweep.Pieces.cons ⟨Film.triangle_compact A,
      fun _ x _ y _ u => Film.closed_mix _ _ _ x y u.1 u.2⟩ ih

theorem strip {j : ℕ} {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!}
    {P : Strip a j X Y} (B : Film.Triangulated P) (f : Components P.regular → ℕ) (k : ℕ) :
    Value (band f (· ≠ k)) (Film.euler (Film.scene a j) (f ∘ P.face) k) := by
  refine ⟨?_,FilmCount.strip B f k⟩
  let L := {A | A ∈ Film.scene a j ∧ f (P.face A.owner) ≠ k}
  have p : L.Finite := (Film.scene a j).finite_toSet.subset fun _ m => m.1
  rw [B.retained]
  convert triangle_union L p using 1
  ext
  simp [L,and_assoc]

def ExactCut (V : View w) :=
  ∀ (D : Body V) {c : Paint} {k : ℕ}, Exhaust.Tait w (hue c) → k < 3 →
    Sweep.Measure 3 (Sweep.char (closure (D.traceSet c k))) (webEuler w (hue c) k)

structure ExactCuts (G : Geometry a) : Prop where
  x : ExactCut G.x
  y : ExactCut G.y
  z : ExactCut G.z
  w : ExactCut G.w

theorem film_cuts (p : Film.verifyFour a = true) {s : ℤ} {r : Spherical.Ring}
    (g : Realized (Film.square p)) (l : Corners a) (d : Drawings (Film.square p) s r) :
    ExactCuts (Film.square p) := by
  have h (i : ℕ) (m : i < 4) : Film.sighted a.web[i]! = true :=
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp p i (List.mem_range.mpr m))).1
  exact ⟨fun T _ _ => FilmCount.web_count (h := h 0 (by decide)) g.ih d.x (l.x.rim _) T,
    fun T _ _ => FilmCount.web_count (h := h 1 (by decide)) g.unzip d.y (l.y.rim _) T,
    fun T _ _ => FilmCount.web_count (h := h 2 (by decide)) g.saddle d.z (l.z.rim _) T,
    fun T _ _ => FilmCount.web_count (h := h 3 (by decide)) g.zip d.w (l.w.rim _) T⟩

theorem ExactCuts.along (u : ExactCuts G) {p : Input} {j : ℕ}
    {X : View p.web[j]!} {Y : View p.web[(j+1)%4]!} {P : Strip p j X Y}
    (k : Uses G P) (o : Bool) : ExactCut (Sewn.diagram (a:=p) (j:=j) X Y o) := by
  cases k with
  | ih => cases o; exact u.x; exact u.y
  | unzip => cases o; exact u.y; exact u.z
  | saddle => cases o; exact u.z; exact u.w
  | zip => cases o; exact u.w; exact u.x

def Correct (D : Body V) := ∀ {c : Paint} (f : D.Color c) (k : ℕ), k < 3 →
  Value (D.retained f k) (D.count c f k)

def Disks : Prop :=
  ∀ {w : Web} {b : Bool} {e : Expression} (P : Supported w b e)
    (u : Supported.Index e) (V : View w), Correct (P.exhibit V u)

variable (g : Realized G) (l : Corners a) (cut : ExactCuts G) (d : Disks)

include g l cut d in
theorem correct (h : Registered (G.sources (start C)) D) : Correct D := by
  induction h with
  | initial B p =>
    obtain ⟨A,_,e⟩ := p
    exact e ▸ (show Correct A.body from fun f k _ =>
      ⟨Sweep.retained A.poly A.graph f.val k,A.counted f k⟩)
  | disk P u => exact d P u _
  | mark _ _ ih => exact ih
  | @join p j X Y P use r o U h tr out ih =>
    obtain ⟨b,v⟩ := named P o l use
    obtain ⟨B,M,_⟩ := allowed P g l use
    intro y F k hk
    change P.Color o U y at F
    let src := Exhaust.all_eight v
    change Value (band F.val (· ≠ k)) _
    rw [P.retained_union o U F k,B.attachment k M o U r src out.2.2 tr F hk]
    let L := P.restrict o U F
    have ax : ∃ c s, ⇑(dock U o) = PL.axis c s := by
      refine ⟨U.height + 1 + level o 0,if o then -1 else 1,?_⟩
      funext x
      cases o <;> simp [dock,level,PL.axis,PL.atLevel,PL.xy,PL.up]
      ring
    refine (ih L.2 k hk).join ((strip B (P.strip o U F.val) k).axis (dock U o) ax) ?_
    erw [P.retained_inter o U F k tr (collared G h)]
    exact cut.along use o U (src.sound _ L.1.property) hk

def Evaluated (S : Sheet) :=
  ∀ (f : S.Color) (k : ℕ), k < 3 → Value (band f.val (· ≠ k)) (S.chi f k)

include g l cut d in
theorem evaluated {b : Bool} (m : (w,b) ∈ Disk.marked) (e : ExactCut V)
    (X Y : (family G C V m).Generator) : Evaluated ((family G C V m).sheet X Y) := by
  let D := X.val
  let E := Y.val
  let t := (Registered.properties X.property).1
  let r := (Registered.properties Y.property).1
  let ok := Exhaust.all_eight m
  intro F k hk
  change Stack.Color D E at F
  change Value (band F.val (· ≠ k)) (Stack.counts D E t r ok F k)
  rw [Stack.retained_union D E t r ok F k]
  let p := Stack.splitPair D E t r ok F
  have ax : ∃ c s, ⇑(Stack.turn D E) = PL.axis c s := by
    refine ⟨D.height + 1 + (E.height + 1),-1,?_⟩
    funext x
    simp [Stack.turn,PL.axis,sub_eq_add_neg]
  refine (correct g l cut d X.property p.2.1 k hk).join
    ((correct g l cut d Y.property p.2.2 k hk).axis (Stack.turn D E) ax) ?_
  erw [Stack.retained_inter D E t r ok F k (collared G X.property)]
  exact e D (ok.sound _ p.1.property) hk

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
