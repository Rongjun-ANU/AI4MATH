/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SurfaceCounts

/-! Follow a two-color surface through every operation, then through
reflection and closure. The cut is always the actual retained web. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Rays Radial Roots Sewn MarkedInput
variable {w : Web} {V : View w} {a : Input} {G : Geometry a} {D : Body V}

def Counted (D : Body V) : Prop := ∀ {c : Paint} (F : D.Color c) (k : ℕ), k < 3 →
  Calculation (D.retained F k) (D.count c F k)

theorem principal {b : Bool} {e : Expression} (P : Supported w b e) (u : Supported.Index e) :
    Counted (P.exhibit V u) := by
  have col := (Built.disk (Q:=all) (V:=V) P u (disk_chart _ _ _)).collared
  intro c F k _
  exact .disk (P.alignment u) V F.property.1.choose k
    (core (P.alignment u) V (P.rim_ok u) u.val.dots col F k)

theorem initial_count (T : Drawing V) : Counted T.body := by
  intro c F k _
  rw [T.count]
  exact .mesh T.mesh _ (T.mesh.subcomplex F.val k)

section Attach
variable {p : Input} {j : ℕ} {X : View p.web[j]!} {Y : View p.web[(j+1)%4]!}
    (P : Strip p j X Y) (o : Bool)

theorem named (l : Corners a) (use : Uses G P) :
    ∃ b, (graph p j o,b) ∈ Disk.marked := by
  cases use with
  | ih => cases o; exact ⟨_,l.x.marked⟩; exact ⟨_,l.y.marked⟩
  | unzip => cases o; exact ⟨_,l.y.marked⟩; exact ⟨_,l.z.marked⟩
  | saddle => cases o; exact ⟨_,l.z.marked⟩; exact ⟨_,l.w.marked⟩
  | zip => cases o; exact ⟨_,l.w.marked⟩; exact ⟨_,l.x.marked⟩

theorem attach_count (B : Film.Triangulated P) (M : Model p) (R : Ready p j)
    {b : Bool} (name : (graph p j o,b) ∈ Disk.marked)
    (dest : AtRim (diagram (a:=p) (j:=j) X Y (!o)))
    {U : Body (diagram (a:=p) (j:=j) X Y o)} (lo : U.Collared) (tr : U.Traced)
    (m : Counted U) : Counted (P.attach o U tr) := by
  intro d F k hk
  change P.Color o U d at F
  let src := Exhaust.all_eight name
  change Calculation (band F.val (· ≠ k)) _
  rw [P.retained_union o U F k,B.attachment k M o U R src dest.2.2 tr F hk]
  let L := P.restrict o U F
  have ax : ∃ c s, (s = 1 ∨ s = -1) ∧ ⇑(dock U o) = PL.axis c s := by
    refine ⟨U.height + 1 + level o 0,if o then -1 else 1,by split <;> simp,?_⟩
    funext x
    cases o <;> simp [dock,level,PL.axis,PL.atLevel,PL.xy,PL.up]
    ring
  exact .join U L.1.val k hk name (src.sound _ L.1.property)
    (m L.2 k hk) (.move (dock U o) ax (film_count B (P.strip o U F.val) k))
    (P.retained_inter o U F k tr lo)

end Attach

theorem History.counted (g : Realized G) (l : Corners a) (h : History G D) : Counted D := by
  induction h with
  | mesh T _ => exact initial_count T
  | disk P u => exact principal P u
  | mark _ R ih => exact ih
  | join P use r o h tr out ih =>
    obtain ⟨b,v⟩ := named P o l use
    obtain ⟨B,M,_⟩ := allowed P g l use
    exact attach_count P o B M r v out (geometric g l h.register).collared tr ih

def CountedSheet (S : Sheet) :=
  ∀ (F : S.Color) (k : ℕ), k < 3 → Calculation (band F.val (· ≠ k)) (S.chi F k)

theorem Foam.counted (g : Realized G) (l : Corners a) {b : Bool} (m : (w,b) ∈ Disk.marked)
    (X Y : Foam G V) : CountedSheet (X.sheet Y (Exhaust.all_eight m)) := by
  intro F k hk
  let D := X.body
  let E := Y.body
  let a := X.traced
  let r := Y.traced
  let ok := Exhaust.all_eight m
  change Stack.Color D E at F
  change Calculation (band F.val (· ≠ k)) (Stack.counts D E a r ok F k)
  rw [Stack.retained_union D E a r ok F k]
  let p := Stack.splitPair D E a r ok F
  have ax : ∃ c s, (s = 1 ∨ s = -1) ∧ ⇑(Stack.turn D E) = PL.axis c s := by
    refine ⟨D.height + 1 + (E.height + 1),-1,Or.inr rfl,?_⟩
    funext x
    simp [Stack.turn,PL.axis,sub_eq_add_neg]
  exact .join D p.1.val k hk m (ok.sound _ p.1.property)
    (X.history.counted g l p.2.1 k hk)
    (.move (Stack.turn D E) ax (Y.history.counted g l p.2.2 k hk))
    (Stack.retained_inter D E a r ok F k (geometric g l X.history.register).collared)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
