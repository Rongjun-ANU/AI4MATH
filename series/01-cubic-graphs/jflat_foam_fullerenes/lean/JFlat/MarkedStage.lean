/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RegisteredDisk
import JFlat.MarkedInput
import JFlat.FreeBoundary

/-! One geometry for each marked square. All the placements use its
four fixed views. Both lattices at W4 use the same four strips, the
same tester sets, the same reflection and the same closed invariant. -/
namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open W4Index Family.ClosedLaw

variable {a : Input} {t : Frame} {j n : ℕ} {d : Quad}

structure Active (a : Input) (j : ℕ) : Prop where
  marked : (a.web[j]!,j == 0) ∈ Disk.marked
  colors : a.colors[j]! = enumerate a.web[j]!
  rim : ∀ V : View a.web[j]!, AtRim V

theorem active (u : Rows t j n) (h : 0 < n) : Active t.input j :=
  let p := u.supported ⟨0,h⟩
  ⟨p.marked,u.colors,fun V => rim_of_support V p⟩

structure Corners (a : Input) : Prop where
  x : Active a 0
  y : Active a 1
  z : Active a 2
  w : Active a 3

theorem All.corners (H : All t d) (pos : 0 < d.a ∧ 0 < d.b ∧ 0 < d.c ∧ 0 < d.d) :
    Corners t.input :=
  ⟨active H.x pos.1,active H.y pos.2.1,active H.z pos.2.2.1,active H.w pos.2.2.2⟩

theorem c_corners (h : cFrame = some t) : Corners t.input :=
  (c_rows h).corners (by decide)

theorem w_corners {s e : Frame} (h : wFrames = some (t,s,e)) : Corners t.input := by
  rw [(w_input h).2.2]
  exact (w_rows h).2.2.corners (by decide)

structure Geometry (a : Input) where
  x : View a.web[0]!
  y : View a.web[1]!
  z : View a.web[2]!
  w : View a.web[3]!
  ih : Strip a 0 x y
  unzip : Strip a 1 y z
  saddle : Strip a 2 z w
  zip : Strip a 3 w x

inductive Uses (G : Geometry a) :
    {p : Input} → {j : ℕ} → {X : View p.web[j]!} → {Y : View p.web[(j+1)%4]!} →
    Strip p j X Y → Prop
  | ih : Uses G G.ih
  | unzip : Uses G G.unzip
  | saddle : Uses G G.saddle
  | zip : Uses G G.zip

abbrev Testers := ∀ {w : Web} {V : View w}, Body.Markable V → Prop

def Geometry.sources (G : Geometry a) (T : Testers) : Sources := ⟨T,Uses G⟩

/-- The two established KR inputs, stated on the entire generated
family. Rank refers to the kernel quotient before reduction at zero. -/
structure Theory (G : Geometry a) (T : Testers) (h : Corners a) where
  x : Points.Expansion ((G.sources T).family G.x h.x.marked)
  y : Points.Expansion ((G.sources T).family G.y h.y.marked)
  z : Points.Expansion ((G.sources T).family G.z h.z.marked)
  w : Points.Expansion ((G.sources T).family G.w h.w.marked)
  fx : x.law.Rank (enumerate a.web[0]!).size
  fy : y.law.Rank (enumerate a.web[1]!).size
  fz : z.law.Rank (enumerate a.web[2]!).size
  fw : w.law.Rank (enumerate a.web[3]!).size

variable {G : Geometry t.input} {T : Testers} {h : Corners t.input}

theorem contains {S : Sources} {X : View t.input.web[j]!}
    (m : Active t.input j) (u : Rows t j n) :
    Contains (S.family X m.marked) u := fun i v => Registered.disk (u.supported i) v

def side {S : Sources} {X : View t.input.web[j]!}
    (m : Active t.input j) (u : Rows t j n)
    (P : Points.Expansion (S.family X m.marked))
    (free : P.law.Rank (enumerate t.input.web[j]!).size)
    (card : t.input.colors[j]!.size = n) : Side Scalar64.roots t j n :=
  ⟨P.law.boundary,P.law.form (size_eq u),u,P.law.place u (contains m u),P.law.bound
    (by rw [← card,m.colors]; exact free)⟩

def stitch {S : Sources} {X : View t.input.web[j]!} {Y : View t.input.web[(j+1)%4]!}
    (m : Active t.input j) (l : Active t.input ((j+1)%4))
    (P : Points.Expansion (S.family X m.marked)) (Q : Points.Expansion (S.family Y l.marked))
    (B : Strip t.input j X Y) (permit : S.allowed B)
    (ok : Interface.allFour t = true) (hj : j < 4) :
    Sewing (t:=t) (j:=j) (P.law.form (congrArg Array.size m.colors))
      (Q.law.form (congrArg Array.size l.colors)) :=
  let valid := Roots.cert_at ok hj
  Sewn.sewing B P.law Q.law m.colors l.colors hj valid
    (S.closed B permit (ready m.colors l.colors hj valid) (m.rim _) (l.rim _))

namespace Theory
variable (P : Theory G T h) (ok : Interface.allFour t = true)

def diagram : Diagram :=
  ⟨P.x.law.boundary,P.y.law.boundary,P.z.law.boundary,P.w.law.boundary,
    (stitch h.x h.y P.x P.y G.ih (Uses.ih) ok (by decide)).saddle
      (by decide) (Roots.cert_at ok (by decide : 0 < 4)),
    (stitch h.y h.z P.y P.z G.unzip (Uses.unzip) ok (by decide)).saddle
      (by decide) (Roots.cert_at ok (by decide : 1 < 4)),
    (stitch h.z h.w P.z P.w G.saddle (Uses.saddle) ok (by decide)).saddle
      (by decide) (Roots.cert_at ok (by decide : 2 < 4)),
    (stitch h.w h.x P.w P.x G.zip (Uses.zip) ok (by decide)).saddle
      (by decide) (Roots.cert_at ok (by decide : 3 < 4))⟩

def stage (R : All t d) (b : t.input.colors[1]!.size = d.b)
    (c : t.input.colors[2]!.size = d.c) (e : t.input.colors[3]!.size = d.d) :
    Stage Scalar64.roots P.x.law.boundary t d where
  x := P.x.law.form (size_eq R.x)
  rows := R.x
  placement := P.x.law.place R.x (contains h.x R.x)
  y := side h.y R.y P.y P.fy b
  z := side h.z R.z P.z P.fz c
  w := side h.w R.w P.w P.fw e
  a := stitch h.x h.y P.x P.y G.ih Uses.ih ok (by decide)
  b := stitch h.y h.z P.y P.z G.unzip Uses.unzip ok (by decide)
  c := stitch h.z h.w P.z P.w G.saddle Uses.saddle ok (by decide)
  e := stitch h.w h.x P.w P.x G.zip Uses.zip ok (by decide)

theorem same_diagram (R : All t d) (b : t.input.colors[1]!.size = d.b)
    (c : t.input.colors[2]!.size = d.c) (e : t.input.colors[3]!.size = d.d) :
    (P.stage ok R b c e).diagram ok = P.diagram ok := rfl

theorem c30 (trace : cFrame = some t) :
    (P.diagram (Interface.c30 trace)).Ordinary cDims cRanks cHom := by
  have card := c_count trace
  let S := P.stage (Interface.c30 trace) (c_rows trace) card.a1 card.a2 card.a3
  obtain ⟨t',s,e,f,p⟩ := constants_c30 Scalar64.roots
  cases Option.some.inj (trace.symm.trans e)
  obtain ⟨z,g,form,chain⟩ := c30_certificate
  cases Option.some.inj (f.symm.trans g)
  have src := (Bool.and_eq_true_iff.mp four_replay).1
  rw [trace,f] at src
  have q := (Bool.and_eq_true_iff.mp src).1
  have u := q
  simp only [Frame.source,Bool.and_eq_true] at u
  have bound := P.x.law.bound P.fx
  rw [← h.x.colors,card.a0] at bound
  let B : Ordinary.Assembly Scalar64.roots t cDims :=
    ⟨⟨P.x.law.boundary,S.x,S.rows,S.placement,
        fun i hi => False.elim (undivided u.1.1.1.2 i hi)⟩,
      S.y.corner u.1.1.2,S.z.corner u.1.2,S.w.corner u.2,S.a,S.b,S.c,S.e⟩
  exact (P.diagram (Interface.c30 trace)).descend_chain
    ⟨reduced_bound bound,reduced_bound S.y.reduction,reduced_bound S.z.reduction,
      reduced_bound S.w.reduction⟩ (B.evidence (Interface.c30 trace) p) form chain

end Theory
end
end JFlat.Disk.MarkedInput
