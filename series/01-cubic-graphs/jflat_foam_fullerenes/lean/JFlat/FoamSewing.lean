/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FoamPairing

/-! Sew either orientation to a history. The adjunction is a theorem
for the ordinary closed polynomial, tested against every history. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam
noncomputable section
open MarkedInput Sewn

variable {t : Frame} {j : ℕ} {G : Geometry t.input} {X : View t.input.web[j]!}
  {Y : View t.input.web[(j+1)%4]!}
  (m : MarkedInput.Active t.input j) (n : MarkedInput.Active t.input ((j+1)%4))
  (P : Strip t.input j X Y) (use : Uses G P) (ok : Interface.allFour t = true) (hj : j < 4)

def forward (D : Foam G X) : Foam G Y :=
  ⟨P.attach false D.body D.traced,
   .join P use (ready m.colors n.colors hj (Roots.cert_at ok hj)) false
     D.history D.traced (n.rim _)⟩

def backward (E : Foam G Y) : Foam G X :=
  ⟨P.attach true E.body E.traced,
   .join P use (ready m.colors n.colors hj (Roots.cert_at ok hj)) true
     E.history E.traced (m.rim _)⟩

variable (g : Realized G) (c : Corners t.input) (A : FormulaAt G X) (B : FormulaAt G Y)

include g c in
theorem joints (D : Foam G X) (E : Foam G Y) :
    let A := forward m n P use ok hj D
    let B := backward m n P use ok hj E
    Joint X (D.body.height + 1) A.body.support A.body.regular ∧
    Joint Y (E.body.height + 1) B.body.support B.body.regular :=
  ⟨Built.sewing P false (geometric g c D.history.register) D.traced,
   Built.sewing P true (geometric g c E.history.register) E.traced⟩

include g c A B in
theorem slide (D : Foam G X) (E : Foam G Y) :
    ((forward m n P use ok hj D).sheet E (Exhaust.all_eight n.marked)).ordinary =
      (D.sheet (backward m n P use ok hj E) (Exhaust.all_eight m.marked)).ordinary := by
  let L := expansion m.marked g c A
  let R := expansion n.marked g c B
  let s := (stitch m n L R P use ok hj).saddle hj (Roots.cert_at ok hj)
  exact (pair (forward m n P use ok hj D) E n.marked g c B R).symm.trans
    ((s.slide (D.forget m.marked) (E.forget n.marked)).trans
      (pair D (backward m n P use ok hj E) m.marked g c A L))

def saddle :
    Saddle (boundary G X (Exhaust.all_eight m.marked)) (boundary G Y (Exhaust.all_eight n.marked)) :=
  ⟨forward m n P use ok hj,backward m n P use ok hj,slide m n P use ok hj g c A B⟩

theorem matching (L : Points.Expansion ((sources G).family X m.marked))
    (R : Points.Expansion ((sources G).family Y n.marked)) :
    (relation m.marked g c A L).Matches (relation n.marked g c B R)
      ((stitch m n L R P use ok hj).saddle hj (Roots.cert_at ok hj))
      (saddle m n P use ok hj g c A B) := by
  rintro _ D _ E rfl rfl
  exact pair (forward m n P use ok hj D) E n.marked g c B R

theorem shifts :
    (graded m.marked g c A).Shifts (graded n.marked g c B)
      (saddle m n P use ok hj g c A B) JFlat.shift[j]! :=
  fun D => P.degree false (D : Foam G X).body (D : Foam G X).traced

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Foam
