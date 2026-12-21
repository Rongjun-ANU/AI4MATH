/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedStage
import JFlat.GeneratorBasis

/-! The polynomial and parity rules for closed stacks suffice. Obtain
the four one-variable ranks from the two rotation replays. The W4
source uses the raw Gram matrix at E = 1. All other corners use their
nonsingular constant pairings. -/
namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary W4Index Family.ClosedLaw
open Matrix Integral Polynomial
variable {a : Input} {t s e : Frame} {k n j : ℕ} {d : Quad}

theorem unit_lower {z : ℤ} {g : Bits} {A : Boundary} {Y : Form Scalar64.roots A (size t j)}
    {U : Rows t j n} (chk : unitCheck t j n z g = true) (dir : Scalar64.roots.Direct t)
    (hj : j < 4) (P : Placed Y U) (B : FreeData Y k) (full : (decode n n g).rank = n) :
    n ≤ k := by
  let T : Matrix (Fin k) (Fin n) S := Matrix.of fun i m => B.total (P.pieces m) i
  have e : gram t j n g = Tᵀ * B.H * T := by
    rw [Matrix.mul_assoc]
    ext i m : 1
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro q
    rw [← W4Index.placement chk dir hj P,B.evaluation]
    rfl
  have r := (W4Index.block chk).2.2
  rw [e,Matrix.map_mul,Matrix.map_mul] at r
  rw [← r] at full
  exact full.ge.trans ((rank_mul_le_right _ _).trans (rank_le_height _))

structure Laws (G : Geometry a) (T : Testers) (h : Corners a) where
  x : Points.Expansion ((G.sources T).family G.x h.x.marked)
  y : Points.Expansion ((G.sources T).family G.y h.y.marked)
  z : Points.Expansion ((G.sources T).family G.z h.z.marked)
  w : Points.Expansion ((G.sources T).family G.w h.w.marked)

theorem from_zero {S : Sources} {V : View t.input.web[j]!}
    (m : Active t.input j) (P : Points.Expansion (S.family V m.marked))
    {R : Rows t j n} {M : Mat n n} (h : R.closedGram Scalar64.roots M) (full : M.rank = n)
    (prep : t.prepared j n false = true) (count : t.input.colors[j]!.size = n) :
    P.law.Rank (enumerate t.input.web[j]!).size := by
  rw [m.colors] at count
  rw [count]
  obtain ⟨k,hk,b⟩ := bounded P count.symm
  have bound := reduced_bound (P.law.bound b)
  have lift : (P.law.place R (contains m R)).Lifts :=
    fun i hi => False.elim (undivided prep i hi)
  have form := (P.law.place R (contains m R)).gram lift h
  have dim := (P.law.boundary.saturation ⟨bound.1,bound.2.trans hk⟩ form full).2.2
  have eq := hk.antisymm (dim ▸ bound.2)
  exact eq ▸ b

variable {G : Geometry t.input} {T : Testers} {h : Corners t.input}

theorem from_unit (trace : wFrames = some (t,s,e)) (P : Laws G T h) :
    P.x.law.Rank (enumerate t.input.web[0]!).size := by
  obtain ⟨k,hk,b⟩ := bounded P.x rfl
  have R := (w_rows trace).1
  obtain ⟨q,eq,c⟩ := w4_certificate
  have lo := unit_lower (W4Index.data trace eq).a (Scalar64.roots.direct_w4 trace).1 (by decide)
    (P.x.law.place R (contains h.x R)) ((P.x.law.fromRank b).free (size_eq R)) c.unitForm.2.2.2.1
  have sz : (enumerate t.input.web[0]!).size = 180 := by
    rw [← h.x.colors]
    exact (w_count trace).a0
  have eq' : k = (enumerate t.input.web[0]!).size := hk.antisymm (sz.le.trans lo)
  exact eq' ▸ b

structure Laws.Ranks (P : Laws G T h) : Prop where
  fx : P.x.law.Rank (enumerate t.input.web[0]!).size
  fy : P.y.law.Rank (enumerate t.input.web[1]!).size
  fz : P.z.law.Rank (enumerate t.input.web[2]!).size
  fw : P.w.law.Rank (enumerate t.input.web[3]!).size

def Laws.theory (P : Laws G T h) (r : P.Ranks) : Theory G T h :=
  ⟨P.x,P.y,P.z,P.w,r.fx,r.fy,r.fz,r.fw⟩

theorem Laws.c_ranks (P : Laws G T h) (trace : cFrame = some t) : P.Ranks := by
  have card := c_count trace
  obtain ⟨t',s,e,f,p⟩ := constants_c30 Scalar64.roots
  cases Option.some.inj (trace.symm.trans e)
  obtain ⟨z,g,form,_⟩ := c30_certificate
  cases Option.some.inj (f.symm.trans g)
  have src := (Bool.and_eq_true_iff.mp four_replay).1
  rw [trace,f] at src
  have u := (Bool.and_eq_true_iff.mp src).1
  simp only [Frame.source,Bool.and_eq_true] at u
  exact ⟨from_zero h.x P.x p.g0 form.2.2.2.1 u.1.1.1.2 card.a0,
    from_zero h.y P.y p.g1 form.1.1 u.1.1.2 card.a1,
    from_zero h.z P.z p.g2 form.2.1.1 u.1.2 card.a2,
    from_zero h.w P.w p.g3 form.2.2.1.1 u.2 card.a3⟩

theorem Laws.w_ranks (P : Laws G T h) (trace : wFrames = some (t,s,e)) : P.Ranks := by
  have fx := from_unit trace P
  have card := w_count trace
  obtain ⟨u,v,b,z,eq,k,_,q,_⟩ := constants_w4 Scalar64.roots
  have r := Option.some.inj (trace.symm.trans eq)
  simp only [Prod.mk.injEq] at r
  obtain ⟨rfl,rfl,rfl⟩ := r
  obtain ⟨o,l,c⟩ := w4_certificate
  cases Option.some.inj (k.symm.trans l)
  have prep := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,k] at prep
  simp only [wPass,Bool.and_eq_true] at prep
  have us := prep.1.1.1.2
  simp only [Frame.source,Bool.and_eq_true] at us
  have qs := (w_input trace).2.1
  obtain ⟨a,_,_,_,_⟩ := t
  obtain ⟨b,l,m,n,o⟩ := s
  change a = b at qs
  subst b
  let f : Frame := ⟨a,l,m,n,o⟩
  exact ⟨fx,
    from_zero (t:=f) h.y P.y q.g1 c.pairedForm.1.1 us.1.1.2 card.a1,
    from_zero (t:=f) h.z P.z q.g2 c.pairedForm.2.1.1 us.1.2 card.a2,
    from_zero (t:=f) h.w P.w q.g3 c.pairedForm.2.2.1.1 us.2 card.a3⟩

end
end JFlat.Disk.MarkedInput
