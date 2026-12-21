/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutW4Join

/-! The exceptional column is a class of degree minus five. Its
numerator need not be a single word. For the other columns, summing
the realized words on the free span suffices. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic JFlat.Boundary.Restriction
variable {t : Frame} {G : Geometry t.input} {l : Corners t.input}
namespace Oblique
open W4Index
variable {s e : Frame}
open Family.ClosedLaw

theorem ordinary_row {A : Boundary} {j n : ℕ} {U : Rows t j n}
    {D : Form Scalar64.roots A (size t j)} (Z : Placed D U) (l : Z.Lifts)
    (i : Fin n) (h : (t.original j i.val).divide ≠ true) :
    A.classOf (Z.reps l i) = A.classOf (Form.sum A (Z.pieces i)) := by
  have delay : Rows.delay i.val t j = 0 := by simp [Rows.delay,offset,h]
  have mult : D.Multiple (Rows.delay i.val t j) (Form.sum A (Z.pieces i)) (Z.reps l i) :=
    (Z.available l i).choose_spec
  apply A.inspect_injective
  funext y
  have e := mult (A.gen y) 0
  rw [delay,ite_eq_left le_rfl,Nat.sub_zero,D.zero,D.zero,inspect_test,inspect_test] at e
  exact e.symm

theorem lifted {n : ℕ} {B : Mat n n} {X : View t.input.web[0]!} {M : Active t.input 0}
    (S : Site X M.marked) (r : Site.Realizes (V:=X) (b:=true))
    (P : Points.Expansion (familyAt G X M.marked))
    (U : Rows t 0 n) (cap : P.law.boundary.Bound n)
    (p : t.prepared 0 n true = true)
    (l : (P.law.place U (contains M U)).Lifts)
    (g : U.closedGram Scalar64.roots B) (rank : Matrix.rank B = n)
    (neg : (StateDegree.ofLaw P.law).piece (-5) ≤ spanOf P.law.boundary (S.pick G)) :
    Full (A:=P.law.boundary) (S.pick G) := by
  let Z := P.law.place U (contains M U)
  let H := spanOf P.law.boundary (S.pick G)
  have span := (P.law.boundary.saturation cap (Z.gram l g) rank).1.2
  refine ⟨symmetric M.marked P,fun v => span_le span H ?_ v⟩
  intro i
  by_cases h : (t.original 0 i.val).divide = true
  · have a := List.all_eq_true.mp (Bool.and_eq_true_iff.mp p).2 i (List.mem_finRange i)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    have wt : (t.original 0 i.val).deg = -5 := by
      have y := a.1.1.2
      simp [h] at y
      exact y.2
    have e := StateDegree.placed P.law U (contains M U) l i
    rw [U.observe] at e
    change P.law.boundary.classOf (Z.reps l i) ∈
      (StateDegree.ofLaw P.law).piece (t.original 0 i.val).deg at e
    rw [wt] at e
    exact neg e
  rw [ordinary_row Z l i h,Form.sum,map_list_sum]
  apply list_sum_mem
  intro z hz
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
  obtain ⟨A,_,a⟩ := S.supported P.law r (U.supported i) u (Z.part i u) rfl
  exact in_span _ _ (S.cut A) a

theorem smaller {n : ℕ} {B : Mat n n} {X : View t.input.web[0]!} {M : Active t.input 0}
    (S : Site X M.marked) (r : Site.Realizes (V:=X) (b:=true))
    (P : Points.Expansion (familyAt G X M.marked)) (U : Rows t 0 n)
    (cap : P.law.boundary.Bound n) (p : t.prepared 0 n false = true)
    (g : U.closedGram Scalar64.roots B) (rank : Matrix.rank B = n) :
    Full (A:=P.law.boundary) (S.pick G) := by
  let Z := P.law.place U (contains M U)
  have l : Z.Lifts := fun i hi => False.elim (undivided p i hi)
  have span := (P.law.boundary.saturation cap (Z.gram l g) rank).1.2
  refine ⟨symmetric M.marked P,of_sample _ span ?_⟩
  intro i
  obtain ⟨u,e⟩ := single_row Z l p i
  obtain ⟨A,_,eq⟩ := S.supported P.law r (U.supported i) u (Z.part i u) rfl
  exact ⟨S.cut A,e.trans eq⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
theorem spans (S : Sites G l) (P : Theory G (start chosen.extend) l)
    (trace : wFrames = some (t,s,e)) (r : Sites.RealizedWords G) : S.Spans P := by
  obtain ⟨_,qs,qe⟩ := w_input trace
  obtain ⟨a,v,u,w,i⟩ := t
  obtain ⟨b,m,x,y,j⟩ := s
  obtain ⟨c,n,d,k,z⟩ := e
  change a = b at qs
  change a = c at qe
  subst b c
  let f : Frame := ⟨a,m,x,y,j⟩
  let e : Frame := ⟨a,n,d,k,z⟩
  obtain ⟨t',s',e',q,fr,res,_,g,h⟩ := constants_w4 Scalar64.roots
  have eq := Option.some.inj (trace.symm.trans fr)
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  obtain ⟨q',qr,cert⟩ := w4_certificate
  cases Option.some.inj (res.symm.trans qr)
  have prep := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,res] at prep
  simp only [wPass,Bool.and_eq_true,Frame.source] at prep
  have a0 := prep.1.1.1.2
  have card := w_count trace
  have hm := cert.pairedForm
  refine ⟨?_,S.y.full (t:=f) (M:=l.y) r.2.1 P.y P.fy card.a1 g.b a0.1.1.2 g.g1 hm.1.1,
    S.z.full (t:=f) (M:=l.z) r.2.2.1 P.z P.fz card.a2 g.c a0.1.2 g.g2 hm.2.1.1,
    S.w.full (t:=f) (M:=l.w) r.2.2.2 P.w P.fw card.a3 g.e a0.2 g.g3 hm.2.2.1.1⟩
  obtain ⟨R,_,_⟩ := w_rows trace
  let B := P.x.law.fromRank (P.x_rank trace)
  let src := G.sources (start chosen.extend)
  have tests := Points.Data.evaluations P.x B (Points.actual trace)
    (src.includes G.x l.x.marked) (size_eq R)
  have hyp := W4Index.checked
  rw [trace,res] at hyp
  have H := Bool.and_eq_true_iff.mp hyp
  let Z := P.x.law.place R (contains l.x R)
  have alts := lattice trace (B.free (size_eq R)) Z Points.bits
    (weights P.x.law B R (contains l.x R) (of_check H.1)) tests.twoPoint
  rcases alts with ⟨_,cap⟩|⟨_,_,_,mem⟩
  · exact smaller (t:=f) (G:=G) (M:=l.x) S.x r.1 P.x g.a cap a0.1.1.1.2 g.g0 hm.2.2.2.1
  · have hx := prep.1.2.1.1.1.2
    let M := P.x.law.marking (size_eq R) (src.rail (hw:=l.x.marked)) (src.add (hw:=l.x.marked))
    have L := W4Index.lift H.2 Z (P.x.law.place (t:=e) h.a (contains (t:=e) l.x h.a)) rfl M
      (TripleDots.regular_fromClosed (P.x.law.cuts _) (P.x.law.weights _)) hx mem
    have gaps := Oblique.data trace
    have ny := missing (t:=f) P.y g.b (contains (t:=f) l.y g.b)
      a0.1.1.2 P.fy card.a1 g.g1 hm.1.1 gaps.2.2.1
    have nw := missing (t:=f) P.w g.e (contains (t:=f) l.w g.e)
      a0.2 P.fw card.a3 g.g3 hm.2.2.1.1 gaps.2.2.2
    have neg := minus_five P (Interface.w4 trace).1 card ny nw S r gaps.2.1
    exact lifted (t:=e) (G:=G) (M:=l.x) S.x r.1 P.x h.a
      (reduced_bound (P.x.law.bound (P.x_rank trace))) hx L h.g0 cert.liftOneForm.2.2.2.1 neg

end Oblique

end
end JFlat.Disk.MarkedInput.CutTests
