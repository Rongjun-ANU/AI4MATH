/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Degree

/-! Transport the divided column between the two computed frames.
The gluing data need only place the numerators. They do not specify
a representative of a divided column or choose the ordinary rank. -/
namespace JFlat.Disk.W4Index
noncomputable section
open Integral Spherical.Fixed Spherical.Fixed.Ordinary TripleDots
variable {t small enlarged : Frame} {z : WResult}
  {L K : Type} [Field L] [Field K] {r : Roots L} {A : Boundary}
  {X : Form r A (size t 0)} {U : Rows t 0 180}
  {Y : Form r A (size enlarged 0)} {W : Rows enlarged 0 180}

theorem encode_injective : Function.Injective encode := by
  have patch : Function.Injective (fun p : Patch => (p.r,p.x,p.cap)) := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
    simpa using h
  rintro ⟨a,b⟩ ⟨x,y⟩ e
  simp only [encode,Prod.mk.injEq] at e
  exact congrArg₂ Word.mk (List.map_injective_iff.mpr patch e.1) e.2

theorem same_lists (h : sameNumerator t enlarged = true) :
    size t 0 = size enlarged 0 ∧
      Roots.lists t 0 first.val = Roots.lists enlarged 0 first.val := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have cols := eq_of_beq a
  have words := List.map_injective_iff.mpr encode_injective (eq_of_beq b)
  refine ⟨congrArg Array.size cols,?_⟩
  unfold Roots.lists Roots.book Roots.pagesOf
  rw [cols,words]

theorem transport (h : sameNumerator t enlarged = true) (P : Placed X U) (Q : Placed Y W)
    (cards : Y.cards = X.cards)
    (mem : InELattice X (Form.sum A (P.pieces first))) :
    InELattice Y (Form.sum A (Q.pieces first)) := by
  obtain ⟨n,e⟩ := same_lists h
  have gen (a b : A.Foam) (k : ℕ) : Y.Q k (A.gen a) (A.gen b) = X.Q k (A.gen a) (A.gen b) := by
    apply binary_injective (K:=L)
    rw [Y.closed,X.closed,cards,← n]
  have val (b : A.Foam) (k : ℕ) : coordinate Y b k = coordinate X b k := by
    unfold coordinate
    simp only [gen]
  have sum (b : A.Foam) (k : ℕ) :
      Y.Q k (Form.sum A (Q.pieces first)) (A.gen b) =
        X.Q k (Form.sum A (P.pieces first)) (A.gen b) := by
    have one : Form.sum A [b] = A.gen b := by simp [Form.sum]
    have right : Y.packet [b] = X.packet [b] := by rw [Form.packet,Form.packet,cards]
    apply binary_injective (K:=L)
    rw [← one,Y.combine,X.combine,perm r (reorder (Q.inventory first)
        (fun i _ => List.Perm.refl (Y.packet [b] i))),
      perm r (reorder (P.inventory first) (fun i _ => List.Perm.refl (X.packet [b] i))),
      right,← n,e]
  obtain ⟨p,hp⟩ := mem
  refine ⟨p,?_⟩
  funext b k
  have f := congrFun (congrFun hp b) k
  unfold polyClass at f ⊢
  rw [include_coord,sum,val]
  rw [include_coord] at f
  exact f

theorem lift (h : sameNumerator t enlarged = true) (P : Placed X U) (Q : Placed Y W)
    (cards : Y.cards = X.cards) (M : Marking X) (reg : Regular X)
    (ok : enlarged.prepared 0 180 true = true)
    (mem : InELattice X (Form.sum A (P.pieces first))) : Q.Lifts := by
  have sz := (same_lists h).1
  have reg' : Regular Y := by
    intro a b
    rw [cards,← sz]
    exact reg a b
  let N : Marking Y := ⟨M.add,by
    intro a i hi
    rw [cards]
    exact M.cards a i (by rwa [sz])⟩
  exact Q.lift127 ok N reg' (transport h P Q cards mem)

theorem undivided {n j : ℕ} (ok : t.prepared j n false = true) (i : Fin n) :
    (t.original j i.val).divide ≠ true := by
  intro hi
  have g := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_finRange i)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at g
  have shape := g.1.1.2
  simp [hi] at shape

/-- Each unmarked corner carries only its raw placement and a reduction
of the closed pairing of the specified size. -/
structure Side (r : Roots L) (t : Frame) (j n : ℕ) where
  boundary : Boundary
  form : Form r boundary (size t j)
  rows : Rows t j n
  placement : Placed form rows
  reduction : Reduced boundary n

def Side.corner {j n : ℕ} (S : Side r t j n) (h : t.prepared j n false = true) :
    Ordinary.Corner r t j n :=
  ⟨S.boundary,S.form,S.rows,S.placement,fun i hi => False.elim (undivided h i hi)⟩

/-- The same underlying L₀ boundary is used for raw and divided words. -/
structure Stage (r : Roots L) (A : Boundary) (t : Frame) (d : Quad) where
  x : Form r A (size t 0)
  rows : Rows t 0 d.a
  placement : Placed x rows
  y : Side r t 1 d.b
  z : Side r t 2 d.c
  w : Side r t 3 d.d
  a : Sewing x y.form
  b : Sewing y.form z.form
  c : Sewing z.form w.form
  e : Sewing w.form x

namespace Stage
open Roots
variable {d : Quad} {s : Square} {flag : Bool} (S : Stage r A t d)
  (ok : Interface.allFour t = true)

def diagram : Diagram :=
  ⟨A,S.y.boundary,S.z.boundary,S.w.boundary,
    S.a.saddle (by decide) (cert_at ok (by decide : 0 < 4)),
    S.b.saddle (by decide) (cert_at ok (by decide : 1 < 4)),
    S.c.saddle (by decide) (cert_at ok (by decide : 2 < 4)),
    S.e.saddle (by decide) (cert_at ok (by decide : 3 < 4))⟩

theorem descend {ranks hom : Quad} (h : t.source w4 4 d flag = true)
    (l : S.placement.Lifts) (bound : A.Bound d.a)
    (p : Pairings r t d s) (form : Realizes s d) (chain : Chain s d ranks hom) :
    (S.diagram ok).Ordinary d ranks hom := by
  simp only [Frame.source,Bool.and_eq_true] at h
  let B : Ordinary.Assembly r t d :=
    ⟨⟨A,S.x,S.rows,S.placement,l⟩,S.y.corner h.1.1.2,S.z.corner h.1.2,S.w.corner h.2,
      S.a,S.b,S.c,S.e⟩
  exact (S.diagram ok).descend_chain
    ⟨bound,reduced_bound S.y.reduction,reduced_bound S.z.reduction,reduced_bound S.w.reduction⟩
    (B.evidence ok p) form chain

end Stage

theorem calculate (trace : wFrames = some (t,small,enlarged))
    (P : Placed X U) (M : Marking X) (reg : Regular X)
    (S : Stage r A small wSmall) (E : Stage r A enlarged wDims)
    (cards : E.x.cards = X.cards)
    (same : sameNumerator t enlarged = true)
    (B : FreeData X 180) (choice :
      ((inclusion B P).det = 1 ∧ A.Bound 178) ∨
      ((inclusion B P).det = Polynomial.X ∧ B.H.det = 1 ∧
        (∃ V, Replaced (inclusion B P) V first) ∧
        InELattice X (Form.sum A (P.pieces first)))) :
    ((inclusion B P).det = 1 ∧ (S.diagram (Interface.w4 trace).2.1).Ordinary wSmall wRanks wHom) ∨
    ((∃ V, Replaced (inclusion B P) V first) ∧
      (E.diagram (Interface.w4 trace).2.2).Ordinary wDims wGeneric acyclic) := by
  obtain ⟨a,b,c,z,g,f,_,h,k⟩ := constants_w4 r
  have eq := Option.some.inj (trace.symm.trans g)
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  obtain ⟨q,j,v⟩ := w4_certificate
  cases Option.some.inj (f.symm.trans j)
  have prep := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,f] at prep
  simp only [wPass,Bool.and_eq_true] at prep
  rcases choice with ⟨unit,bound⟩|⟨_,_,rep,mem⟩
  · have src := prep.1.1.1.2
    have use := src
    simp only [Frame.source,Bool.and_eq_true] at use
    exact .inl ⟨unit,S.descend _ src (fun i hi => False.elim (undivided use.1.1.1.2 i hi))
      bound h v.pairedForm v.paired⟩
  · have src := prep.1.2
    have use := src
    simp only [Frame.source,Bool.and_eq_true] at use
    have l := lift same P E.placement cards M reg use.1.1.1.2 mem
    exact .inr ⟨rep,E.descend _ src l (reduced_bound B.reduced) k v.liftOneForm v.liftOne⟩

open Ordinary.Family.ClosedLaw
variable {w : Web} {D : View w} {C : Ordinary.Family D}

/-- The coordinate content of freeness and the closed pairing in
the chosen basis. The basis need not respect the grading. -/
structure Coordinates (law : C.ClosedLaw r) (n : ℕ) where
  H : Sq (Fin n)
  vec : C.Generator → Fin n → S
  spans : Submodule.span S (Set.range vec) = ⊤
  pairing : ∀ a b k, law.poly a b k = (Integral.pairing H (vec a) (vec b)).coeff k

def Coordinates.free {n m : ℕ} {law : C.ClosedLaw r} (B : Coordinates law n)
    (dim : m = (enumerate w).size) : FreeData (law.form dim) n where
  H := B.H
  vec := B.vec
  deg := fun a : C.Generator => a.val.degree
  spans := B.spans
  read a b k := (coeff_gen (law.cuts dim) a b k).trans (B.pairing a b k)
  weight a b k := by
    change coeffForm (law.cuts dim) k _ _ ≠ 0 → _
    rw [coeff_gen]
    exact law.homogeneous a b k

variable {view : View t.input.web[0]!} {family : Ordinary.Family view}
  (law : family.ClosedLaw r) (B : Coordinates law 180) (R : Rows t 0 180)
  (inc : Contains family R)

theorem weights (h : Data t z) (i : Fin 180) :
    ∀ a ∈ (law.place R inc).pieces i, (B.free (size_eq R)).deg a = degree t 0 i := by
  intro a ha
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  change ((R.supported i).exhibit view u).degree = (t.v 0 i.val).degree
  rw [Supported.exhibit_degree,R.observe]
  change u.val.deg = (t.original 0 i.val).deg
  rw [Expression.deg,(entry h.a i i).1]
  simpa using (valid_terms (R.supported i).valid u.property).2.2

variable {V α : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Both ordinary branches from one set of generator data. In particular
there is no premise about the index, the class of column 127, spanning
by the raw words or the dimension of the ordinary quotient. -/
theorem ordinary (trace : wFrames = some (t,small,enlarged)) (f : F →+* K)
    (tests : TwoPoint ((B.free (size_eq R)).tests f) V α)
    (track : ∀ a : family.Generator, Body.Track a.val)
    (add : ∀ a, family.included (track a).add)
    (S : Stage r law.boundary small wSmall) (E : Stage r law.boundary enlarged wDims)
    (cards : E.x.cards = (law.form (size_eq R)).cards) :
    let T := inclusion (B.free (size_eq R)) (law.place R inc)
    Module.finrank F (degreeMinusOne law.boundary (fun a : family.Generator => a.val.degree)) = 19 ∧
      ((T.det = 1 ∧ (S.diagram (Interface.w4 trace).2.1).Ordinary wSmall wRanks wHom) ∨
       ((∃ V, Replaced T V first) ∧
        (E.diagram (Interface.w4 trace).2.2).Ordinary wDims wGeneric acyclic)) := by
  obtain ⟨z,e,cert⟩ := w4_certificate
  have ok := checked
  rw [trace,e] at ok
  have h := Bool.and_eq_true_iff.mp ok
  have alts := lattice trace (B.free (size_eq R)) (law.place R inc) f
    (weights law B R inc (of_check h.1)) tests
  constructor
  · have raw := of_check h.1
    refine degree_count (B.free (size_eq R)) (law.place R inc).pieces raw cert
      (congruence raw.a (r.direct_w4 trace).1 (by decide) (B.free (size_eq R)) (law.place R inc)) ?_ ?_
    · exact fun i => (B.free (size_eq R)).graded _ _ _ (weights law B R inc raw i)
    · exact alts.imp And.left (fun a => a.2.2.1)
  exact calculate trace (law.place R inc) (law.marking (size_eq R) track add)
    (regular_fromClosed (law.cuts _) (law.weights _)) S E cards h.2 _ alts

end
end JFlat.Disk.W4Index
