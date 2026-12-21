/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ClosedEquality
import JFlat.RefinedCounts
import JFlat.FoamHistory

/-! Compare two incoming descriptions against every other history.
The argument applies before the closed polynomiality hypothesis. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Roots MarkedInput
variable {w : Web} {V : View w}

structure Relabel (D E : Body V) where
  colors : ∀ c, D.Color c ≃ E.Color c
  keeps : ∀ c f, SameTerm (D.term f) (E.term (colors c f))

namespace Relabel
variable {D E : Body V} (r : Relabel D E) (T : Body V)
  (d : D.Traced) (e : E.Traced) (t : T.Traced) (ok : Exhaust.Exact w (enumerate w).toList)
  (dbl : (w.flatMap labels).Perm (edges w ++ edges w))

def pairs : Stack.Pairing D T ≃ Stack.Pairing E T :=
  Equiv.sigmaCongrRight fun c => (r.colors c.val).prodCongr (Equiv.refl _)

def whole : Stack.Color D T ≃ Stack.Color E T :=
  (Stack.cutEquiv D T d t ok).symm.trans ((r.pairs T).trans (Stack.cutEquiv E T e t ok))

include dbl in
theorem compare (f : Stack.Color D T) :
    SameTerm (Stack.cellTerm D T d t ok f)
      (Stack.cellTerm E T e t ok (r.whole T d e t ok f)) := by
  rw [Stack.term_eq D T d t ok dbl,Stack.term_eq E T e t ok dbl]
  let p := Stack.splitPair D T d t ok f
  have j : Stack.splitPair E T e t ok (r.whole T d e t ok f) = r.pairs T p :=
    (Stack.cutEquiv E T e t ok).symm_apply_apply _
  rw [j]
  exact (r.keeps p.1.val p.2.1).join (T.term p.2.2)

include r dbl in
theorem rational :
    Sheet.KR.rational (Stack.close D T d t ok) = Sheet.KR.rational (Stack.close E T e t ok) := by
  apply Sheet.fraction_congr (r.whole T d e t ok)
  intro f
  obtain ⟨a,b,c,m⟩ := r.compare T d e t ok dbl f
  refine ⟨a,b,c,?_⟩
  change ((Stack.sites D T).map _).Perm ((Stack.sites E T).map _)
  have q := Stack.sites_read D T d t ok f
  have u := Stack.sites_read E T e t ok (r.whole T d e t ok f)
  exact (List.Perm.of_eq q).trans ((m.flatMap_right _).trans (List.Perm.of_eq u.symm))

end Relabel

variable {a : Input} (G : Geometry a) (k : AtRim V) {b : Bool} (p : (w,b) ∈ Disk.marked)
  {A B : Drawing V} {h : Reembed A B}

def Drawing.incoming (A : Drawing V) : Foam G V := ⟨A.body,.mesh A k⟩

def Drawing.state (A : Drawing V) :=
  let L := Foam.boundary G V (Exhaust.all_eight p)
  L.classOf (L.gen (A.incoming G k))

theorem Subdivision.respects (d : Subdivision h) (m : h.dotted) :
    A.body.degree = B.body.degree ∧ A.state G k p = B.state G k p := by
  let L := Foam.boundary G V (Exhaust.all_eight p)
  let r : Relabel B.body A.body := ⟨h.reindex,d.term m⟩
  refine ⟨d.degree m,(L.class_eq _ _).mpr ?_⟩
  intro y
  erw [L.close_gen,L.close_gen]
  let T : Foam G V := y
  exact (Sheet.scalar_congr (r.rational T.body (B.incoming G k).traced (A.incoming G k).traced
    T.traced (Exhaust.all_eight p) (edge_twice p))).symm

/-- Ordinary classes and degrees agree along any zigzag of the
certified changes of triangulation and dot movements. -/
def Refines (A B : Drawing V) :=
  ∃ h : Reembed A B, h.dotted ∧ Nonempty (Subdivision h)

def RegisteredDrawings (G : Geometry a) :=
  ∀ {w : Web} {V : View w} (k : AtRim V) {b : Bool} (p : (w,b) ∈ Disk.marked),
    (∀ A : Drawing V, Registered (sources G) A.body) ∧
    ∀ A B : Drawing V, Relation.EqvGen Refines A B →
      A.body.degree = B.body.degree ∧ A.state G k p = B.state G k p

theorem register_drawings : RegisteredDrawings G := by
  intro w V k b p
  refine ⟨fun A => enters G k A,?_⟩
  intro A B r
  induction r with
  | rel A B h =>
    obtain ⟨h,m,⟨d⟩⟩ := h
    exact d.respects G k p m
  | refl => exact ⟨rfl,rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ _ _ _ l r => exact ⟨l.1.trans r.1,l.2.trans r.2⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
