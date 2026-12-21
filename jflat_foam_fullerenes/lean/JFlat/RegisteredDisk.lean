/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PointApply
import JFlat.SewnTransfer

/-! Construct the family used for the universal quotient by closing any
collection of initial testers under the geometric operations. In particular
a selected disk, a new triple of dots and a sewn or reflected strip do not
require separate membership proofs. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Sewn

variable {w : Web} {V : View w} {b : Bool} {e : Expression}
  {a : Input} {j n : ℕ} {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!}

theorem terminal_edge (P : Supported w b e) (u : Supported.Index e) :
    ∃ k, k ∈ edges w := by
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp P.valid).2 _ u.property
  have active := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp good).2).1).2
  have count := one_circle (valid_terms P.valid u.property).1
  obtain ⟨z,hz,cap⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one count.symm)
  have keep := List.all_eq_true.mp (Bool.and_eq_true_iff.mp active).2 z hz
  refine ⟨z.cap,List.contains_iff_mem.mp (List.all_eq_true.mp keep _ ?_)⟩
  have ne : z.cap ≠ 0 := bne_iff_ne.mp cap
  simp [capLabels,ne]

def projected (V : View w) (P : Supported w b e) (u : Supported.Index e) : Body.Markable V :=
  ⟨P.exhibit V u,P.traced V u,P.homogeneous V u,
    ⟨(P.alignment u).body_track V (P.rim_ok u) u.val.dots (terminal_edge P u).choose_spec⟩⟩

theorem has_projected (V : View w) (P : Supported w b e) :
    Nonempty (Body.Markable V) := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil e.terms (show e.terms ≠ [] by
    intro h
    have m := (Bool.and_eq_true_iff.mp P.valid).1
    simp [h] at m)
  exact ⟨projected V P ⟨u,hu⟩⟩

def AtRim (V : View w) :=
  (∃ e, e ∈ edges w) ∧ (∀ e ∈ edges w, ∃ u, rim V e u) ∧
    Exhaust.Exact w (enumerate w).toList

theorem rim_of_support (V : View w) (P : Supported w b e) : AtRim V := by
  obtain ⟨D,h,g,⟨r⟩⟩ := Classical.choice (has_projected V P)
  obtain ⟨k,hk,_⟩ := r.boundary_color h
  exact ⟨⟨k,hk⟩,h.nonempty,Exhaust.all_eight P.marked⟩

namespace Sewn.Strip
variable (P : Strip a j X Y) (o : Bool)
  (D : Body (Sewn.diagram (a:=a) (j:=j) X Y o)) (h : D.Traced)
  (out : AtRim (Sewn.diagram (a:=a) (j:=j) X Y (!o)))

def track (out : AtRim (Sewn.diagram (a:=a) (j:=j) X Y (!o))) :
    Body.Track (P.attach o D h) where
  u := (out.2.1 _ out.1.choose_spec).choose
  regular := by
    intro t lo hi
    let u := (out.2.1 _ out.1.choose_spec).choose
    have hu := (out.2.1 _ out.1.choose_spec).choose_spec
    have m := (P.openEdge (!o) u (1-t) (by linarith) (by linarith)).mpr
      ⟨_,out.1.choose_spec,hu⟩
    refine Or.inr ⟨_,m,?_⟩
    rw [at_roof,show D.height + 4 - (1-t) = D.height + 3 + t by ring]
    rfl

end Sewn.Strip

/-- Initial testers may be infinite and have arbitrary extension counts.
Each permitted geometric strip can be used in both directions. -/
structure Sources where
  initial : ∀ {w : Web} {V : View w}, Body.Markable V → Prop
  allowed : ∀ {a : Input} {j : ℕ} {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!},
    Strip a j X Y → Prop

inductive Registered (S : Sources) : {w : Web} → {V : View w} → Body V → Prop
  | initial {w : Web} {V : View w} (D : Body.Markable V) (m : S.initial D) :
      Registered S D.val
  | disk {w : Web} {V : View w} {b : Bool} {e : Expression}
      (P : Supported w b e) (u : Supported.Index e) : Registered S (P.exhibit V u)
  | mark {w : Web} {V : View w} {D : Body V} (m : Registered S D) (R : Body.Track D) :
      Registered S R.add
  | join {a : Input} {j : ℕ} {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!}
      (P : Strip a j X Y) (use : S.allowed P) (r : Ready a j) (o : Bool)
      {D : Body (Sewn.diagram (a:=a) (j:=j) X Y o)} (m : Registered S D) (h : D.Traced)
      (out : AtRim (Sewn.diagram (a:=a) (j:=j) X Y (!o))) :
      Registered S (P.attach o D h)

namespace Registered
variable {S : Sources} {D : Body V}

theorem properties (m : Registered S D) : D.Traced ∧ D.Graded ∧ Nonempty (Body.Track D) := by
  induction m with
  | initial D _ => exact D.property
  | disk P u => exact (projected _ P u).property
  | mark m R ih => exact ⟨R.traced ih.1,R.graded ih.2.1,⟨R.again⟩⟩
  | join P _ r o m h out ih =>
    exact ⟨P.traced o _ h out.2.1 out.2.2,P.graded o _ h r ih.2.1,⟨P.track o _ h out⟩⟩

end Registered

namespace Sources
variable (S : Sources)

def family (V : View w) (marked : (w,b) ∈ Disk.marked) : Family V where
  included := Registered S
  trace _ h := h.properties.1
  graded _ h := h.properties.2.1
  exactColors := Exhaust.all_eight marked
  double := edge_twice marked

variable {hw : (w,b) ∈ Disk.marked}

theorem includes (V : View w) (hw : (w,b) ∈ Disk.marked) :
    Points.Includes (S.family V hw) b := fun P u => .disk P u

def rail (x : (S.family V hw).Generator) : Body.Track x.val :=
  Classical.choice (Registered.properties (S:=S) x.property).2.2

theorem add (x : (S.family V hw).Generator) :
    (S.family V hw).included (S.rail x).add := Registered.mark x.property _

theorem closed {b c : Bool} {hX : (a.web[j]!,b) ∈ Disk.marked}
    {hY : (a.web[(j+1)%4]!,c) ∈ Disk.marked} (P : Strip a j X Y)
    (allowed : S.allowed P) (r : Ready a j) (src : AtRim X) (dst : AtRim Y) :
    Sewn.Closed P (S.family X hX) (S.family Y hY) where
  glue x := Registered.join P allowed r false x.property _ dst
  reflect y := Registered.join P allowed r true y.property _ src

end Sources
end
end JFlat.Disk.Spherical.Fixed.Ordinary
