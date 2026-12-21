/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSlabDots

/-! Comparison on representatives from the empty web. The slab relation
uses actual motions of individual dots, allowing arbitrary matching of
the indistinguishable dots. The resulting classes have the same
coordinates as the full-space relative motion classes. -/
namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology Filter
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]

/-- Match the endpoint dots in any order by paths in the interior
regular locus. Each path avoids the entire seam set. -/
def Slides (A B : Representative P W) (f : Space → Space) :=
  ∃ L : List B.regular, L.Perm B.marks ∧
    List.Forall₂ (fun x y => Slide (middle B) (f x.val) y.val) A.marks L

private theorem interior_at {h : Transport A B} (m : RelativeMotion h)
    {x : A.regular} (a : x ∈ A.marks) : h.map x.val ∈ middle B := by
  have s := h.mem.mpr x.2
  have k := support_inside B (B.inside s)
  have n : ¬ Boundary (h.map x.val) := by
    intro l
    have j := m.fixed 1 ⟨zero_le_one,le_rfl⟩ _ l
    rw [m.finish] at j
    rw [h.map.injective j] at l
    exact l.elim (A.middle _ a).1.ne' (A.middle _ a).2.ne
  exact ⟨s,lt_of_le_of_ne k.1 (fun e => n (.inl e.symm)),
    lt_of_le_of_ne k.2 (fun e => n (.inr e))⟩

private theorem pair {h : Transport A B} (m : RelativeMotion h)
    {f : Space → Space} (e : EqOn f h.map A.support)
    {x : A.regular} {y : B.regular} (a : x ∈ A.marks) (b : y ∈ B.marks) :
    Slide (middle B) (f x.val) y.val ↔ h.parts (atom x.2) = atom y.2 := by
  have k := interior_at m a
  rw [e (A.inside x.2),freely k (show y.val ∈ middle B from ⟨y.2,B.middle _ b⟩)]
  have u : h.parts (atom x.2) = atom k.1 := transfer_at h.map.isEmbedding h.regular x.2 k.1
  rw [u]

private theorem matched {h : Transport A B} (m : RelativeMotion h)
    {f : Space → Space} (e : EqOn f h.map A.support)
    {l : List A.regular} {k : List B.regular} (s : l ⊆ A.marks) (t : k ⊆ B.marks) :
    List.Forall₂ (fun x y => Slide (middle B) (f x.val) y.val) l k ↔
    l.map (fun x => h.parts (atom x.property)) = k.map (fun y => atom y.property) := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    cases k with
    | nil => simp
    | cons y k =>
      rw [List.forall₂_cons,List.map_cons,List.map_cons,List.cons.injEq,
        pair m e (s (List.mem_cons_self ..)) (t (List.mem_cons_self ..))]
      exact and_congr_right fun _ => ih
        (fun _ g => s (List.mem_cons_of_mem _ g)) (fun _ g => t (List.mem_cons_of_mem _ g))

theorem slides_iff {h : Transport A B} (m : RelativeMotion h)
    {f : Space → Space} (e : EqOn f h.map A.support) :
    Slides A B f ↔ h.marked := by
  constructor
  · rintro ⟨l,p,d⟩
    have k := (matched m e (List.Subset.refl _) p.subset).mp d
    unfold Transport.marked
    rw [k]
    exact p.map _
  · intro d
    have k := congrFun (congrFun (List.eq_map_comp_perm
      (fun y : B.regular => atom y.property)) (A.marks.map fun x => h.parts (atom x.property))) B.marks
    obtain ⟨l,r,p⟩ := (show Relation.Comp
      (fun a b => a = List.map (fun y : B.regular => atom y.property) b)
      List.Perm (A.marks.map fun x => h.parts (atom x.property)) B.marks from Eq.mp k.symm d)
    exact ⟨l,p,(matched m e (List.Subset.refl _) p.subset).mpr r⟩

def equivalent (A B : Representative P W) := ∃ D : Motion A B, Slides A B D.finish

theorem compare (A B : Representative P W) : equivalent A B ↔ related A B := by
  constructor
  · rintro ⟨D,u⟩
    have m := D.ambient D.transport rfl
    exact ⟨D.transport,(slides_iff m D.endpoint).mp u,⟨m⟩⟩
  · rintro ⟨h,d,⟨m⟩⟩
    exact ⟨Motion.restrict h m,
      (slides_iff m ((Restrict.finish m).mono (support_inside A))).mpr d⟩

abbrev Classes (P : Prescribed.Diagram) (W : Set Plane) := Quot (@equivalent P W)

def classes : Classes P W ≃ DottedClass P W :=
  Quot.congr (Equiv.refl _) compare

theorem classes_mk (A : Representative P W) :
    classes (Quot.mk equivalent A) = Quot.mk related A := rfl

theorem invariant (D : Motion A B) (q : Slides A B D.finish)
    (w : Web) (c : Paint) (s : Specialization K) : A.value w c s = B.value w c s :=
  D.transport.invariant ((slides_iff (D.ambient D.transport rfl) D.endpoint).mp q) w c s

theorem motion (D : Motion A B) (q : Slides A B D.finish) :
    Quot.mk related A = Quot.mk related B :=
  Quot.sound ((compare A B).mp ⟨D,q⟩)

def value (w : Web) (c : Paint) (s : Specialization K) : Classes P W → K :=
  Quot.lift (fun A => A.value w c s) (by
    rintro A B ⟨D,q⟩
    exact invariant D q w c s)

theorem coordinate_eq (w : Web) (c : Paint) (s : Specialization K) (X : Classes P W) :
    coordinate w c s (classes X) = value w c s X := by
  induction X using Quot.inductionOn
  rfl
end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
