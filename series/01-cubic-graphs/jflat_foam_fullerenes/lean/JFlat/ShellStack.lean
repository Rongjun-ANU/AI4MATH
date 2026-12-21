/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellGeometry
import JFlat.GlobalPL

/-! Assembly at an exact cut. The old history meets a horizontal
panel precisely on its exposed trace. The new collar meets that
union just at its lower rim. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {a b r t : ℝ} {x y : Space}

structure Sheet (a : ℝ) (U T : Set Space) where
  pos : 0 < a
  poly : PL.Polyhedral U
  range : ∀ x ∈ U, 0 ≤ size x ∧ size x ≤ a
  rim : OnSphere T
  trace : U ∩ {x | size x = a} = level T a

variable {D B : Set Space}

theorem Sheet.exact_cut (p : Sheet a U B) (q : OnSphere D) :
    U ∩ level D a = level (B ∩ D) a := by
  ext z
  constructor
  · rintro ⟨i,⟨x,k,rfl⟩⟩
    have j : a • x ∈ level B a := p.trace ▸
      (show a • x ∈ U ∩ {x | size x = a} from ⟨i,radial (q _ k) p.pos.le⟩)
    obtain ⟨y,l,e⟩ := j
    exact ⟨x,⟨smul_right_injective _ p.pos.ne' e ▸ l,k⟩,rfl⟩
  · rintro ⟨x,⟨m,n⟩,rfl⟩
    have j : a • x ∈ U ∩ {x | size x = a} := by
      rw [p.trace]
      exact ⟨x,m,rfl⟩
    exact ⟨j.1,x,n,rfl⟩

theorem Sheet.panel (p : Sheet a U B) (q : OnSphere D) (g : PL.Polyhedral D) :
    Sheet a (U ∪ level D a) (B ∪ D) := by
  refine ⟨p.pos,.join p.poly (flat_level g a),?_,p.rim.union q,?_⟩
  · rintro x (m|⟨x,i,rfl⟩)
    · exact p.range _ m
    · rw [radial (q x i) p.pos.le]
      exact ⟨p.pos.le,le_rfl⟩
  · rw [union_inter_distrib_right,p.trace,inter_eq_self_of_subset_left
      (show level D a ⊆ {x | size x = a} from by
        rintro _ ⟨x,k,rfl⟩
        exact radial (q _ k) p.pos.le)]
    exact (image_union _ _ _).symm

theorem Sheet.touch (p : Sheet a U B) (q : OnSphere T) (i : T ⊆ B) :
    U ∩ sweep T a (a+1) = level T a := by
  have e := p.exact_cut q
  rw [inter_eq_self_of_subset_right i] at e
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨h,⟨x,k,r,⟨l,_⟩,rfl⟩⟩
    have m := (p.range _ h).2
    rw [radial (q _ k) (p.pos.le.trans l)] at m
    exact ⟨x,k,by rw [l.antisymm m]⟩
  · intro x m
    have g : x ∈ U ∩ level T a := by rwa [e]
    exact ⟨g.1,lower (by linarith) m⟩

theorem Sheet.collar (p : Sheet a U B) (q : OnSphere T) (g : Wires T) :
    Sheet (a+1) (U ∪ sweep T a (a+1)) T := by
  refine ⟨by linarith [p.pos],.join p.poly (wall g p.pos),?_,q,?_⟩
  · rintro x (m|n)
    · exact ⟨(p.range _ m).1,by linarith [(p.range _ m).2]⟩
    · have z := bounds q p.pos n
      exact ⟨p.pos.le.trans z.1,z.2⟩
  · ext x
    constructor
    · rintro ⟨m|⟨y,k,r,l,rfl⟩,e⟩
      · change size x = a+1 at e
        linarith [(p.range _ m).2]
      · change size (r • y) = a+1 at e
        rw [radial (q _ k) (p.pos.le.trans l.1)] at e
        exact ⟨y,k,by rw [e]⟩
    · rintro ⟨y,k,rfl⟩
      exact ⟨.inr (upper (by linarith) ⟨y,k,rfl⟩),radial (q _ k) (by linarith [p.pos])⟩

def attach (a : ℝ) (U D T : Set Space) :=
  (U ∪ level D a) ∪ sweep T a (a+1)

theorem Sheet.attach (p : Sheet a U B) (q : OnSphere D) (g : PL.Polyhedral D)
    (r : OnSphere T) (t : Wires T) :
    Sheet (a+1) (Shell.attach a U D T) T :=
  (p.panel q g).collar r t

theorem Sheet.change (p : Sheet a U B) (q : OnSphere D) (g : PL.Polyhedral D)
    (r : OnSphere T) (t : Wires T) (i : T ⊆ B ∪ D) (w : Covered B) :
    Sweep.euler (Shell.attach a U D T) =
      Sweep.euler U + (Sweep.euler D - Sweep.euler (B ∩ D)) := by
  have j := p.panel q g
  have u := scale_value p.pos (covered g) q
  have o := scale_value p.pos (w.inter (covered g)) (p.rim.mono inter_subset_left)
  have f := value p.pos (show a ≤ a+1 by linarith) (covered t.poly) r
  have l := scale_value p.pos (covered t.poly) r
  rw [Shell.attach,(covered j.poly).add f.1,j.touch r i,l.2,f.2,
      (covered p.poly).add u.1,p.exact_cut q,u.2,o.2]
  ring

end
end JFlat.Disk.Unbounded.Shell

/-! Cap the terminal trace at the center. The fan consists of closed
triangles with a common tip, including for a nonconvex rim. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {a b r t : ℝ} {x y : Space}

open Spherical.Fixed.Tri (page bary)

def cone (S : Set Space) := sweep S 0 1

theorem triangle (x y : Space) : cone (Between x y) = page 0 x y := by
  ext z
  constructor
  · rintro ⟨_,⟨r,⟨i,j⟩,rfl⟩,t,⟨l,m⟩,rfl⟩
    exact ⟨1-t,t*(1-r),t*r,sub_nonneg.mpr m,mul_nonneg l (sub_nonneg.mpr j),
      mul_nonneg l i,by ring,by simp [bary,ray,smul_add,smul_smul]⟩
  · rintro ⟨r,s,t,i,j,k,m,rfl⟩
    rcases (add_nonneg j k).eq_or_lt with e|e
    · refine ⟨_,⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩,0,⟨le_rfl,zero_le_one⟩,?_⟩
      simp [bary,show s=0 by linarith,show t=0 by linarith]
    · have p : t/(s+t) ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg k e.le,(div_le_iff₀ e).mpr (by linarith)⟩
      refine ⟨_,⟨_,p,rfl⟩,s+t,⟨e.le,by linarith⟩,?_⟩
      have u : (s+t)*(t/(s+t)) = t := mul_div_cancel₀ _ e.ne'
      have v : (s+t)*(1-t/(s+t)) = s := by rw [mul_sub,mul_one,u]; ring
      simp only [ray,smul_add,smul_smul,u,v,bary,smul_zero,zero_add]

theorem pointed {T : Set Space} (h : Pieces (fun A => Block A ∧ 0 ∈ A) S)
    (t : Block T) (j : (0 : Space) ∈ T) :
    Covered (S ∩ T) ∧ (S.Nonempty → Sweep.euler (S ∩ T) = 1) := by
  induction h generalizing T with
  | nil => rw [empty_inter]; exact ⟨.nil,by simp⟩
  | @cons A B d _ ih =>
    have l := d.1.inter t
    have u : (0 : Space) ∈ A ∩ T := ⟨d.2,j⟩
    have f := ih t j
    have g := ih l u
    have o := Sweep.read (solid l.1 l.2 ⟨_,u⟩)
    rw [union_inter_distrib_right]
    have a : Covered (A ∩ T) := Pieces.single l
    refine ⟨a.join f.1,fun _ => ?_⟩
    rcases B.eq_empty_or_nonempty with rfl|e
    · simpa using o
    rw [a.add f.1,o,f.2 e,show (A ∩ T) ∩ (B ∩ T) = B ∩ (A ∩ T)
      by ext; simp; tauto,g.2 e]
    decide

theorem fan (p : Wires S) :
    PL.Polyhedral (cone S) ∧ Pieces (fun A => Block A ∧ 0 ∈ A) (cone S) := by
  induction p with
  | nil => rw [cone,void]; exact ⟨.empty,.nil⟩
  | @cons A B r _ ih =>
    obtain ⟨x,y,rfl⟩ := r
    have eq : cone (Between x y ∪ B) = page 0 x y ∪ cone B := by
      rw [← triangle]; exact unite _ _ _ _
    rw [eq]
    refine ⟨.join (Spherical.Fixed.Tri.flat ..) ih.1,.cons ⟨?_,Spherical.Fixed.Tri.left⟩ ih.2⟩
    rw [Spherical.Fixed.Tri.as_face]
    exact page_block _ _ _ _

theorem cap_value (p : Wires S) (ne : S.Nonempty) : Sweep.euler (cone S) = 1 := by
  have aux {T : Set Space} (d : Pieces (fun A => Block A ∧ 0 ∈ A) T) (e : T.Nonempty) :
      Sweep.euler T = 1 := by
    induction d with
    | nil => exact (not_nonempty_empty e).elim
    | @cons A B g h ih =>
      have a : Covered A := Pieces.single g.1
      have b : Covered B := h.mono (fun _ x => x.1)
      have m := Sweep.read (solid g.1.1 g.1.2 ⟨0,g.2⟩)
      rcases B.eq_empty_or_nonempty with rfl|k
      · simpa using m
      rw [a.add b,m,inter_comm,(pointed h g.1 g.2).2 k]
      rw [ih k]; decide
  obtain ⟨x,m⟩ := ne
  exact aux (fan p).2 ⟨_,x,m,1,⟨zero_le_one,le_rfl⟩,rfl⟩

theorem seed (p : Wires S) (q : OnSphere S) : Sheet 1 (cone S) S := by
  refine ⟨zero_lt_one,(fan p).1,?_,q,?_⟩
  · rintro _ ⟨x,i,t,m,rfl⟩
    rw [radial (q x i) m.1]
    exact m
  ext z
  constructor
  · rintro ⟨⟨x,i,t,m,rfl⟩,e⟩
    change size (t • x) = 1 at e
    rw [radial (q x i) m.1] at e
    exact ⟨x,i,by rw [e]⟩
  · rintro ⟨x,i,rfl⟩
    exact ⟨⟨x,i,1,⟨zero_le_one,le_rfl⟩,rfl⟩,radial (q x i) zero_le_one⟩

end
end JFlat.Disk.Unbounded.Shell

/-! A list of cuts is ordered from the given boundary inwards.
The domain consists of the actual pieces on the sphere with a radius,
including both copies of each common rim as one subset. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {a b r t : ℝ} {x y : Space}

structure Beam where
  outer : Set Space
  inner : Set Space
  panel : Set Space

namespace Beam
variable {A : Beam}

structure Valid (A : Beam) : Prop where
  wires : Wires A.outer
  top : OnSphere A.outer
  face : PL.Polyhedral A.panel
  sphere : OnSphere A.panel
  attach : A.outer ⊆ A.inner ∪ A.panel

def gain (A : Beam) := Sweep.euler A.panel - Sweep.euler (A.inner ∩ A.panel)

def boundary (C : Set Space) : List Beam → Set Space
  | [] => C
  | A :: _ => A.outer

def height (L : List Beam) := (L.length : ℝ) + 1

theorem height_cons (A : Beam) (L : List Beam) : height (A :: L) = height L + 1 := by
  simp [height]

theorem height_pos (L : List Beam) : 0 < height L := by unfold height; positivity

def body (C : Set Space) : List Beam → Set Space
  | [] => cone C
  | A :: L => Shell.attach (height L) (body C L) A.panel A.outer

inductive Fit (C : Set Space) : List Beam → Prop
  | empty : Wires C → OnSphere C → Fit C []
  | add {A : Beam} {L : List Beam} : A.Valid → A.inner = boundary C L → Fit C L → Fit C (A :: L)

variable {C : Set Space} {L : List Beam}

theorem Fit.result (p : Fit C L) :
    Sheet (height L) (body C L) (boundary C L) ∧ Wires (boundary C L) ∧
    Sweep.euler (body C L) = Sweep.euler (cone C) + (L.map gain).sum := by
  induction p with
  | empty w t => exact ⟨by simpa [height,body,boundary] using seed w t,w,by simp [body]⟩
  | @add A L v e _ ih =>
    rw [height_cons,body,boundary]
    refine ⟨ih.1.attach v.sphere v.face v.top v.wires,v.wires,?_⟩
    rw [ih.1.change v.sphere v.face v.top v.wires (e ▸ v.attach) (covered ih.2.1.poly),
      ih.2.2,List.map_cons,List.sum_cons,gain,e]
    ring

def domain (C : Set Space) : List Beam → Set (Space × ℝ)
  | [] => C ×ˢ Icc 0 1
  | A :: L => (domain C L ∪ (A.panel ×ˢ {height L})) ∪ (A.outer ×ˢ Icc (height L) (height L+1))

def place (v : Space × ℝ) := v.2 • v.1

theorem Fit.coordinates (p : Fit C L) {v : Space × ℝ} (m : v ∈ domain C L) :
    size v.1 = 1 ∧ 0 ≤ v.2 := by
  induction p with
  | empty w t => exact ⟨t _ m.1,m.2.1⟩
  | @add A L d _ _ ih =>
    rcases m with (i|⟨h,l⟩)|⟨h,l⟩
    · exact ih i
    · exact ⟨d.sphere _ h,(show v.2 = height L from l).symm ▸ (height_pos L).le⟩
    · exact ⟨d.top _ h,(height_pos L).le.trans l.1⟩

theorem Fit.compact (p : Fit C L) : IsCompact (domain C L) := by
  induction p with
  | empty w _ => exact (PL.Cone.uniform w.poly 0).1.prod isCompact_Icc
  | add d _ _ ih =>
    exact (ih.union ((PL.Cone.uniform d.face 0).1.prod isCompact_singleton)).union
      ((PL.Cone.uniform d.wires.poly 0).1.prod isCompact_Icc)

theorem image (C : Set Space) (L : List Beam) : place '' domain C L = body C L := by
  have q (S : Set Space) (a b : ℝ) : place '' (S ×ˢ Icc a b) = sweep S a b := by
    ext z
    constructor
    · rintro ⟨⟨x,t⟩,⟨i,j⟩,rfl⟩
      exact ⟨x,i,t,j,rfl⟩
    · rintro ⟨x,i,t,j,rfl⟩
      exact ⟨(x,t),⟨i,j⟩,rfl⟩
  induction L with
  | nil => exact q _ _ _
  | cons A L ih =>
    rw [domain,image_union,image_union,ih,← Icc_self,q,at_level,q,body,Shell.attach]

def tip (x y : domain C L) := x = y ∨ (x.val.2 = 0 ∧ y.val.2 = 0)

theorem Fit.contact (p : Fit C L) (x y : domain C L) : place x.val = place y.val ↔ tip x y := by
  have i := p.coordinates x.property
  have j := p.coordinates y.property
  constructor
  · intro h
    have a : x.val.2 = y.val.2 := (radial i.1 i.2).symm.trans
      ((congrArg size h).trans (radial j.1 j.2))
    rcases i.2.eq_or_lt with k|k
    · exact .inr ⟨k.symm,a.symm.trans k.symm⟩
    obtain ⟨u,v⟩ := (Shell.contact i.1 j.1 k (k.trans_eq a)).mp h
    exact .inl (Subtype.ext (Prod.ext v u))
  · rintro (rfl|⟨m,n⟩)
    · rfl
    · simp [place,m,n]

def Fit.surface (p : Fit C L) : PL.Surface :=
  letI : CompactSpace (domain C L) := isCompact_iff_compactSpace.mp p.compact
  let f := fun x : domain C L => place x.val
  have h : Continuous f := by unfold f place; fun_prop
  { Dom := Quot (@tip C L)
    pt := PL.sew f p.contact
    cont := (PL.closed_sew h p.contact).continuous
    inj := (PL.sew f p.contact).injective }

theorem Fit.realization (p : Fit C L) :
    IsClosedEmbedding p.surface.pt ∧ p.surface.flat ∧ range p.surface.pt = body C L ∧
    body C L ∩ {x | size x = height L} = level (boundary C L) (height L) ∧
    Sweep.euler (body C L) = Sweep.euler (cone C) + (L.map gain).sum := by
  have h : range p.surface.pt = body C L := by
    rw [← image]
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      change Quot (@tip C L) at x
      induction x using Quot.inductionOn with
      | _ x => exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,m,rfl⟩
      exact ⟨Quot.mk _ ⟨x,m⟩,rfl⟩
  exact ⟨p.surface.embedded,by rw [PL.Surface.flat,h]; exact p.result.1.poly,
    h,p.result.1.trace,p.result.2.2⟩

end Beam
end
end JFlat.Disk.Unbounded.Shell
