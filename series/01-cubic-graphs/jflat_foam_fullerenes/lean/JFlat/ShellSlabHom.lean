/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSlabUnit

/-! Objects record the planar boundary and its vertices. Morphisms retain
product collars on both sets and can only be stacked at matching ends.
This ambient category also admits non-foam scenes. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z T U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]


namespace Scene
variable {x : Space} {b : Bool} {r : ℝ} {L : Set Plane}

theorem Collar.contract (c : Collar b r S L) (t : T ⊆ slab) (d : r ≤ 1) :
    Collar b (r/4) (joinAt b S T) L := by
  intro x m k
  have a : depth b x < 1/2 := by linarith
  have p := near_depth b ((near b).symm x)
  rw [Homeomorph.apply_symm_apply] at p
  have h := (between b _).mp m
  have q : (near b).symm x ∈ slab := (between b _).mpr ⟨by linarith [h.1],by linarith⟩
  have n : x ∉ far b '' T := by
    rintro ⟨y,u,rfl⟩
    rw [far_depth] at a
    linarith [((between b y).mp (t u)).1]
  simp only [joinAt,mem_union,n,or_false]
  have f : x ∈ near b '' S ↔ (near b).symm x ∈ S := by
    constructor
    · rintro ⟨z,v,rfl⟩
      rwa [Homeomorph.symm_apply_apply]
    · exact fun v => ⟨_,v,(near b).apply_symm_apply _⟩
  rw [f,c _ q (by linarith [h.1]),← near_xy b,Homeomorph.apply_symm_apply]

abbrev WebEnd := Set Plane × Set Plane

def EdgeAt (b : Bool) (A : Scene) (P : WebEnd) :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Collar b r A.body P.1 ∧ Collar b r A.seam P.2

def cylinder (P : WebEnd) : Scene :=
  ⟨bandAt P.1,bandAt P.2,[],fun _ m => m.1,fun _ m => m.1,by simp⟩

theorem tube (b : Bool) (P : WebEnd) : EdgeAt b (cylinder P) P :=
  ⟨1,zero_lt_one,le_rfl,fun _ m _ => and_iff_right m,fun _ m _ => and_iff_right m⟩

variable {F G J L₀ : WebEnd} {a c : Scene}

theorem EdgeAt.bottom (h : EdgeAt false a F) (c : Scene) : EdgeAt false (a.stack c) F := by
  obtain ⟨r,p,d,u,v⟩ := h
  exact ⟨r/4,by linarith,by linarith,u.contract c.inside d,v.contract c.graph d⟩

theorem EdgeAt.top (h : EdgeAt true c G) (a : Scene) : EdgeAt true (a.stack c) G := by
  obtain ⟨r,p,d,u,v⟩ := h
  refine ⟨r/4,by linarith,by linarith,?_,?_⟩
  · change Collar true _ (half 0 '' a.body ∪ half 1 '' c.body) _
    rw [union_comm]
    exact u.contract a.inside d
  · change Collar true _ (half 0 '' a.seam ∪ half 1 '' c.seam) _
    rw [union_comm]
    exact v.contract a.graph d

theorem room (b : Bool) (a : Scene) (p : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ d ≤ r ∧ ∀ x ∈ a.dots, d ≤ depth b x := by
  have all (x) (h : x ∈ a.dots) : 0 < depth b x := by
    have e : 0 < PL.up x ∧ PL.up x < 1 := (a.valid _ h).2
    cases b <;> simp [depth,e]
  generalize a.dots = l at all ⊢
  induction l with
  | nil => exact ⟨_,p,le_rfl,by simp⟩
  | cons x l ih =>
    obtain ⟨d,i,t,g⟩ := ih (fun _ m => all _ (List.mem_cons_of_mem _ m))
    refine ⟨min d (depth b x),lt_min i (all _ (List.mem_cons_self ..)),(min_le_left _ _).trans t,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (g _ m)

theorem EdgeAt.unit (h : EdgeAt b a F) :
    Related a (if b then a.stack (cylinder F) else (cylinder F).stack a) := by
  obtain ⟨r,p,t,g,k⟩ := h
  obtain ⟨d,m,l,q⟩ := room b a p
  have u : Collar b d a.body F.1 := fun _ i e => g _ i (e.trans l)
  have v : Collar b d a.seam F.2 := fun _ i e => k _ i (e.trans l)
  have y := u.unit a.inside m (l.trans t)
  have z := v.unit a.graph m (l.trans t)
  have j : a.dots.map ((grow b m (l.trans t)).motion.lift 1) = a.dots.map (far b) :=
    List.map_congr_left fun x i => grow_at m (l.trans t) (a.dot_slab x i) (q x i)
  apply exact_move (grow b m (l.trans t)).motion
  · rw [y]
    cases b
    · rfl
    · rw [joinAt,union_comm]; rfl
  · rw [z]
    cases b
    · rfl
    · rw [joinAt,union_comm]; rfl
  · rw [j]
    cases b <;> simp [stack,cylinder,far,near]

def Hom (F G : WebEnd) := {X : Classes // ∃ a, EdgeAt false a F ∧ EdgeAt true a G ∧
  Quot.mk Related a = X}

def ident (F : WebEnd) : Hom F F :=
  ⟨_,cylinder F,tube _ _,tube _ _,rfl⟩

def thenMap (f : Hom F G) (g : Hom G J) : Hom F J :=
  ⟨compose f.val g.val,by
    obtain ⟨a,p,_,h⟩ := f.property
    obtain ⟨c,_,q,k⟩ := g.property
    exact ⟨_,p.bottom c,q.top a,by rw [← h,← k,compose_mk]⟩⟩

theorem left_id (f : Hom F G) : thenMap (ident F) f = f := by
  apply Subtype.ext
  change compose (Quot.mk Related (cylinder F)) f.val = f.val
  obtain ⟨a,h,_,e⟩ := f.property
  rw [← e]
  exact (Quot.sound h.unit).symm

theorem right_id (f : Hom F G) : thenMap f (ident G) = f := by
  apply Subtype.ext
  change compose f.val (Quot.mk Related (cylinder G)) = f.val
  obtain ⟨a,_,h,e⟩ := f.property
  rw [← e]
  exact (Quot.sound h.unit).symm

theorem then_assoc (f : Hom F G) (g : Hom G J) (h : Hom J L₀) :
    thenMap (thenMap f g) h = thenMap f (thenMap g h) :=
  Subtype.ext (assoc f.val g.val h.val)

end Scene

def emptyEnd : Scene.WebEnd := (∅,∅)
def webEnd (P : Prescribed.Diagram) (W : Set Plane) : Scene.WebEnd :=
  (Prescribed.view P all,W)

theorem collared (A : Representative P W) :
    Scene.EdgeAt false (scene A) emptyEnd ∧ Scene.EdgeAt true (scene A) (webEnd P W) := by
  obtain ⟨F,G,e⟩ := A.extension
  change (∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ Scene.Collar false d A.support ∅ ∧
    Scene.Collar false d A.seams ∅) ∧
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ Scene.Collar true d A.support (Prescribed.view P all) ∧
    Scene.Collar true d A.seams W
  rw [← e.body,← e.cut]
  have l (x) (m : x ∈ slab) (k : Scene.depth false x ≤ 1/8) : x ∉ F := by
    change PL.up x ≤ 1/8 at k
    exact e.bottom _ ⟨by linarith [show 0 ≤ PL.up x from m.1],by linarith⟩
  have u (x) (m : x ∈ slab) (k : Scene.depth true x ≤ 1/8) :
      PL.up x ∈ Ioo (3/4:ℝ) (5/4) := by
    change 1 - PL.up x ≤ 1/8 at k
    exact ⟨by linarith,by linarith [show PL.up x ≤ 1 from m.2]⟩
  refine ⟨⟨1/8,by norm_num,by norm_num,?_,?_⟩,⟨1/8,by norm_num,by norm_num,?_,?_⟩⟩
  · exact fun x m k => iff_of_false (fun t => l x m k t.1) id
  · exact fun x m k => iff_of_false (fun t => l x m k (e.singular t.1)) id
  · exact fun x m k => (and_iff_left m).trans (e.upper x (u x m k))
  · exact fun x m k => (and_iff_left m).trans (e.ends x (u x m k))

def asArrow : FullClass P W ↪ Scene.Hom emptyEnd (webEnd P W) where
  toFun X := ⟨carrier X,by
    induction X using Quot.inductionOn with
    | _ A => exact ⟨scene A,(collared A).1,(collared A).2,rfl⟩⟩
  inj' := fun _ _ h => carrier_inj (congrArg Subtype.val h)

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
