/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialBoundaryEuler

/-! Normalize the chart by the radius. The planar web is then independent
of the path length. Reflect a second collared realization and attach it
to the first on exactly that diagram. -/
namespace JFlat.Disk.Unbounded.Shell.Boundary
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane xy up atLevel)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space} {r : ℝ}

open Spherical.Fixed.Crush

namespace Camera
variable (L : Camera 1)

def grow (hr : 0 < r) : Camera r where
  a := r*L.a
  b := r*L.b
  δ := r*L.δ
  ha := mul_pos hr L.ha
  hb := mul_pos hr L.hb
  pos := mul_pos hr L.pos
  gap := by linarith only [mul_le_mul_of_nonneg_left L.gap hr.le]

theorem distance (hr : 0 < r) (x : Space) : (L.grow hr).d (r • x) = r * L.d x := by
  simp [d,u,v,grow,← mul_sub,abs_mul,abs_of_pos hr,mul_add]

theorem scaled (hr : 0 < r) (x : Space) : (L.grow hr).map (r • x) = L.map x := by
  have h : size (r • x) = r * size x := by simp [size,abs_mul,abs_of_pos hr,mul_add]
  have c : (L.grow hr).cap (r • x) = r * L.cap x := by
    rw [cap,cap,L.distance hr,mul_max_of_nonneg _ _ hr.le,mul_zero]
    congr 1
    change 2*(r*L.δ) - r*L.d x = _
    ring
  have m : (L.grow hr).D (r • x) = r * L.D x := by
    rw [D,D,c,L.distance hr]
    simp [grow]
    ring
  have n : (L.grow hr).F (r • x) = r * L.F x := by
    rw [F,F,c,h]
    ring
  have a : (L.grow hr).u (r • x) = r * L.u x := by simp [grow,u,mul_sub]
  have b : (L.grow hr).v (r • x) = r * L.v x := by simp [grow,v,mul_sub]
  rw [map,map,m,n,a,b,mul_div_mul_left _ _ hr.ne',mul_div_mul_left _ _ hr.ne',
    mul_div_mul_left _ _ hr.ne']

theorem radius_pos (p : Path) : 0 < radius p := by unfold radius; positivity

def along (p : Path) := L.grow (radius_pos p)

theorem common (R : Sketch) (p : Path) (I : Ink) :
    (L.along p).diagram (rim R p I) = L.diagram (showAt I R) := by
  unfold diagram rim level along
  rw [image_image (L.grow (radius_pos p)).map]
  simp only [L.scaled]

end Camera

def mirror : Space ≃ₜ Space where
  toFun x := atLevel (xy x) (8 - PL.up x)
  invFun x := atLevel (xy x) (8 - PL.up x)
  left_inv := by intro x; simp [xy,PL.up,atLevel]
  right_inv := by intro x; simp [xy,PL.up,atLevel]
  continuous_toFun := by unfold atLevel xy PL.up; fun_prop
  continuous_invFun := by unfold atLevel xy PL.up; fun_prop

def joint (S T : Set Space) := S ∪ mirror '' T

def lid (V : Set Plane) : Set Space := (fun u => atLevel u 4) '' V

theorem mirror_poly (p : PL.Polyhedral S) : PL.Polyhedral (mirror '' S) := by
  have eq : (mirror : Space → Space) = PL.axis 8 (-1) := by
    funext x
    simp [mirror,PL.axis,sub_eq_add_neg]
  rw [eq]
  exact p.axis_image _ _

theorem mirror_euler (p : Covered S) : Sweep.euler (mirror '' S) = Sweep.euler S := by
  have q : Charts mirror S := by
    apply p.mono
    intro A a
    refine ⟨a,?_⟩
    intro x _ y _ t _
    ext <;> simp [mirror,ray,PL.up,xy,atLevel]
    ring
  exact q.invariant p Subset.rfl

structure Joined (S T : Set Space) (V : Set Plane) : Prop where
  first : PL.Polyhedral S
  second : PL.Polyhedral T
  contact : S ∩ mirror '' T = lid V
  band : ∃ B : PL.Band ∅ ∅ (3+1+(3+1)),
    IsClosedEmbedding B.pt ∧ B.toSurface.flat ∧ range B.pt = joint S T ∧
      ∀ z ∈ Icc (3:ℝ) 5, B.toSurface.slice z = V

theorem Joined.euler {V : Set Plane} (H : Joined S T V) :
    Sweep.euler (joint S T) = Sweep.euler S + Sweep.euler T - Sweep.euler (lid V) := by
  rw [joint,(covered H.first).add (covered (mirror_poly H.second)),H.contact,
    mirror_euler (covered H.second)]

private theorem join_bands {V W : Set Plane} (A : PL.Band ∅ V 3) (B : PL.Band ∅ W 3)
    (av : range A.straighten.pt = S) (bw : range B.straighten.pt = T)
    (a : PL.Polyhedral S) (b : PL.Polyhedral T) (e : W = V)
    (t : S ∩ mirror '' T = lid V) : Joined S T V := by
  subst W
  have h : A.straighten.toSurface.flat := by unfold PL.Surface.flat; rwa [av]
  have k : B.straighten.toSurface.flat := by unfold PL.Surface.flat; rwa [bw]
  let D := twice A B
  refine ⟨a,b,t,D,D.toSurface.embedded,PL.Band.stack_flat h (PL.Surface.flip k _),?_,
    fun z hz => join_plane A B hz.1 (by linarith [hz.2])⟩
  rw [joint,← av,← bw]
  ext x
  change xy x ∈ (twice A B).toSurface.slice (PL.up x) ↔ _
  rw [Spherical.Fixed.Crush.slice, mem_union, mem_union, mirror.image_eq_preimage_symm]
  have eq : (3:ℝ) + (3+2-PL.up x) = 8-PL.up x := by ring
  rw [eq]
  rfl

theorem attach {s : ℝ} {C : Camera r} {E : Camera s} {V : Set Space}
    (H : C.Fits S T) (K : E.Fits U V) (e : E.diagram V = C.diagram T) :
    Joined (C.collared S) (E.collared U) (C.diagram T) := by
  apply join_bands H.band K.band H.straight K.straight H.poly K.poly e
  ext x
  rw [mem_inter_iff,mirror.image_eq_preimage_symm,mem_preimage]
  constructor
  · rintro ⟨a,b⟩
    have l := (C.positive_height H.inside a).2
    have h : 8 - PL.up x ≤ 4 := (E.positive_height K.inside b).2
    have z : atLevel (xy x) 4 = x := by
      rw [show (4:ℝ) = PL.up x by linarith]
      rfl
    exact ⟨xy x,(H.product (by norm_num) le_rfl).mp (z.symm ▸ a),z⟩
  · rintro ⟨u,m,rfl⟩
    have z : mirror.symm (atLevel u 4) = atLevel u 4 := by
      change atLevel u (8-4) = atLevel u 4
      norm_num
    rw [z,H.product (by norm_num) le_rfl,K.product (by norm_num) le_rfl,e]
    exact ⟨m,m⟩

variable {R : Sketch} {p q : Path} {A B : Tape} {w v : Web} {b d : Bool}
  {L : Camera 1} {I : Ink}

def Clear (L : Camera 1) (R : Sketch) := ∀ x ∈ showAt all R, 2*L.δ ≤ L.d x

theorem Clear.rim (h : Clear L R) (p : Path) :
    ∀ x ∈ Boundary.rim R p all, 2*(L.along p).δ ≤ (L.along p).d x := by
  rintro _ ⟨x,hx,rfl⟩
  rw [Camera.along,L.distance (Camera.radius_pos p)]
  change 2*(radius p*L.δ) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (h x hx) (Camera.radius_pos p).le]

theorem Clear.ready (h : Clear L R) (D : Realization w b p R A) :
    (L.along p).Fits (region A all) (Boundary.rim R p all) :=
  prepare D (h.rim p) D.layers.full D.layers.outer

theorem Clear.glue (h : Clear L R) (D : Realization w b p R A) (E : Realization v d q R B) :
    Joined ((L.along p).collared (region A all)) ((L.along q).collared (region B all))
      (L.diagram (showAt all R)) := by
  rw [← L.common R p]
  exact attach (h.ready D) (h.ready E) (by rw [L.common,L.common])

theorem double (D : Realization w b p R A) (E : Realization v d q R B) :
    ∃ L : Camera 1, Clear L R ∧
      Joined ((L.along p).collared (region A all)) ((L.along q).collared (region B all))
        (L.diagram (showAt all R)) := by
  obtain ⟨L,h⟩ := avoid zero_lt_one (D.wires.part all).1
  exact ⟨L,h,Clear.glue h D E⟩

theorem Clear.sections (h : Clear L R) (D : Realization w b p R A) (E : Realization v d q R B)
    {c : Paint} {k : ℕ} (t : Exhaust.Tait w (hue c)) (u : Exhaust.Tait v (hue c))
    (a : Passes p (hue c)) (b' : Passes q (hue c)) (hk : k < 3) :
    let X := (L.along p).collared (sectionSet A c k)
    let Y := (L.along q).collared (sectionSet B c k)
    let V := L.diagram (showAt (retain c k) R)
    Joined X Y V ∧
      Sweep.euler (joint X Y) = Disk.euler p c k + Disk.euler q c k - Sweep.euler (lid V) := by
  obtain ⟨m,x⟩ := section_count D (h.ready D) t a hk
  obtain ⟨n,y⟩ := section_count E (h.ready E) u b' hk
  have r := attach m n (by rw [L.common,L.common])
  rw [L.common] at r
  exact ⟨r,by rw [r.euler,read x,read y]⟩

theorem Clear.lid_count (h : Clear L R) (d : Curves R) (I : Ink) :
    Sweep.euler (lid (L.diagram (showAt I R))) = Sweep.euler (showAt I R) := by
  let g := Homeomorph.addRight ((0,0,1) : Space)
  obtain ⟨a,b⟩ := d.part I
  have ss : showAt I R ⊆ solid 1 := fun x hx => (b x hx).le
  have v := L.preserve (covered a.poly) ss
  have t : Charts g (L.map '' showAt I R) := by
    apply v.1.mono
    intro A p
    refine ⟨p,?_⟩
    intro x _ y _ s _
    change ray x y s + (0,0,1) = ray (x+(0,0,1)) (y+(0,0,1)) s
    ext <;> simp [ray]
    ring
  have e : lid (L.diagram (showAt I R)) = g '' (L.map '' showAt I R) := by
    unfold lid Camera.diagram
    rw [image_image]
    apply EqOn.image_eq
    rintro _ ⟨x,hx,rfl⟩
    have k := (L.top (ss hx)).mpr ⟨b x hx,h x (Shell.sub I R hx)⟩
    change atLevel (xy (L.map x)) 4 = L.map x + (0,0,1)
    unfold PL.up at k
    ext <;> simp [atLevel,xy,k]
    norm_num
  exact e.symm ▸ (t.invariant v.1 Subset.rfl).trans v.2

theorem Clear.paired_count (h : Clear L R) (D : Realization w b p R A)
    (E : Realization v d q R B) {c : Paint} {k : ℕ}
    (t : Exhaust.Tait w (hue c)) (u : Exhaust.Tait v (hue c))
    (a : Passes p (hue c)) (b' : Passes q (hue c)) (hk : k < 3) :
    Measure 3 (char (joint ((L.along p).collared (sectionSet A c k))
      ((L.along q).collared (sectionSet B c k))))
      (Disk.euler p c k + Disk.euler q c k - Sweep.euler (showAt (retain c k) R)) := by
  obtain ⟨g,e⟩ := h.sections D E t u a b' hk
  rw [h.lid_count D.wires] at e
  rw [← e]
  exact (covered (.join g.first (mirror_poly g.second))).count

end
end JFlat.Disk.Unbounded.Shell.Boundary
