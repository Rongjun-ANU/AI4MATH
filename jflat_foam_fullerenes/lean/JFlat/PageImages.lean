/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.GeometricIntegral

/-! Relevelling sends closed cells to closed cells in coefficient space,
including all edges and vertices. Their spatial images are convex before
the common perspective projection. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount
noncomputable section
open Set Topology Rays Radial
open scoped Classical
variable {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : ℕ}
  {b e : Block} {H : Common w a ts d s n} {V : View w} {x : Coeff}

theorem relevel (k : n ≤ 64) (r : Radial.Ready a b) :
    move false n a '' Radial.Closed a b = Radial.Closed a (shift false n b) := by
  have r' : Radial.Ready a (shift false n b) := by
    obtain ⟨p,u,t,h,q⟩ := r
    exact ⟨by simp [shift]; omega,by simp [shift]; omega,by simp [shift]; omega,h,q⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨_,_,l,t,_⟩ := closed_iff.mp hx
    have p : 0 < radius a x := lt_of_lt_of_le (by exact_mod_cast r.1) l
    have g : 0 < height false n (radius a x) := by
      have v : (n:ℝ) ≤ 64 := by exact_mod_cast k
      simp [height]
      linarith
    refine rescaled r hx rfl g ?_
    simp [within,shift,height,Nat.cast_sub k,l,t]
  · intro hy
    obtain ⟨_,_,l,t,_⟩ := closed_iff.mp hy
    have p : 0 < radius a y := lt_of_lt_of_le (by exact_mod_cast r'.1) l
    let z := back false n (radius a y)
    have hz : height false n z = radius a y := height_back false n _
    have f : within b z := by
      simp [shift,Nat.cast_sub k] at l t
      unfold within z
      simp [back]
      constructor <;> linarith
    have q : 0 < z := lt_of_lt_of_le (by exact_mod_cast r.1) f.1
    refine ⟨_,rescaled r' hy rfl q f,?_⟩
    rw [move,radius_scale,div_mul_cancel₀ _ p.ne',hz,smul_smul,
      div_mul_div_cancel₀ q.ne',div_self p.ne',one_smul]

theorem convex_image (a : Table) (b : Block) :
    Sweep.Block (Rays.collapse a '' Radial.Closed a b) := by
  refine ⟨(compact _ _).image (continuous_collapse a),?_⟩
  rintro _ ⟨x,h,rfl⟩ _ ⟨y,k,rfl⟩ t ⟨l,r⟩
  refine ⟨Radial.mix x y t,?_,?_⟩
  · obtain ⟨px,qx,lx,hx,zx⟩ := closed_iff.mp h
    obtain ⟨py,qy,ly,hy,zy⟩ := closed_iff.mp k
    refine closed_iff.mpr ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr r) (px i))
      (mul_nonneg l (py i)),fun i => weak_mix l r (qx i) (qy i),?_,?_,?_⟩
    · rw [mix_level]
      linarith [weak_mix l r (neg_le_neg lx) (neg_le_neg ly)]
    · rw [mix_level]
      exact weak_mix l r hx hy
    · intro i hi
      simp [Radial.mix,zx i hi,zy i hi]
  · have f (i : ℕ) (j : ℝ) : Radial.mix x y t i * j =
        (1-t) * (x i*j) + t * (y i*j) := by unfold Radial.mix; ring
    simp [Rays.collapse,f,Finset.sum_add_distrib,← Finset.mul_sum,PL.Cone.ray]

def project (_H : Common w a ts d s n) (V : View w) :=
  V.project ∘ locate false n a

def region (H : Common w a ts d s n) (V : View w) (b : Block) :=
  project H V '' {x | Inner a b x}

structure Good (H : Common w a ts d s n) (b : Block) : Prop where
  ready : Radial.Ready a b
  ord : b.keys.Pairwise (· < ·)
  inside : Radial.Closed a b ⊆ Spatial.domain a d

theorem Good.sub (g : Good H b) (ord : e.keys.Pairwise (· < ·)) (ne : e.keys ≠ [])
    (h : e.incl b = true) (m : e.lo ≤ e.hi) : Good H e := by
  obtain ⟨l,t,f⟩ := included.mp h
  obtain ⟨p,_,u,_,q⟩ := g.ready
  exact ⟨⟨by omega,m,by omega,ne,fun i hi => q i (f i hi)⟩,ord,(mono h).trans g.inside⟩

theorem injective (H : Common w a ts d s n) (V : View w) :
    InjOn (project H V) (Spatial.domain a d) :=
  fun x hx y hy e => congrArg Subtype.val
    ((H.belowPlane V).inj (show (H.belowPlane V).pt ⟨x,hx⟩ = (H.belowPlane V).pt ⟨y,hy⟩ from e))

def Law (H : Common w a ts d s n) (V : View w) :=
  ∀ b, Good H b → Value (project H V '' Radial.Closed a b) 1

theorem shape (g : Good H b) :
    Sweep.Block (locate false n a '' Radial.Closed a b) ∧
    (locate false n a '' Radial.Closed a b).Nonempty ∧
    ∀ x ∈ locate false n a '' Radial.Closed a b, 0 < V.gap x := by
  refine ⟨?_,⟨_,_,(central g.ready).1,rfl⟩,?_⟩
  · change Sweep.Block ((Rays.collapse a ∘ move false n a) '' Radial.Closed a b)
    rw [image_comp,relevel H.limit g.ready]
    exact convex_image _ _
  · rintro _ ⟨x,m,rfl⟩
    exact H.gap_pos V ⟨x,g.inside m⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount
