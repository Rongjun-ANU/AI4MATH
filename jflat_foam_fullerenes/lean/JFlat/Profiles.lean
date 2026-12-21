/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Homogeneous
import JFlat.Realization

namespace JFlat.Disk
noncomputable section

variable {D : Diagram} {t : Frame} {lift : Bool}

def HasProfile (geo : Geometric D t lift) (d : Profile) : Prop :=
  DegreesAt geo.x D.d.induced D.a.induced d.x ∧
  DegreesAt geo.y D.a.induced D.b.induced d.y ∧
  DegreesAt geo.z D.b.induced D.c.induced d.z ∧
  DegreesAt geo.w D.c.induced D.d.induced d.w

/-- Use one and the same family for the evaluation, gluing, and cycle
certificates. The representative of each class is an ordinary cycle. -/
theorem profile_of_data {web : Web} {m : ℕ} {n r h : Quad} {s : Square} {d : Profile}
    (geo : Geometric D t lift) (cap : D.Capacity n)
    (src : t.source web m n lift = true) (ok : t.valid n s = true)
    (sol : Realizes s n) (chain : Chain s n r h)
    (fits : d.fits h) (cert : t.witnesses n s d = true) : HasProfile geo d := by
  simp only [Frame.source,Bool.and_eq_true] at src
  obtain ⟨⟨⟨⟨_,ax⟩,ay⟩,az⟩,aw⟩ := src
  obtain ⟨x,vx,ux⟩ := construct geo.a geo.collars ax
  obtain ⟨y,vy,uy⟩ := construct geo.b geo.collars ay
  obtain ⟨z,vz,uz⟩ := construct geo.c geo.collars az
  obtain ⟨w,vw,uw⟩ := construct geo.d geo.collars aw
  simp only [Frame.valid,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨gx,gy⟩,gz⟩,gw⟩,pa⟩,pb⟩,pc⟩,pd⟩ := ok
  obtain ⟨⟨ry,ey⟩,⟨rz,ez⟩,⟨rw',ew⟩,⟨rx,ex⟩⟩ := sol
  obtain ⟨cx,cy,cz,cw⟩ := cap
  have X := block_read geo.x vx vx gx
  have Y := block_read geo.y vy vy gy
  have Z := block_read geo.z vz vz gz
  have W := block_read geo.w vw vw gw
  have ix := (D.L0.saturation cx X rx).1
  have iy := (D.L1.saturation cy Y ry).1
  have iz := (D.K0.saturation cz Z rz).1
  have iw := (D.K1.saturation cw W rw').1
  have A := D.a.recover (s:=x) cy Y ry
    (block_read geo.y (x:=fun i => D.a.onFree (x i)) ux vy pa) ey
  have B := D.b.recover (s:=y) cz Z rz
    (block_read geo.z (x:=fun i => D.b.onFree (y i)) uy vz pb) ez
  have C := D.c.recover (s:=z) cw W rw'
    (block_read geo.w (x:=fun i => D.c.onFree (z i)) uz vw pc) ew
  have E := D.d.recover (s:=w) cx X rx
    (block_read geo.x (x:=fun i => D.d.onFree (w i)) uw vx pd) ex
  simp only [Frame.witnesses,Bool.and_eq_true] at cert
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := cert
  exact ⟨graded_corner iw ix iy vx E A chain.1 fits.1 a,
    graded_corner ix iy iz vy A B chain.2.1 fits.2.1 b,
    graded_corner iy iz iw vz B C chain.2.2.1 fits.2.2.1 c,
    graded_corner iz iw ix vw C E chain.2.2.2 fits.2.2.2 e⟩

theorem c30_degrees (trace : cFrame = some t) (geo : Geometric D t false)
    (red : Reductions D cDims) : HasProfile geo cProfile := by
  obtain ⟨s,e,h⟩ := c30_certificate
  have v := (Bool.and_eq_true_iff.mp four_replay).1
  have w := (Bool.and_eq_true_iff.mp cycles_replay).1
  rw [trace,e] at v w
  obtain ⟨src,ok⟩ := Bool.and_eq_true_iff.mp v
  exact profile_of_data geo red.capacity src ok h.1 h.2 ⟨rfl,rfl,rfl,rfl⟩ w

theorem w4_degrees {r u : Frame} (trace : wFrames = some (r,t,u))
    (targets : Reduced D.L1 168 ∧ Reduced D.K0 72 ∧ Reduced D.K1 84) :
    (Generated D.L0 r → ∀ geo : Geometric D t false, HasProfile geo wProfile) ∧
    (Reduced D.L0 180 → ∀ geo : Geometric D u true, HasProfile geo emptyProfile) := by
  obtain ⟨z,e,h⟩ := w4_certificate
  have v := (Bool.and_eq_true_iff.mp four_replay).2
  have w := (Bool.and_eq_true_iff.mp cycles_replay).2
  rw [trace,e] at v w
  simp only [wPass,Bool.and_eq_true] at v
  obtain ⟨⟨⟨⟨_,s⟩,b⟩,y⟩,c⟩ := v
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp w
  constructor
  · intro gen geo
    have a := D.L0.pullback_bound (raw_pullback trace e gen)
    rw [h.reducedGram] at a
    have cap : D.Capacity wSmall := ⟨a,reduced_bound targets.1,
      reduced_bound targets.2.1,reduced_bound targets.2.2⟩
    exact profile_of_data geo cap s b h.pairedForm h.paired ⟨rfl,rfl,rfl,rfl⟩ p
  · intro red geo
    have all : Reductions D wDims := ⟨red,targets.1,targets.2.1,targets.2.2⟩
    exact profile_of_data geo all.capacity y c h.liftOneForm h.liftOne ⟨rfl,rfl,rfl,rfl⟩ q

end
end JFlat.Disk
