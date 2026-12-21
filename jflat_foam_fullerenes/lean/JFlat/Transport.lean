/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Boundary
import JFlat.Chain

namespace JFlat
noncomputable section
open Module

section
variable {X Y Z : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z]

/-- The ordinary homology quotient, with no choice of coordinates. -/
def quotientDim (f : X →ₗ[F] Y) (g : Y →ₗ[F] Z) : ℕ :=
  finrank F (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype)

theorem quotient_formula [FiniteDimensional F Y] {f : X →ₗ[F] Y} {g : Y →ₗ[F] Z}
    (h : g.comp f = 0) :
    quotientDim f g = finrank F Y - finrank F (LinearMap.range f) - finrank F (LinearMap.range g) := by
  have sub := LinearMap.range_le_ker_iff.mpr h
  have r := ((LinearMap.range f).comap
    (LinearMap.ker g).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe sub).finrank_eq] at r
  have s := g.finrank_range_add_finrank_ker
  unfold quotientDim
  omega

theorem transported_rank {U V : Type} [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V]
    {s : U →ₗ[F] X} {t : V →ₗ[F] Y}
    {M : U →ₗ[F] V} {f : X →ₗ[F] Y} (hs : Function.Surjective s)
    (ht : Function.Bijective t) (h : f.comp s = t.comp M) :
    finrank F (LinearMap.range f) = finrank F (LinearMap.range M) := by
  have e : LinearMap.range f = (LinearMap.range M).map t := by
    rw [← LinearMap.range_comp, ← h, LinearMap.range_comp, LinearMap.range_eq_top.mpr hs,
      Submodule.map_top]
  rw [e]
  exact (LinearEquiv.ofBijective t ht).finrank_map_eq _

def StateCorner (f : X →ₗ[F] Y) (g : Y →ₗ[F] Z) (n r s h : ℕ) : Prop :=
  finrank F Y = n ∧ finrank F (LinearMap.range f) = r ∧
  finrank F (LinearMap.range g) = s ∧ g.comp f = 0 ∧ quotientDim f g = h

theorem transport_corner {a b c r s h : ℕ} {m n : Bits}
    {u : Vec a →ₗ[F] X} {v : Vec b →ₗ[F] Y} {w : Vec c →ₗ[F] Z}
    {f : X →ₗ[F] Y} {g : Y →ₗ[F] Z}
    (hu : Function.Bijective u) (hv : Function.Bijective v) (hw : Function.Bijective w)
    (l : f.comp u = v.comp (decode b a m).mulVecLin)
    (k : g.comp v = w.comp (decode c b n).mulVecLin)
    (cert : Corner a b c r s h m n) : StateCorner f g b r s h := by
  let e := LinearEquiv.ofBijective v hv
  let _ : FiniteDimensional F Y := Module.Finite.equiv e
  have dim : finrank F Y = b := e.finrank_eq.symm.trans
    ((finrank_pi F).trans (Fintype.card_fin b))
  obtain ⟨ra,rb,mul,hd⟩ := cert
  have rf := (transported_rank hu.2 hv l).trans ra
  have rg := (transported_rank hv.2 hw k).trans rb
  have z : g.comp f = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := hu.2 x
    change g (f (u y)) = 0
    rw [show f (u y) = v ((decode b a m).mulVecLin y) from LinearMap.congr_fun l y]
    change (g.comp v) _ = 0
    rw [k, LinearMap.comp_apply]
    change w (((decode c b n).mulVecLin.comp (decode b a m).mulVecLin) y) = 0
    rw [← Matrix.mulVecLin_mul, mul,
      Matrix.mulVecLin_zero, LinearMap.zero_apply, map_zero]
  refine ⟨dim,rf,rg,z,?_⟩
  rw [quotient_formula z,dim,rf,rg]
  rw [homDim_eq _ _ mul,ra,rb] at hd
  exact hd
end

/-- Four sets of half-foams and the actual gluing and reflection operations. -/
structure Diagram where
  L0 : Boundary
  L1 : Boundary
  K0 : Boundary
  K1 : Boundary
  a : Saddle L0 L1
  b : Saddle L1 K0
  c : Saddle K0 K1
  d : Saddle K1 L0

namespace Diagram
variable (D : Diagram)

def Capacity (n : Quad) : Prop :=
  D.L0.Bound n.a ∧ D.L1.Bound n.b ∧ D.K0.Bound n.c ∧ D.K1.Bound n.d

/-- Only closed evaluations, no hypotheses on dimensions, basis status,
induced ranks, compositions or homology. -/
def Evidence (s : Square) (n : Quad) : Prop :=
  ∃ (x : Fin n.a → D.L0.Free) (y : Fin n.b → D.L1.Free)
    (z : Fin n.c → D.K0.Free) (w : Fin n.d → D.K1.Free),
    D.L0.Gram x (decode n.a n.a s.g[0]!) ∧ D.L1.Gram y (decode n.b n.b s.g[1]!) ∧
    D.K0.Gram z (decode n.c n.c s.g[2]!) ∧ D.K1.Gram w (decode n.d n.d s.g[3]!) ∧
    D.a.Images x y (decode n.b n.a s.p[0]!) ∧ D.b.Images y z (decode n.c n.b s.p[1]!) ∧
    D.c.Images z w (decode n.d n.c s.p[2]!) ∧ D.d.Images w x (decode n.a n.d s.p[3]!)

def Ordinary (n r h : Quad) : Prop :=
  StateCorner D.d.induced D.a.induced n.a r.d r.a h.a ∧
  StateCorner D.a.induced D.b.induced n.b r.a r.b h.b ∧
  StateCorner D.b.induced D.c.induced n.c r.b r.c h.c ∧
  StateCorner D.c.induced D.d.induced n.d r.c r.d h.d

theorem descend_chain {n r h : Quad} {s : Square}
    (caps : D.Capacity n) (data : D.Evidence s n) (sol : Realizes s n)
    (cert : Chain s n r h) : D.Ordinary n r h := by
  obtain ⟨u,v,t,q⟩ := caps
  obtain ⟨x,y,z,w,gx,gy,gz,gw,pa,pb,pc,pd⟩ := data
  obtain ⟨⟨ry,ey⟩,⟨rz,ez⟩,⟨rw',ew⟩,⟨rx,ex⟩⟩ := sol
  have ix := (D.L0.saturation u gx rx).1
  have iy := (D.L1.saturation v gy ry).1
  have iz := (D.K0.saturation t gz rz).1
  have iw := (D.K1.saturation q gw rw').1
  have A := D.a.recover v gy ry pa ey
  have B := D.b.recover t gz rz pb ez
  have C := D.c.recover q gw rw' pc ew
  have E := D.d.recover u gx rx pd ex
  exact ⟨transport_corner iw ix iy E A cert.1, transport_corner ix iy iz A B cert.2.1,
    transport_corner iy iz iw B C cert.2.2.1, transport_corner iz iw ix C E cert.2.2.2⟩

end Diagram
end
end JFlat
