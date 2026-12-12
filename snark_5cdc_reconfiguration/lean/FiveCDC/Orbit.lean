-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.FlowerGroup
import FiveCDC.Corners

namespace FiveCDC.J
open Graph
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

def edgeMap (t : Fin 20) (e : E) : E :=
  ⟨((0xef3611008519d0652d2d732117ce92b5eb9d62f6ad2728c1ee6b16a4a0e6290620839dde758e7762080a41a0e65a92e6b2307d272bdabace2d7ace92845ed7314b49d0621461103bcdeb388c1ee6b16a4a0e6290620839dde758b5eb3a4af6aeb38ef3611008519d0652d2d732117ce92845ed7314b49d0621461103bcdeb38bdab49cad7ae758e7762080a41a0e65a92e6b2307d2725a928398a418820e7779d62d7ace92845ed732307d272bdabace3bcd8440214674194b4b5cc52d274188518440ef37ace2f6ad2728c1ee6b2117ce92b5eb9d639dd8820290683996a4b9ac290620839dde758b5eb3a4a117b5cc52d274196a4b9ac8c1f49caf6aeb38ef3611008519d0621461103bcdeb38bdab49ca307b9ac5a9283994b4b5cc845f3a4ad7ae758e7762080a41a0e6290683996a4b9ac8c1f49caf6aeb38ef3611039dde758b5eb3a4a117b5cc52d274188518440214674194b4b5cc845f3a4ad7ae758e7762083bcdeb38bdab49ca307b9ac5a928398a418820 : Nat) >>> (5*(30*t.val+e.val))) % 32 % 30, Nat.mod_lt _ (by decide)⟩
def pc (t : Fin 20) (i : Col) : Col :=
  ⟨((0x8d029912260b4444446626191118d022260c6888d031311a2c18844ca063681913213064688 : Nat) >>> (3*(5*t.val+i.val))) % 8 % 5, Nat.mod_lt _ (by decide)⟩
def target (t : Fin 20) : Fin 4 :=
  ⟨((0xd8277227d8 : Nat) >>> (2*t.val)) % 4, Nat.mod_lt _ (by decide)⟩

def Carries (f : Equiv.Perm V) (p : E → E) :=
  ∀ e, ends (p e) = (f (ends e).1, f (ends e).2) ∨
    ends (p e) = (f (ends e).2,f (ends e).1)
theorem lifts (t : Fin 20) : Carries (table.perm t) (edgeMap t) :=
  (show ∀ t e, ends (edgeMap t e) = (aut t (ends e).1,aut t (ends e).2) ∨
     ends (edgeMap t e) = (aut t (ends e).2,aut t (ends e).1) by decide +kernel) t
theorem unique {f} {p q : E → E} (a : Carries f p) (b : Carries f q) : p = q := by
  have u : ∀ i j, ends i = ends j ∨ ends i = (ends j).swap → i = j := by decide +kernel
  funext e
  apply u
  rcases a e with h|h <;> rcases b e with k|k <;> rw [h,k] <;>
    first | exact .inl rfl | exact .inr rfl

def Orbit (X : State (code star)) := ∃ f : Equiv.Perm V, Iso nbr nbr f ∧
  ∃ p : Equiv.Perm E, Carries f p ∧ ∃ σ : Equiv.Perm Col,
    ∀ i e, X.out.val (σ i) (p e) = A 0 i e

theorem action : ∀ t i e, A (target t) (pc t i) (edgeMap t e) = A 0 i e := by decide +kernel
theorem orbit_iff (X : State (code star)) : Orbit X ↔ ∃ s, X = point s := by
  constructor
  · rintro ⟨f,h,p,hp,σ,w⟩
    obtain ⟨t,rfl⟩ := table.all h
    have q := unique hp (lifts t)
    let τ := permOf (pc t) (fun _ _ => (show ∀ t i j, pc t i = pc t j → i = j by decide +kernel) t _ _)
    refine ⟨target t,?_⟩
    have g : Same (A (target t)) X.out.val := by
      refine ⟨σ.symm.trans τ,?_⟩
      intro i
      obtain ⟨j,rfl⟩ := σ.surjective i
      funext e
      obtain ⟨d,rfl⟩ := p.surjective e
      rw [w,Equiv.trans_apply,Equiv.symm_apply_apply]
      exact (action t j d).symm.trans (by rw [q]; rfl)
    exact X.out_eq.symm.trans (state_eq.mpr g.symm)
  · rintro ⟨s,rfl⟩
    obtain ⟨t,rfl⟩ := (show ∀ s, ∃ t, target t = s by decide +kernel) s
    let p := permOf (edgeMap t) (fun _ _ => (show ∀ t i j, edgeMap t i = edgeMap t j → i = j
       by decide +kernel) t _ _)
    let τ := permOf (pc t) (fun _ _ => (show ∀ t i j, pc t i = pc t j → i = j by decide +kernel) t _ _)
    obtain ⟨σ,h⟩ := (state_eq (G := code star)
      (A := (point (target t)).out) (B := ⟨_,good (target t)⟩)).mp (point (target t)).out_eq
    refine ⟨_,table.iso t,p,lifts t,τ.trans σ,fun i e => ?_⟩
    exact (congrFun (h (τ i)) (p e)).symm.trans (action t i e)

theorem orbit_size : ∃ f : Fin 4 ≃ {X // Orbit X}, Function.Bijective f := by
  let f : Fin 4 → {X // Orbit X} := fun s => ⟨point s,(orbit_iff _).mpr ⟨s,rfl⟩⟩
  have b : Function.Bijective f := by
    constructor
    · intro i j h; exact distinct (congrArg Subtype.val h)
    · rintro ⟨x,h⟩
      obtain ⟨s,rfl⟩ := (orbit_iff x).mp h
      exact ⟨s,rfl⟩
  exact ⟨Equiv.ofBijective f b,b⟩
end FiveCDC.J
