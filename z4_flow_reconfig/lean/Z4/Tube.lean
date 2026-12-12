-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Incidence
import Z4.Shaft
import Z4.Components
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Tube
open Cyclic
variable {n : Nat}

def rotate (x : Row) : Row := ⟨x.b,x.c,x.d,x.e,x.a⟩
def spin (t : Rows) : Rows := ⟨fun j => rotate (t.x j),fun j => rotate (t.y j)⟩

theorem rotated {t : Rows} (h : Legal n t) : Legal n (spin t) := by
  have ok {a} (p : OK a) : OK (rotate a) :=
    ⟨p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2,p.1⟩
  have cap {a} (p : Cap a) : Cap (rotate a) := by
    obtain ⟨q,b,c,d,e,f⟩ := p
    exact ⟨ok q,c,d,e,f,b⟩
  have band {a b} (p : Band a b) : Band (rotate a) (rotate b) := by
    obtain ⟨u,w,p,q,r,s,t,z,l,j,m,k⟩ := p
    exact ⟨ok u,ok w,r,s,t,z,l,j,m,k,p,q⟩
  refine ⟨cap h.top,cap h.bot,?_,?_⟩
  · intro j hj
    obtain ⟨a,b,c,d,e⟩ := h.v j hj
    exact ⟨b,c,d,e,a⟩
  · intro j hj
    have p := h.step j hj
    unfold joinRow at *
    split at p
    · next e => rw [ite_eq_left e]; exact band p
    · next e => rw [ite_eq_right e]; exact band p

theorem nearCut {f g : Pos n → Z} (e : cost ZR f g ≤ 0) :
    Close n (read f) (read g) := by
  have pt (v : Pos n) :
      ((point (f v)).l = (point (g v)).l ∧ (point (f v)).r = (point (g v)).r)
       ∨ ((point (f v)).s = true ↔ (point (g v)).s = true) := by
    obtain ⟨p,hp⟩ := (cost_zero ZR).mp (Nat.eq_zero_of_le_zero e) v
    by_cases h : (f v).1 = (g v).1
    · left; simp [point,h]
    · have s : (f v).2 = (g v).2 := Classical.byContradiction fun t =>
        (branched _ _).mpr ⟨h,t⟩ p hp
      right; simp [point,s]
  have one (j : Nat) (s : Bool) : Near (pack (line f j s)) (pack (line g j s)) :=
    ⟨pt (ix n j,s,0),pt (ix n j,s,1),pt (ix n j,s,2),pt (ix n j,s,3),pt (ix n j,s,4)⟩
  exact fun j _ => ⟨one j false,one j true⟩

theorem installed (n : Nat) : Fixed n (read (write n (fill n))) := by
  have a := witness n
  have e := readWrite a.1
  refine ⟨?_,?_,?_⟩
  · rw [(e 0 (by omega)).1]; exact a.2.1
  · rw [(e (n+1) (by omega)).2]; exact a.2.2.1
  · intro j h
    rw [(e j (by omega)).2,(e (j+1) (by omega)).1]
    exact a.2.2.2 j h

theorem trapped (n : Nat) {g : Pos n → Z}
    (p : Path (graph n) ZR 0 (write n (fill n)) g) :
    Fixed n (read g) := by
  exact p.preserve (fun f => Fixed n (read f))
    (fun _ _ h k e m => lock (readLegal h) (readLegal k) m (nearCut e)) (installed n)

theorem tube (n : Nat) : ¬ Connected (graph n) ZR 0 ∧ ¬ Connected (graph n) IR 0 := by
  have no : ¬ Connected (graph n) ZR 0 := by
    intro h
    have a := (witness n).1
    have b := rotated a
    have c := (trapped n (h _ _ (writeValid a) (writeValid b))).1
    rw [(readWrite b 0 (by omega)).1] at c
    have d : false = true := c.1.1.symm
    cases d
  exact ⟨no,fun h => no (downward h)⟩

theorem order (n : Nat) : Fintype.card (Pos n) = 10*(n+2) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
      show Fintype.card Bool = 2 by decide, show Fintype.card Lane = 5 by decide]
  omega
end Tube
