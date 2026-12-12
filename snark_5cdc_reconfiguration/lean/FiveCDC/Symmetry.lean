-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Faces
namespace FiveCDC.P

set_option maxRecDepth 10000
set_option maxHeartbeats 18000000
-- The ten transpositions are indexed by the same pairs as the vertices.
def pair (t : V) : Col × Col :=
  match t.val with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (0,4)
  | 4 => (1,2)
  | 5 => (1,3)
  | 6 => (1,4)
  | 7 => (2,3)
  | 8 => (2,4)
  | _ => (3,4)
def perm (t : V) (i : Col) := Equiv.swap (pair t).1 (pair t).2 i
def tv (t u : V) : V :=
  ⟨((0x9785642310789456123089764531205476980213684957301296587432012170543986381604927593265087149873216540 : ℕ) >>> (4*(10*t.val+u.val))) % 16 % 10,
    Nat.mod_lt _ (by decide)⟩
def te (t : V) (e : E) : E :=
  ⟨((0xdec876ba9534201cde534867b9a012ecdb9a543876120ecd021678345a9bcde9ab120453786decab9786210543036ba952c81d74e41952c876be0ad37a28d1be0543c96b85e74da3c96210 : ℕ) >>> (4*(15*t.val+e.val))) % 16 % 15,
    Nat.mod_lt _ (by decide)⟩

theorem kneser :
    (∀ i j : Col, i < j → ∃ u, pair u = (i,j)) ∧
    (∀ u : V, (pair u).1 < (pair u).2) ∧
    ∀ u v : V, (∃ e, ends e = (u,v) ∨ ends e = (v,u)) ↔
      (pair u).1 ≠ (pair v).1 ∧ (pair u).1 ≠ (pair v).2 ∧
      (pair u).2 ≠ (pair v).1 ∧ (pair u).2 ≠ (pair v).2 := by decide +kernel

theorem automorphisms : ∀ t,
    (∀ u, tv t (tv t u) = u ∧ ∀ i,
      (i = (pair u).1 ∨ i = (pair u).2) ↔
      (perm t i = (pair (tv t u)).1 ∨ perm t i = (pair (tv t u)).2)) ∧
    (∀ e, te t (te t e) = e ∧
      (ends (te t e) = (tv t (ends e).1,tv t (ends e).2) ∨
       ends (te t e) = (tv t (ends e).2,tv t (ends e).1))) := by decide +kernel

def tn (t : V) (u : Fin 25) : Fin 25 :=
  if w : u.val < 10 then ⟨(tv t ⟨u.val,w⟩).val,by omega⟩ else
    ⟨10+(te t ⟨u.val-10,by omega⟩).val,by omega⟩

-- Each row of the new state is the image of a row of the old state.
def maps (t : V) (b : Bool) (u : Fin 25) :=
  ∀ i : Col, ∃ j : Col, ∀ e : E,
    rep (!b,tn t u) i e = rep (b,u) j (te t e)
instance (t : V) (b : Bool) (u : Fin 25) : Decidable (maps t b u) := by unfold maps; infer_instance

theorem action_check : ∀ t b u, maps t b u := by decide +kernel

def act (t : V) (A : Lab E) : Lab E := fun i e => A i (te t e)
theorem transposition (t : V) (x : Index) :
    Same (act t (rep x)) (rep (!x.1,tn t x.2)) := by
  choose f hf using action_check t x.1 x.2
  have inj : Function.Injective f := by
    intro a b h
    apply free covered noFour (good (!x.1,tn t x.2))
    funext e; rw [hf,hf,h]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩),
    fun i => funext (hf i)⟩

def word : List V → Lab E → Lab E
  | [], A => A
  | t::w,A => act t (word w A)

def node : List V → Fin 25 → Fin 25
  | [],u => u
  | t::w,u => tn t (node w u)

theorem component_parity (w : List V) (x : Index) :
    Same (word w (rep x)) (rep (if w.length % 2 = 0 then x.1 else !x.1,node w x.2)) := by
  induction w with
  | nil => exact Same.refl _
  | cons a w ih =>
    obtain ⟨σ,h⟩ := ih
    let y : Index := (if w.length % 2 = 0 then x.1 else !x.1,node w x.2)
    have k : Same (word (a::w) (rep x)) (act a (rep y)) :=
      ⟨σ,fun i => funext fun e => congrFun (h i) (te a e)⟩
    have eq : (if (a::w).length % 2 = 0 then x.1 else !x.1) = !y.1 := by
      simp only [y,List.length_cons]
      split <;> split <;> simp <;> omega
    rw [eq]
    exact k.trans (transposition _ _)

end FiveCDC.P
