import Toroidal.Surface
import Toroidal.Freezing
import Mathlib.GroupTheory.Perm.Sign

namespace Toroidal.Ribbon
open Dir

/-- Reversal of the ordered frame (flat,left,up), read up to cyclic rotation. -/
def reverseBit (p : Equiv.Perm Dir) : Bool :=
  !((p flat==flat && p left==left) || (p flat==left && p left==up) ||
    (p flat==up && p left==flat))

private def signValue (x : ZMod 2) : ℤ := if x=0 then 1 else -1
private theorem sign_add : ∀ x y, signValue (x+y)=signValue x*signValue y := by decide
private theorem sign_bit : ∀ π σ : Equiv.Perm Dir,
    signValue ((if reverseBit π then 1 else 0)+(if reverseBit σ then 1 else 0)) =
      ((Equiv.Perm.sign (σ*π⁻¹) : ℤˣ) : ℤ) := by decide

private theorem sign_sum {V : Type*} [Fintype V] (f : V → ZMod 2) :
    signValue (∑ x, f x)=∏ x, signValue (f x) := by
  classical
  generalize (Finset.univ : Finset V) = s
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s h ih => rw [Finset.sum_insert h,Finset.prod_insert h,sign_add,ih]

/-- The four exits, in boundary order, of a ribbon disk about a shared edge.
False and true denote the two curves. The opposite end of an oriented edge
has the same boundary order of exits when its local frame has the same sign. -/
def exits (u v : Bool) : Bool × Bool × Bool × Bool := (u,!u,v,!v)
def alternating (t : Bool × Bool × Bool × Bool) :=
  t.1 != t.2.1 && t.2.1 != t.2.2.1 && t.2.2.1 != t.2.2.2 && t.2.2.2 != t.1

/-- Every matching edge has two ends, and their union is the whole vertex set. -/
structure Matching (E V : Type*) where
  endpoint : E × Bool ≃ V

def crossings {E V : Type*} [Fintype E] (M : Matching E V) (p : V → Equiv.Perm Dir) : ZMod 2 :=
  ∑ e, if alternating (exits (reverseBit (p (M.endpoint (e,false))))
      (reverseBit (p (M.endpoint (e,true))))) then 1 else 0

theorem crossings_eq {E V : Type*} [Fintype E] [Fintype V] (M : Matching E V) (p : V → Equiv.Perm Dir) :
    crossings M p = Fintype.card E + ∑ v, if reverseBit (p v) then 1 else 0 := by
  have alt : ∀ u v, (if alternating (exits u v) then (1:ZMod 2) else 0) =
      (if u=v then 1 else 0) := by decide
  unfold crossings; simp_rw [alt]
  rw [Surface.signature,← Equiv.sum_comp M.endpoint (fun v => (if reverseBit (p v) then (1:ZMod 2) else 0)),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Finset.sum_add_distrib]
  abel

theorem relative_signature {E E' V : Type*} [Fintype E] [Fintype E'] [Fintype V]
    (M : Matching E V) (M' : Matching E' V) (p q : V → Equiv.Perm Dir) :
    (if crossings M p+crossings M' q=0 then (1:ℤ) else -1) =
      ∏ v, ((Equiv.Perm.sign (q v*(p v)⁻¹) : ℤˣ):ℤ) := by
  have m := Fintype.card_congr M.endpoint
  have m' := Fintype.card_congr M'.endpoint
  simp only [Fintype.card_prod,Fintype.card_bool] at m m'
  have card : Fintype.card E=Fintype.card E' := by omega
  change signValue (_+_) = _
  rw [crossings_eq,crossings_eq,card]
  have cancel : ∀ x y z : ZMod 2, (x+y)+(x+z)=y+z := by decide
  rw [cancel,← Finset.sum_add_distrib,sign_sum]
  exact Finset.prod_congr rfl (fun v _ => sign_bit (p v) (q v))

/-- A Kempe component contains both ends of each of its edges in either
switched color. Pairing the affected vertices along that matching proves
invariance even if the shared matching used to count crossings changes. -/
theorem kempe_crossings {E E' K V : Type*} [Fintype E] [Fintype E'] [Fintype K] [Fintype V]
    (M : Matching E V) (M' : Matching E' V) (along : Matching K V)
    (p q : V → Equiv.Perm Dir) (rel : K → Equiv.Perm Dir)
    (switches : ∀ e s, q (along.endpoint (e,s))=rel e*p (along.endpoint (e,s))) :
    crossings M p=crossings M' q := by
  have m := Fintype.card_congr M.endpoint
  have m' := Fintype.card_congr M'.endpoint
  simp only [Fintype.card_prod,Fintype.card_bool] at m m'
  have card : Fintype.card E=Fintype.card E' := by omega
  rw [crossings_eq,crossings_eq,card]; congr 1
  let bit := fun f : Equiv.Perm Dir => if reverseBit f then (1:ZMod 2) else 0
  have pair : ∀ σ u v : Equiv.Perm Dir, bit (σ*u)+bit (σ*v)=bit u+bit v := by unfold bit; decide
  change (∑ v, bit (p v))=∑ v, bit (q v)
  rw [← Equiv.sum_comp along.endpoint (fun v => bit (p v)),
    ← Equiv.sum_comp along.endpoint (fun v => bit (q v)),Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Fintype.sum_bool,switches,pair]

end Toroidal.Ribbon
