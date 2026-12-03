import Toroidal.Threshold
import Mathlib.Data.ZMod.QuotientGroup

namespace Toroidal.Census
open Dir

private def raw (k tw : ℕ) : Cell →+ ZMod k where
  toFun z := (z.1:ZMod k)+tw*(z.2:ZMod k)
  map_zero' := by simp
  map_add' x y := by simp; ring

structure ClockOK (a b k tw : ℕ) : Prop where
  first : (a:ZMod k)-(tw:ZMod k)*b=0
  second : (b:ZMod k)+(tw:ZMod k)*(a+b)=0

private def clock {a b k tw : ℕ} (ok : ClockOK a b k tw) : TorusCell a b →+ ZMod k :=
  QuotientAddGroup.lift _ (raw k tw) (by
    rintro _ ⟨⟨u,v⟩,rfl⟩
    change (((u*(a:ℤ)+v*b:ℤ):ZMod k))+tw*((-u*(b:ℤ)+v*(a+b):ℤ):ZMod k)=0
    push_cast
    linear_combination (u:ZMod k)*ok.first+(v:ZMod k)*ok.second)

private def displ {k : ℕ} (tw : ℕ) : Dir → ZMod k | .flat => 0 | .left => -1 | .up => tw

private theorem clock_offset {a b k tw : ℕ} (ok : ClockOK a b k tw) (d : Dir) :
    clock ok (project a b (offset d))=displ tw d := by
  change raw k tw (offset d)=_
  cases d <;> simp [raw,displ,offset]

/-- A byte is the base-three encoding of the colors on flat, left, up,
in that order, plus ASCII A. The only six values used spell F,H,L,P,T,V. -/
private def code (n : ℕ) : Dir := if n=0 then .flat else if n=1 then .left else .up

def wordFrame {k : ℕ} (word : String) (x : ZMod k) (d : Dir) : Dir :=
  let n := (word.toUTF8[x.val]?.getD 0).toNat-65
  code (match d with | .flat => n/9%3 | .left => n/3%3 | .up => n%3)

def wordB {k : ℕ} (tw : ℕ) (word : String) (x : ZMod k) (d : Dir) := wordFrame word (x-displ tw d) d

def WordOK (k tw n : ℕ) [NeZero k] (word : String) : Prop :=
  word.toUTF8.size=k ∧ (∀ x : ZMod k, Function.Bijective (wordFrame word x)) ∧
    (∀ x : ZMod k, Function.Bijective (wordB tw word x)) ∧
    (∑ x : ZMod k, branching (wordFrame word x))+(∑ x : ZMod k, branching (wordB tw word x))=n

instance (k tw n : ℕ) [NeZero k] (word : String) : Decidable (WordOK k tw n word) := by
  unfold WordOK; infer_instance

theorem sound_upper {a b k tw n : ℕ} [NeZero k] (ab : b<a) (hb : 0<b)
    (cop : IsCoprime (a:ℤ) (b:ℤ)) (K : (k:ℤ)=normSq a b) (ok : ClockOK a b k tw)
    (word : String) (valid : WordOK k tw n word) (pos : 0<n) (lt : n<2*k) :
    canonicalBeta a b≤n := by
  classical
  letI := finiteCells (by exact_mod_cast ab) (by exact_mod_cast hb) cop
  have card : Fintype.card (TorusCell a b)=k := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast ((cell_order (by exact_mod_cast ab) (by exact_mod_cast hb) cop).trans K.symm)
  have sur : Function.Surjective (clock ok) := by
    intro z; obtain ⟨v,rfl⟩ := ZMod.intCast_surjective z
    exact ⟨project a b (v,0),by change raw k tw (v,0)=_; simp [raw]⟩
  let E := Equiv.ofBijective (clock ok) ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨sur,by simpa using card⟩)
  let c : Labels a b := fun x => wordFrame word (clock ok x)
  have inc (x) : atB c x=wordB tw word (clock ok x) := by
    funext d; simp only [atB,c,wordB,map_sub,clock_offset]
  obtain ⟨_,A,B,ct⟩ := valid
  have good : Proper c := ⟨fun x => A _,fun x => by rw [inc]; exact B _⟩
  have N : nBranch c=n := by
    unfold nBranch
    simp_rw [inc]; change (∑ x, branching (wordFrame word (E x)))+(∑ x,branching (wordB tw word (E x)))=_
    rw [Equiv.sum_comp E (fun x => branching (wordFrame word x)),
      Equiv.sum_comp E (fun x => branching (wordB tw word x))]
    exact ct
  have escapes : Escapes c := by
    refine ⟨good,?_⟩; intro h
    obtain ⟨π,e⟩ := (singleton_class cop _).1 h
    have br : branching π=0 ∨ branching π=1 := by unfold branching; split <;> simp
    rw [e] at N
    change (∑ _ : TorusCell a b, branching π)+(∑ _ : TorusCell a b, branching π)=(n:ℤ) at N
    rcases br with r|r <;> simp [r,card] at N <;> omega
  have eq := cost_eq_count c
  have costn : cost c (global 1)=n := by omega
  exact costn ▸ beta_le escapes

end Toroidal.Census
