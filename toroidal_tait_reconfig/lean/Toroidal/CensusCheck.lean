import Toroidal.CensusLower
import Toroidal.CensusWord

namespace Toroidal.Census

/-- One row of the exact finite census. The last four integers are modular
inverses and their integer quotients. The word gives all colors at A. -/
structure Entry where
  a : ℕ
  b : ℕ
  kPred : ℕ
  tw : ℕ
  n : ℕ
  ia : ℤ
  is_ : ℤ
  qa : ℤ
  qs : ℤ
  word : String

abbrev Entry.k (e : Entry) := e.kPred+1

def Valid (e : Entry) : Prop :=
  0<e.b ∧ e.b<e.a ∧ e.a.Coprime e.b ∧ (e.k:ℤ)=normSq e.a e.b ∧
    ((e.a:ZMod e.k)-(e.tw:ZMod e.k)*e.b=0 ∧ (e.b:ZMod e.k)+(e.tw:ZMod e.k)*(e.a+e.b)=0) ∧
    0<e.n ∧ e.n<2*e.k ∧
    (e.a:ℤ)*e.ia=1+normSq e.a e.b*e.qa ∧ ((e.a:ℤ)+e.b)*e.is_=1+normSq e.a e.b*e.qs ∧
    wordCheck e.kPred e.tw e.n e.word=true ∧ smaller e.a e.b e.n e.ia e.is_=false

instance (e : Entry) : Decidable (Valid e) := by unfold Valid; infer_instance

theorem checked_value {e : Entry} (v : Valid e) : canonicalBeta e.a e.b=e.n := by
  obtain ⟨hb,ab,co,k,clk,pos,bound,iv,iw,word,lower⟩ := v
  have cp : IsCoprime (e.a:ℤ) (e.b:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using co)
  exact le_antisymm (sound_upper ab hb cp k ⟨clk.1,clk.2⟩ e.word (wordCheck_sound word) pos bound)
    (sound_lower ab hb cp e.n e.ia e.is_ e.qa e.qs iv iw lower)

end Toroidal.Census
