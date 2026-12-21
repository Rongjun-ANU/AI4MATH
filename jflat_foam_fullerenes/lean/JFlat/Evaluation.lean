/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Field

namespace JFlat

def points : List Vertex := Id.run do
  let mut keep := []
  for k in [1:63] do
    let a := expTab[k]!
    let b := expTab[(3*k+7)%63]!
    let c := expTab[(5*k+19)%63]!
    let (x,y,z) := sym #[a,b,c]
    if distinct3 a b c && fmul x y != z && !keep.contains (x,y,z) then
      keep := keep ++ [(x,y,z)]
    if keep.length == 15 then break
  return keep

/-- k is half the paper's weighted degree. -/
def monomials (k : Nat) : List Vertex :=
  (List.range (k+1)).flatMap fun c =>
    ((List.range (k+1)).filter fun b => 2*b+3*c ≤ k).map fun b => (k-2*b-3*c,b,c)

theorem monomials_spec (k a b c : Nat) :
    (a,b,c) ∈ monomials k ↔ 2*a+4*b+6*c = 2*k := by
  simp only [monomials, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨j,_,i,⟨_,h⟩,rfl,rfl,rfl⟩
    omega
  · intro h
    exact ⟨c,by omega,b,⟨by omega,by omega⟩,by omega,rfl,rfl⟩

def fpow (x n : Nat) : Nat := if n == 0 then 1 else
  if x == 0 then 0 else expTab[(logTab[x]!*n)%63]!

def evalColumn (abc : Vertex) : Nat := Id.run do
  let (a,b,c) := abc
  let mut col := 0
  for (x,y,z) in points, i in [:15] do
    let v := fmul (fmul (fpow x a) (fpow y b)) (fpow z c)
    col := col ||| (v <<< (6*i))
  return col

def evalColumns (k : Nat) : Bits := ((monomials k).map evalColumn).toArray

def evalOK (k : Nat) : Bool :=
  let n := (monomials k).length
  (monomials k).Nodup && rankOK 90 n n (evalColumns k)

theorem eval_replay : (fieldOK && points.length == 15 &&
    (List.range 22).all evalOK) = true := by native_decide

end JFlat
