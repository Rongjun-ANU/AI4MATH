/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Surface
namespace JFlat

/-- One permutation per b vertex. Check every a vertex using the horizontal
and wrapped vertical predecessor. Color 0 names the retained matching. -/
def cancelWord (p q t : Nat) (code : String) : Bool := Id.run do
  if p < 2 || q == 0 || t ≥ p || code.toList.head? != some 'c' then return false
  let mut b := #[]
  for char in code.toList.tail do
    if char < '0' || char > '5' then return false
    b := b.push (permutations3[char.toNat - 48]!)
  if b.size != p*q then return false
  let mut total := (b.toList.map sign).sum
  for j in [:q] do
    for i in [:p] do
      let x := i+p*j
      let y := (i+p-1)%p+p*j
      let z := if j == 0 then (i+p-t)%p + p*(q-1) else x-p
      let a := (b[x]!.1,b[y]!.2.1,b[z]!.2.2)
      if !vertexOKColor a then return false
      let partner := if a.1 == 0 then x else if a.2.1 == 0 then y else z
      if sign a != -sign b[partner]! then return false
      total := total + sign a
  return total == 0
where
  vertexOKColor (v : Vertex) := distinct3 v.1 v.2.1 v.2.2

def torusData : String := include_str "../data/zero_charge.tsv"

def torusReplay (data : String) : Bool := Id.run do
  let mut rows := (data.trimAscii.toString.splitOn "\n").tail
  let mut ok := 0
  let mut pairs := 0
  let mut exc := 0
  for p in [2:101] do
    for q in [1:(100/p+1)] do
      for t in [:p] do
        if q == 1 && t < 2 then continue
        let row :: tail := rows | return false
        rows := tail
        let [a,b,c,word] := row.splitOn "\t" | return false
        if a.toNat? != some p || b.toNat? != some q || c.toNat? != some t then return false
        if p == 7 && q == 1 && (t == 3 || t == 5) then
          if word != "H14" || !heawood t then return false
          exc := exc + 1
        else
          if !cancelWord p q t word then return false
          pairs := pairs + p*q
          ok := ok + 1
  return rows.isEmpty && ok == 7999 && pairs == 543113 && exc == 2

theorem torus_witnesses : torusReplay torusData = true := by native_decide

end JFlat
