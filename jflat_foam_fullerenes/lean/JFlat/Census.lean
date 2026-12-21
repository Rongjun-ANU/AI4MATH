/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Kempe

namespace JFlat
def planarData := include_str "../data/round9_planar.tsv"
def edgeData := include_str "../data/round9_edges.tsv"
def gradeData := include_str "../data/graded_squares.tsv"

/-- Verify numerical Smith prerequisites from the recorded input. The
construction and generic independence of the sampled lattice are external. -/
def censusOK (planar kempe : String) : Bool := Id.run do
  let ps := tableRows planar
  let ks := tableRows kempe
  if ps.length != 107 || ks.length != 92 then return false
  let mut seen := []
  let mut unimodular := 0
  let mut deficit := 0
  let mut full := 0
  for row in ps, i in [:107] do
    let [name,_,_,t,_,_,l,r,s,d] := row | return false
    if seen.contains name then return false
    seen := name :: seen
    let some [n,k,rank,deg,delta] := [t,l,r,s,d].mapM String.toNat? | return false
    if n == 0 || rank != n || k+delta != n || deg != 3*delta then return false
    if i < 92 then
      let a := ks[i]!
      if a[0]! != name || a[2]! != t then return false
      if delta == 0 then full := full+1
    if delta == 0 then unimodular := unimodular+1 else deficit := deficit+1
  return full == 16 && unimodular == 17 && deficit == 90

def profiles := ["0 0 0 0","0 2 4 2","2 0 2 4","2 4 2 0"]
def gradings := [
  ["0","0","0","0"],
  ["0","3:1 4:1","-2:1 -1:1 0:1 1:1","-4:1 -3:1"],
  ["-4:1 -3:1","0","3:1 4:1","-1:1 0:1 1:1 2:1"],
  ["3:1 4:1","-2:1 -1:1 0:1 1:1","-5:1 -4:1","0"]]

def quadNums (s : String) : Option Bits := do
  let xs ← (s.splitOn " ").mapM String.toNat?
  guard (xs.length == 4)
  return xs.toArray

def conservation (d g r h : String) (n : Nat) : Bool := Id.run do
  let some a := quadNums d | return false
  let some b := quadNums g | return false
  let some c := quadNums r | return false
  let some z := quadNums h | return false
  if a[0]! != n then return false
  for i in [:4] do
    let j := (i+3)%4
    if c[i]! > b[i]! || a[i]! != b[i]! + b[j]! ||
       a[i]! != c[i]! + c[j]! + z[i]! then return false
  return true

def edgesOK (planar ed gr : String) : Bool := Id.run do
  let graphs := ((tableRows planar).take 35).filter (fun r => r[9]! == "0")
  let es := tableRows ed
  let gs := tableRows gr
  if graphs.length != 9 || es.length != 293 || gs.length != 203 then return false
  let mut tally := zeros 4
  let mut seen := []
  let mut admitted := []
  let mut unknown := 0
  let mut winners := []
  let mut spectra := []
  for row in es do
    let [name,t,e,u,v,status,d,g,r,h,_] := row | return false
    if !graphs.any (fun a => a[0]! == name && a[3]! == t) then return false
    let some n := t.toNat? | return false
    if seen.contains (name,e) then return false
    seen := (name,e) :: seen
    if status == "unresolved" then
      if [d,g,r,h].any (· != "") then return false
      unknown := unknown + 1
      continue
    if status != "resolved" || !conservation d g r h n then return false
    let i := profiles.idxOf h
    if i ≥ 4 then return false
    let [target] := gs.filter fun z => z.take 3 == [name,t,e] | return false
    if target.drop 7 != gradings[i]! then return false
    tally := tally.modify i (· + 1)
    if i == 3 then winners := winners ++ [(name,e)]
    if !spectra.contains (name,i) then spectra := (name,i) :: spectra
    if name == "C30#2" && e == "14" then
      if (u,v,d,r,h) != ("7","8","132 222 204 114","78 142 58 54","0 2 4 2") then
        return false
      admitted := name :: admitted
  let varying := graphs.filterMap fun row =>
    let label := row[0]!
    if (spectra.filter (fun item => item.1 == label)).length > 1 then some label else none
  return tally == #[142,49,10,2] && unknown == 90 && admitted == ["C30#2"] &&
    winners == [("C36#7","2"),("C36#12","44")] &&
    varying == ["C36#7","C36#8","C36#12"] &&
    graphs.all fun row => seen.any (fun a => a.1 == row[0]!)

theorem recorded_census : (censusOK planarData kempeData &&
    edgesOK planarData edgeData gradeData) = true := by native_decide
end JFlat
