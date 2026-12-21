/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Surface

namespace JFlat

def rotationData := include_str "../data/rotations.txt"
def kempeData := include_str "../data/kempe_census.tsv"

def tableRows (s : String) : List (List String) :=
  ((s.trimAscii.toString.splitOn "\n").tail).map (·.splitOn "\t")

def parseGraph (s : String) : Option Web := do
  let n::xs ← (s.trimAscii.toString.splitOn " ").mapM String.toNat? | none
  guard (xs.length == 3*n && n ≤ 40)
  let a := xs.toArray
  let g := (List.range n).map fun i => (a[3*i]!,a[3*i+1]!,a[3*i+2]!)
  for v in g, i in [:n] do
    guard (distinct3 v.1 v.2.1 v.2.2)
    for j in labels v do
      guard (i != j && j < n && (labels g[j]!).contains i)
  return fromAdj g

/-- Three bitsets, one for each color. -/
abbrev Coloring := Nat × Nat × Nat

def addColor (s : Coloring) (e c : Nat) : Coloring :=
  let (x,y,z) := s
  let u := unitBit e
  if c == 0 then (x ||| u,y,z) else if c == 1 then (x,y ||| u,z) else (x,y,z ||| u)

def paintAll (w : Web) : Array Coloring := Id.run do
  let mut todo := w
  let mut mask := 0
  let mut states := #[(0,0,0)]
  for _ in [:w.length] do
    let score := fun v : Vertex => ((labels v).filter mask.testBit).length
    let v := todo.foldl (fun a b => if score a < score b then b else a) todo.head!
    let (a,b,c) := v
    let mut more := #[]
    for s in states do
      let (x,y,z) := s
      let fits := fun i k => !mask.testBit i ||
        (if k == 0 then x else if k == 1 then y else z).testBit i
      for (i,j,k) in permutations3 do
        if fits a i && fits b j && fits c k then
          more := more.push (addColor (addColor (addColor s a i) b j) c k)
    mask := mask ||| unitBit a ||| unitBit b ||| unitBit c
    todo := todo.erase v
    states := more
  return states

def connections (w : Web) : Bits := Id.run do
  let mut nb := zeros 61
  for (a,b,c) in w do
    let mask := unitBit a ||| unitBit b ||| unitBit c
    for e in [a,b,c] do nb := nb.modify e (· ||| mask)
  return nb

def components (nb : Bits) (mask : Nat) : List Nat := Id.run do
  let mut left := mask
  let mut ans := []
  for _ in [:60] do
    if left == 0 then break
    let mut todo := unitBit left.log2
    let mut seen := 0
    for _ in [:60] do
      if todo == 0 then break
      let k := todo.log2
      let b := unitBit k
      seen := seen ||| b
      left := left ^^^ b
      todo := (todo ^^^ b) ||| (left &&& nb[k]!)
    ans := seen :: ans
  return ans

def swaps (nb : Bits) (s : Coloring) : List Coloring :=
  let (a,b,c) := s
  ((components nb (a ||| b)).map fun v => (a ^^^ v,b ^^^ v,c)) ++
  ((components nb (a ||| c)).map fun v => (a ^^^ v,b,c ^^^ v)) ++
  ((components nb (b ||| c)).map fun v => (a,b ^^^ v,c ^^^ v))

abbrev ClassData := Nat × List Nat

def classify (w : Web) : Option (Nat × List ClassData) := do
  let vs := paintAll w
  let nb := connections w
  let graph := Std.HashSet.ofList vs.toList
  guard (graph.size == vs.size && !vs.isEmpty)
  let mut seen : Std.HashSet Coloring := {}
  let mut result := []
  for seed in vs do
    if seen.contains seed then continue
    let mut work := #[seed]
    seen := seen.insert seed
    let mut ds := []
    for j in [:vs.size] do
      if j ≥ work.size then break
      let next := swaps nb work[j]!
      if !ds.contains next.length then ds := next.length :: ds
      for new in next do
        guard (graph.contains new)
        if !seen.contains new then
          seen := seen.insert new
          work := work.push new
    result := (work.size,ds.mergeSort (· ≤ ·)) :: result
  guard (seen.size == vs.size)
  return (vs.size, result.mergeSort (fun x y =>
    x.1 < y.1 || (x.1 == y.1 && decide (x.2 ≤ y.2))))

def detail (c : List ClassData) := String.intercalate " " (c.map fun (n,ds) =>
    toString n ++ "/" ++ String.intercalate "," (ds.map toString))

def kempeReplay (rot data : String) : Bool := Id.run do
  let some gs := (rot.trimAscii.toString.splitOn "\n").mapM parseGraph | return false
  let mut rows := tableRows data
  let mut tally := 0
  let mut classes := 0
  let mut flags := zeros 4
  if gs.length != 92 then return false
  for n in [20,24,26,28,30,32,34,36,38,40], count in [1,1,1,2,3,6,6,15,17,40] do
    let slice := gs.filter (fun g => g.length == n)
    if slice.length != count then return false
    let mut seen := []
    for i in [:count] do
      let row::tail := rows | return false
      rows := tail
      let [label,id',num,a,b,c,d,cs] := row | return false
      let some index := id'.toNat? | return false
      if index == 0 || index > count || seen.contains index then return false
      seen := index :: seen
      let g := slice[index-1]!
      if n == 30 && i == 1 && g != c30 then return false
      let some (t,cl) := classify g | return false
      if label != s!"C{n}#{i+1}" || num.toNat? != some t || detail cl != cs then return false
      let single := fun z : ClassData => z.2.length == 1
      let allD := (cl.flatMap Prod.snd).eraseDups
      let checks := [cl.any single,cl.all single,allD.length == 1,allD == [3]]
      for yes in checks, x in [a,b,c,d], j in [:4] do
        if x != (if yes then "1" else "0") then return false
        if yes then flags := flags.modify j (· + 1)
      tally := tally + t
      classes := classes + cl.length
  return rows.isEmpty && flags == #[69,2,2,1] && tally == 63660 && classes == 484

theorem kempe_census : kempeReplay rotationData kempeData = true := by native_decide

end JFlat
