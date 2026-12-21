/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Surface
import JFlat.Pairing

namespace JFlat

def kEdges : List Nat :=
  let g : Web := [(1,5,3),(0,2,4),(3,1,5),(2,4,0),(5,3,1),(4,0,2)]
  [0,2,4].flatMap fun i =>
    [1,3,5].map fun j => (labels k33[i]!)[(labels g[i]!).idxOf j]!

def kColors := enumerate k33
def kEligible (s : Paint) := charge k33 (fun e => s[e]!) == 0

def zipWeight (e a b : Nat) (s : Paint) : Nat × Nat := Id.run do
  let some (_,u,v,x,y) := cut k33 e | return (0,0)
  if s[u]! != s[y]! || s[v]! != s[x]! then return (0,0)
  let i := s[u]!
  let j := s[v]!
  let p := ptY[i]!
  let q := ptY[j]!
  let z := fmul (fmul (fpow p a) (fpow q b)) (finv (p ^^^ q))
  let m := #[1,3,7][i]!
  let n := #[1,3,7][j]!
  let w := m^a * n^b * ((m+101-n)^99) % 101
  return (z,w)

def kVectors : List (Col × Bits) :=
  let rows := kEdges.flatMap fun e => (List.range 3).flatMap fun a => (List.range 3).map fun b =>
    let data := kColors.map (zipWeight e a b)
    let v := (data.zip kColors).filterMap fun (d,s) => if kEligible s then some d.1 else none
    let y := v.zipIdx.foldl (fun z (t,i) => z ||| (t <<< (8*i))) 0
    (Col.mk ((2*(a+b) : Nat) - (2 : Int)) 0 y,data.map Prod.snd)
  rows.mergeSort fun a b => a.1.deg ≤ b.1.deg

def rank101 (xs : List Bits) : Nat := Id.run do
  let mut piv := Array.replicate 12 (#[] : Bits)
  let mut r := 0
  for row in xs do
    let mut v := row
    for i in [:12] do
      let x := v[i]!
      if x == 0 then continue
      if piv[i]!.isEmpty then
        let y := x^99 % 101
        piv := piv.set! i (v.map (fun t => t*y%101))
        r := r+1
        break
      v := (v.zip piv[i]!).map fun (a,b) => (a+101*101-x*b)%101
  return r

def kGram : Option Bits := do
  guard (kColors.size == 12 && (kColors.filter kEligible).size == 6 && kVectors.length == 81)
  let m := kVectors.map Prod.snd
  for s in kColors, j in [:12] do
    guard (kEligible s == m.any (fun r => r[j]! != 0))
  guard (rank101 m == 6)
  let v := pick (kVectors.map Prod.fst).toArray 6
  guard (v.map Col.deg == #[-2,-2,0,0,2,2])
  let mut g := #[]
  for p in v do
    let mut col := 0
    for q in v, i in [:6] do
      if p.deg + q.deg == 0 then
        let a := dot (sparse p.y) q.y
        guard (a ≤ 1)
        if a == 1 then col := col ||| unitBit i
    g := g.push col
  return g

def kPrinted : Bits := #[16,48,4,8,3,2]
theorem k33_calculation : kGram = some kPrinted := by native_decide

set_option maxHeartbeats 2000000 in
theorem k33_six : rankOK 6 6 6 kPrinted = true := by decide +kernel

end JFlat
