/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Boundary
import JFlat.Chain
import JFlat.Four

/-! Enumerate both ways a short boundary disk can end, at every edge.
Use the dual of the first strip for the I–H input. The smoothing
already has the required direction. Independent binary rank checks
use two disjoint blocks, one for each negative degree. -/
namespace JFlat.Dodecahedron

def web : Web := [
  (1,2,3),(3,4,5),(5,6,7),(7,8,9),(9,10,1),
  (10,11,12),(12,13,14),(14,15,2),(15,16,17),(17,18,4),
  (18,19,20),(20,21,6),(21,22,23),(23,24,8),(24,25,11),
  (25,26,27),(27,28,13),(28,29,16),(29,30,19),(30,26,22)]

def dims : Quad := ⟨58,72,48,36⟩
def ranks : Quad := ⟨35,35,11,23⟩
def hom : Quad := ⟨0,2,2,2⟩

def source (w : Web) (cs : Array Paint) (n : Nat) : Option Family := do
  let pp := paths w false
  guard (cs.size == n && pp.all fun p => Disk.checked w false p && Disk.activeCheck w p)
  let v ← evaluate pp cs
  let (_,g) ← pair v v
  guard (v.size == n && rankOK n n n g)
  return v

def incoming (e : Nat) : Option (Family × Family) := do
  let (ws,p) ← corners web e
  let cs := ws.map enumerate
  guard (cs.map Array.size == #[60,72,48,36])
  let b ← source ws[1]! cs[1]! 72
  let d ← source ws[3]! cs[3]! 36
  let h ← hits ws cs e p 0
  let z ← hits ws cs e p 3
  guard (h.size == 36 && z.size == 24)
  let back := h.map fun u => Hit.mk u.dst u.src u.x u.y
  return (image b back 1, image d z 1)

def families : Option (Family × Family) := do
  guard (fieldOK && edges web == (List.range 30).map (· + 1))
  let mut ih := #[]
  let mut zip := #[]
  for e in edges web do
    let (b,d) ← incoming e
    ih := ih ++ b
    zip := zip ++ d
  return (ih,zip)

/-- Each GF64 entry must belong to F4. Its two binary coordinates
are stored at consecutive bits within the appropriate degree block. -/
def encode (v : Col) : Option Nat := do
  guard (v.deg == -3 || v.deg == -1)
  let mut b := 0
  for i in [:60] do
    let a := slot v.y i
    let q := #[0,1,59,58].idxOf a
    guard (q < 4)
    b := b ||| (q <<< (2*i))
  return if v.deg == -3 then b else b <<< 120

def count (a : Family) (d : Int) : Nat := (a.filter (fun v => v.deg == d)).size

structure Report where
  low : Bits
  words : Family
  bases : Samples
  diagram : Square

def report : Option Report := do
  let (ih,zip) ← families
  guard (ih.size == 2160 && zip.size == 1080)
  let neg := (ih ++ zip).filter (fun v => v.deg < 0)
  guard (count ih (-3) == 180 && count zip (-3) == 90 &&
    count ih (-1) == 540 && count zip (-1) == 270)
  let low ← neg.mapM encode
  let a := pick (ih.toList.mergeSort fun u v => u.deg ≤ v.deg).toArray 60
  guard (a.size == 60 && count a (-3) == 9 && count a (-1) == 20 &&
    count a 1 == 20 && count a 3 == 11)
  let (unit,g) ← pair a a
  guard (rankOK 60 60 60 unit && rankOK 60 60 58 g)
  let small := (reduceCols 60 g).lifts.map fun u => a[u.log2]!
  let (ws,p) ← corners web 1
  let cs := ws.map enumerate
  let mut bases := #[small]
  for j in [1:4] do
    bases := bases.push (← source ws[j]! cs[j]! dims.arr[j]!)
  let mut grams := #[]
  let mut images := #[]
  for j in [:4] do
    let k := (j+1)%4
    let links ← hits ws cs 1 p j
    let (_,form) ← pair bases[j]! bases[j]!
    let (_,pairs) ← pair (image bases[j]! links shift[j]!) bases[k]!
    grams := grams.push form
    images := images.push pairs
  return ⟨low,neg,bases,square grams images⟩

def test (r : Report) : Bool :=
  r.words.size == 1080 && r.bases.map Array.size == dims.arr &&
  rankOK 240 1080 29 r.low &&
  rankOK 120 270 9 (r.words.filter (fun v => v.deg == -3) |>.map
    (fun v => (encode v).getD 0)) &&
  rankOK 120 810 20 (r.words.filter (fun v => v.deg == -1) |>.map
    (fun v => (encode v).getD 0 >>> 120)) &&
  r.diagram.closedOK dims && r.diagram.ok dims ranks hom

def check : Bool := report.any test

theorem checked : check = true := by native_decide

theorem certificate : ∃ r, report = some r ∧ (decode 240 1080 r.low).rank = 29 ∧
    Realizes r.diagram dims ∧ Chain r.diagram dims ranks hom := by
  have h := checked
  unfold check at h
  cases e : report with
  | none => rw [e] at h; contradiction
  | some r =>
    rw [e] at h
    change test r = true at h
    simp only [test,Bool.and_eq_true] at h
    exact ⟨r,rfl,rank_sound h.1.1.1.1.2,closed_sound h.1.2,chain_sound h.2⟩

end JFlat.Dodecahedron
