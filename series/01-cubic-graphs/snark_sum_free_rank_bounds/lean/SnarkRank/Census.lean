import HomologicalSnark.Certificates
/-! Table 1. Enumerate the star assignments and the normalized quotient
columns directly in Lean. All inputs are edge incidences.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Census
open HomologicalSnark Presentation

def insertRow (rows : List (Nat × Nat)) (x : Nat) : List (Nat × Nat) :=
  let v := rows.foldl (fun v p => if v.testBit p.1 then v ^^^ p.2 else v) x
  if v = 0 then rows else
    let j := v.log2
    rows.map (fun p => (p.1, if p.2.testBit j then p.2 ^^^ v else p.2)) ++ [(j,v)]

def encode (rows : List (Nat × Nat)) (x : Nat) :=
  rows.foldr (fun p y => 2*y + (x.testBit p.1).toNat) 0

def image (cols : List Nat) (x : Nat) :=
  (cols.foldl (fun (z : Nat × Nat) c => (z.1 >>> 1,
    if z.1.testBit 0 then z.2 ^^^ c else z.2)) (x,0)).2

/-- A dense table for the triple sumset, using the distinct pair sums. -/
def forbidden (n : Nat) (xs : List Nat) : Array Bool := Id.run do
  let mut pairs := #[]
  let mut seen := Array.replicate n false
  for a in xs do
    for b in xs do
      let z := a ^^^ b
      if !seen[z]! then
        seen := seen.set! z true
        pairs := pairs.push z
  let mut marks := Array.replicate n false
  for t in pairs do
    for c in xs do
      marks := marks.set! (t ^^^ c) true
  return marks

/-- Each leaf returns its number of distinct factor images. Representatives
are indexed by the images 0,...,2^rank - 1. The independent branch adds
a unit column. A dependent branch tests the full new kernel coset. -/
def leaves (xs : List Nat) (bad : Array Bool) (r : Nat) :
    Nat → Nat → Nat → List Nat → List Nat → List Nat → List Nat
  | 0, _, rank, _, _, cols =>
    if rank == r then [((xs.map (image cols)).eraseDups).length] else []
  | fuel+1, bit, rank, ker, reps, cols =>
    let free := if rank < r then
      leaves xs bad r fuel (2*bit) (rank+1) ker (reps ++ reps.map (· ^^^ bit))
        (cols ++ [reps.length])
      else []
    if r > rank + fuel then free else
    free ++ reps.zipIdx.flatMap fun p =>
      let x := bit ^^^ p.1
      if ker.any (fun k => bad[x ^^^ k]!) then []
      else leaves xs bad r fuel (2*bit) rank (ker ++ ker.map (· ^^^ x)) reps (cols ++ [p.2])

abbrev Histogram := List (Nat × Nat)
abbrev Row := Nat × Nat × Nat × Nat × Nat × Histogram

def search (xs : List Nat) (bad : Array Bool) (d : Nat) : Nat → Nat → Nat × Nat × Histogram
  | 0, _ => (0,0,[])
  | fuel+1, r =>
    let sizes := leaves xs bad r d 1 0 [0] [0] []
    if sizes.isEmpty then search xs bad d fuel (r+1) else
      (r, sizes.length, (sizes.eraseDups.mergeSort).map fun i => (i,sizes.count i))

def census (G : Presentation m) : Row :=
  let fs := (enumerateFactors G.stars).map BitVec.toNat
  let basis := fs.foldl insertRow []
  let d := basis.length
  let xs := fs.map (encode basis)
  let bad := forbidden (2^d) xs
  if bad[0]! then (d,fs.length,0,0,0,[]) else
    (d,fs.length,bad.foldl (fun i b => if b then i else i+1) 0 - 1,search xs bad d d 1)

def factorsOK (G : Presentation m) : Bool :=
  let fs := enumerateFactors G.stars
  support G.stars == BitVec.allOnes m && decide fs.Nodup &&
    fs.all fun x => G.stars.all fun s => s.pairs.contains (x &&& s.mask)

theorem exactEnumeration (G : Presentation m) (ok : factorsOK G) :
    (enumerateFactors G.stars).Nodup ∧
    ∀ x, x ∈ enumerateFactors G.stars ↔ G.Factor x := by
  simp only [factorsOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at ok
  exact ⟨ok.1.2,fun x => ⟨ok.2 x,factor_mem_enumeration ok.1.1⟩⟩

def incident (s : Star m) : List Nat := [s.1.val,s.2.1.val,s.2.2.val]

/-- Find short circuits by extending simple vertex paths. -/
def circuit (adj : Array (List Nat)) (start : Nat) : Nat → Nat → List Nat → Bool
  | 0, v, _ => adj[v]!.contains start
  | n+1, v, used => adj[v]!.any fun w =>
    !used.contains w && circuit adj start n w (w::used)

def simpleGirth (G : Presentation m) (g : Nat) : Bool :=
  let ss := G.stars.map incident
  let es := ss.flatten
  let adj := (ss.map fun s => (ss.zipIdx.filterMap fun p =>
    if p.1 != s && s.any p.1.contains then some p.2 else none)).toArray
  let has := fun n => (List.range adj.size).any fun i => circuit adj i (n-1) i [i]
  ss.all (fun s => decide s.Nodup) && (List.range m).all (fun i => es.count i == 2) &&
    adj.all (fun a => a.length == 3) && 3 ≤ g && has g &&
    !((List.range (g-3)).any fun j => has (j+3))
end SnarkRank.Census
