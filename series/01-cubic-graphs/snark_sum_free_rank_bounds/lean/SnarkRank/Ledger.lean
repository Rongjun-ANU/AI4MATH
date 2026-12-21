import SnarkRank.Engine
import SnarkRank.Instances
/-! Data checked at the interface between a cubic presentation and the
finite search. Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search
open HomologicalSnark Presentation

structure Frame (m : Nat) where
  forward : Code
  inverse : List (Nat × List (BitVec m))

def sumBits (vs : List (BitVec m)) := vs.foldr (· ^^^ ·) 0
def back (f : Frame m) : Code := f.inverse.map (fun v => (v.1,(sumBits v.2).toNat))
def pack (f : Frame m) (x : BitVec m) := act f.forward x.toNat
def unpack (f : Frame m) (z : Nat) := BitVec.ofNat m (act (back f) z)

def checkFrame (fs : List (BitVec m)) (d : Nat) (f : Frame m) :=
  f.forward.all (fun p => p.2 < 2^d) &&
  f.inverse.all (fun p => p.2.all fs.contains) &&
  fs.all (fun x => unpack f (pack f x) == x) &&
  (List.range d).all (fun i => pack f (unpack f (2^i)) == 2^i)

def available (d : Nat) (bad : Array Bool) :=
  (List.range (2^d)).filter fun x => x != 0 && !bad[x]!

def check (G : Presentation m) (f : Frame m) (d nf av r cnt : Nat)
    (distribution : List (Nat × Nat)) : Bool :=
  let fs := enumerateFactors G.stars
  let xs := fs.map (pack f)
  let bad := Dense.marks d xs
  let es := run d r bad
  Census.factorsOK G && fs.length == nf && checkFrame fs d f && !bad[0]! &&
    (available d bad).length == av && 0 < r && test d r xs es &&
    es.length == cnt && hist (sizes xs es) == distribution
end SnarkRank.Search
