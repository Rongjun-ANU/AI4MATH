/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Compare

/-! Homogeneous cycles and left inverses on homology. The elimination
routine only proposes witnesses. The checker reads the original matrices. -/
namespace JFlat.Disk

structure Representatives where
  cycles : Bits
  tests : Bits
deriving Inhabited

def propose (b c : Nat) (A B : Bits) (cs : Array Column) (ds : Array Int) :
    Representatives := Id.run do
  let zs := (reduceCols c B).relations
  let mut span := (reduceCols b A).basis
  let offset := span.size
  let mut cycles := #[]
  for d in ds do
    let mask := degreeMask (cs.map Column.degree) d
    for z in zs do
      if (z &&& mask) != z then continue
      if (reduceCols b (span.push z)).basis.size == span.size then continue
      cycles := cycles.push z
      span := span.push z
      break
  let map := solveCols b span ((Array.range b).map unitBit)
  return ⟨cycles,map.map (· >>> offset)⟩

def Representatives.check (r : Representatives) (a b : Nat) (A B : Bits)
    (cs : Array Column) (ds : Array Int) : Bool :=
  prodZero b ds.size B r.cycles && prodZero b a r.tests A &&
  checkProduct b ds.size r.tests r.cycles unitBit &&
  (List.finRange ds.size).all fun j => (List.finRange b).all fun i =>
    !(bitsAt r.cycles j.val).testBit i.val || cs[i.val]!.degree == ds[j.val]!

def cornerWitness (a b c : Nat) (A B : Bits) (cs : Array Column) (ds : Array Int) : Bool :=
  (propose b c A B cs ds).check a b A B cs ds

structure Profile where
  x : Array Int
  y : Array Int
  z : Array Int
  w : Array Int

def cProfile : Profile := ⟨#[],#[3,4],#[-2,-1,0,1],#[-4,-3]⟩
def wProfile : Profile := ⟨#[],#[-4],#[],#[4]⟩
def emptyProfile : Profile := ⟨#[],#[],#[],#[]⟩

def Profile.fits (d : Profile) (h : Quad) : Prop :=
  d.x.size = h.a ∧ d.y.size = h.b ∧ d.z.size = h.c ∧ d.w.size = h.d

def Frame.witnesses (t : Frame) (n : Quad) (s : Square) (d : Profile) : Bool :=
  cornerWitness n.d n.a n.b s.d[3]! s.d[0]! t.values[0]! d.x &&
  cornerWitness n.a n.b n.c s.d[0]! s.d[1]! t.values[1]! d.y &&
  cornerWitness n.b n.c n.d s.d[1]! s.d[2]! t.values[2]! d.z &&
  cornerWitness n.c n.d n.a s.d[2]! s.d[3]! t.values[3]! d.w

def cycleCheck : Bool :=
  (match cFrame,c30FromRotation with
   | some t,some s => t.witnesses cDims s cProfile
   | _,_ => false) &&
  (match wFrames,w4FromRotation with
   | some (_,t,u),some z =>
     t.witnesses wSmall z.small wProfile && u.witnesses wDims z.one emptyProfile
   | _,_ => false)

theorem cycles_replay : cycleCheck = true := by native_decide

end JFlat.Disk
