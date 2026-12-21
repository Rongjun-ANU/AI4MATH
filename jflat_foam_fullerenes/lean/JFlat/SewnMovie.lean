/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnFilm

/-! Four planar drawings on each square. All four views project
    through the same unaffected exterior face, in cyclic order. A
    common horizontal section at height 3/2 has one four-valent site.
    The displayed integer positions are candidates for that section.
    Adjacent triangles are checked at their full rational precision. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
open Rays

def index (w : Web) := marked.findIdx fun a => a.1 == w

def window (w : Web) : Ring :=
  let i := #[2,2,2,2,15,15,14,14].getD (index w) 0
  (((mesh w).getD default).rims[i]?).getD []

def focus (w : Web) : Rays.Vec :=
  let r := window w
  let a := vertices w
  let d := #[3,3,3,2,16,24,18,80].getD (index w) 1
  let s := r.foldl (fun s i => plus s (ray a (i/3))) (0,0,0)
  Fixed.divide (Fixed.mul (d+1) s) (d * r.length)

def front (w : Web) := plane (vertices w) (window w)

def sighted (w : Web) :=
  let p := front w
  let v := focus w
  (planes w).any (fun s => s.v == p.v && s.k == p.k) &&
  sees v p &&
  (edges w).all fun e => ((planes w).filter (behind v)).any (rests (endpoints w e))

def chart (w : Web) (h : sighted w = true) : View w where
  v := focus w
  front := front w
  mem := by
    obtain ⟨q,hq,eq⟩ := List.any_eq_true.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    have e : q = front w := by
      have a := eq_of_beq (Bool.and_eq_true_iff.mp eq).1
      have b := eq_of_beq (Bool.and_eq_true_iff.mp eq).2
      exact congrArg₂ Fixed.Plane.mk a b
    exact e ▸ hq
  beyond := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  side := fun e he => List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e he)

def projected (w : Web) (p : Rays.Vec) (h : Nat) (i : Nat) : Node :=
  let u := focus w
  let n := (front w).v
  ⟨i,p.1-u.1,p.2.1-u.2.1,Rays.dot n u - Rays.dot n p,h⟩

def middleC : Array Axis := #[
  (784205,620502),(339532,175829),(-142798,-179035),(-622831,-435003),
  (-358107,-182293),(-192271,-139901),(-137345,-106476),(-104040,-97042),
  (-154149,-132834),(-198299,-171184),(-233891,-187041),(-282501,-215342),
  (-220512,-168955),(-197177,-148928),(-172937,-133725),(-153033,-119237),
  (-153703,-121420),(-142800,-114557),(-157553,-126665),(-167028,-136439),
  (-182179,-146014),(-203674,-161682),(-202455,-158331),(-183544,-144327),
  (-173688,-135952),(-164246,-129660),(-166245,-132292),(-177213,-140758),
  (-115663,-92821)]

def middleW : Array Axis := #[
  (-7416,-5224),(-92537,-224151),(25908,-134814),(102034,-102829),
  (189972,127891),(101328,141496),(90571,216997),(-86765,116610),
  (-309938,15913),(-250112,-166705),(-336133,-394753),(-156062,-346826),
  (-11720,-401344),(164180,-158338),(352828,28714),(307577,198719),
  (347160,413073),(148157,348158),(2961,381400),(-136721,172837),
  (-509576,-9388),(-605661,-653028),(-49290,-674559),(616974,38919),
  (558282,681807),(-10729,616249),(-130394,-65119)]

def middle (w : Web) (i : Nat) : Node :=
  let v := (if index w < 4 then middleC else middleW).getD i (0,0)
  ⟨i,v.1,v.2,1,3⟩

def reverseDiag (w : Web) (e : Nat) :=
  match index w with
  | 2 => [8,13].contains e
  | _ => false

def band (o : Bool) (k : Nat) := if o then 6-k else k

def node (w : Web) (o : Bool) (k i : Nat) :=
  projected w (ray (vertices w) i) (band o k) i

def outerRing (w : Web) (m : Nat) :=
  (List.range w.length).filter fun i => !(labels w[i]!).contains m

def between (s : Slot) (p q A B z : Node) (pin smoothing turn : Bool) : List Cell :=
  if pin then [⟨s,p,q,z⟩]
  else if smoothing then [⟨s,p,q,z⟩,⟨s,p,z,A⟩,⟨s,q,z,B⟩]
  else if turn then [⟨s,p,q,A⟩,⟨s,q,B,A⟩]
  else [⟨s,p,q,B⟩,⟨s,p,B,A⟩]

/-- Each ribbon goes from one terminal edge to the common section.
    A smoothed edge splits into two arcs. The short edge contracts
    to the central site. -/
def ribbon (a : Input) (j : Nat) (s : Slot) : List Cell :=
  let w := graph a j s.1
  let o := s.1
  let e := s.2
  let r := outerRing w a.mark
  let z := middle w r.length
  let (i,k) := ends ((mesh w).getD default) e
  let x := min i k
  let y := max i k
  let p := node w o 2 x
  let q := node w o 2 y
  let A := middle w (r.idxOf x)
  let B := middle w (r.idxOf y)
  let u := node w o 0 x
  let v := node w o 0 y
  let pages :=
    if !(r.contains x) then between s q p B z z (e == a.mark) false false
    else if !(r.contains y) then between s p q A z z (e == a.mark) false false
    else between s p q A B z false (a.ports.contains e) (reverseDiag w e)
  [⟨s,u,v,q⟩,⟨s,u,q,p⟩] ++ pages

def slots (a : Input) (j : Nat) :=
  (edges (graph a j false)).map (Prod.mk false) ++
    (edges (graph a j true)).map (Prod.mk true)

def scene (a : Input) (j : Nat) := (slots a j).flatMap (ribbon a j)

def baseInput (g : Web) (m : Nat) : Input :=
  let z := (corners g m).getD default
  ⟨#[],z.1,#[],z.2,m,#[],#[]⟩

end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
