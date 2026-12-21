/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnEuler

/-! Two adjacent layers of a triangular movie. A vertex with data
    (x,y,d,h) is placed at (x/d,y/d,h/2). The search for a separating
    plane is disposable. Only its integer sign tests are trusted by
    the subsequent geometric proof. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film

structure Node where
  id : Nat
  x : Int
  y : Int
  d : Int
  h : Nat
deriving Inhabited, DecidableEq, Repr

structure Cell where
  owner : Slot
  p : Node
  q : Node
  r : Node
deriving Inhabited, DecidableEq, Repr

def nodes (A : Cell) := [A.p,A.q,A.r]

abbrev Axis := Int × Int

def direction (p q : Node) : Axis := (p.x*q.d-q.x*p.d,p.y*q.d-q.y*p.d)
def scale (v : Axis) (p : Node) := v.1*p.x + v.2*p.y
def side (v w : Axis) := v.1*w.2 - v.2*w.1

def axis (A B : Cell) : Axis :=
  let vs := (nodes A).flatMap fun p => (nodes B).filterMap fun q =>
    if p.h == q.h && (!(nodes B).contains p || !(nodes A).contains q)
      then some (direction p q) else none
  let l := (vs.find? fun v => vs.all fun w => 0 ≤ side v w).getD (0,0)
  let r := (vs.find? fun v => vs.all fun w => side v w ≤ 0).getD (0,0)
  if side l r == 0 then l else (r.2-l.2,l.1-r.1)

structure Plane where
  v : Axis
  slope : Int
  off : Int
deriving Inhabited, Repr

def Plane.eval (g : Plane) (p : Node) := scale g.v p - (g.slope * p.h + g.off) * p.d

def lo (A : Cell) := min A.p.h (min A.q.h A.r.h)
def hi (A : Cell) := max A.p.h (max A.q.h A.r.h)

def peak (B : Cell) (v : Axis) (h : Nat) :=
  let p := if B.p.h == h then B.p else if B.q.h == h then B.q else B.r
  (nodes B).foldl (fun q s =>
    if s.h == h && scale v q * s.d < scale v s * q.d then s else q) p

def propose (A B : Cell) : Plane :=
  if hi A < lo B then ⟨(0,0),2,-((hi A : Int) + lo B)⟩ else
  if hi B < lo A then ⟨(0,0),-2,(hi B : Int) + lo A⟩ else
  let v := axis A B
  if hi A == lo B || hi B == lo A then
    let p := peak B v (max (lo A) (lo B))
    let m := (nodes A ++ nodes B).foldl (fun t q => max t |scale v q|) 0
    let b := (if hi A == lo B then 1 else -1) * (2*m+1) * p.d
    ⟨(v.1*p.d,v.2*p.d),b,scale v p - b*p.h⟩
  else
    let p := peak B v (lo B)
    let q := peak B v (hi B)
    let u := p.d*q.d*((q.h : Int) - p.h)
    let z := scale v q * p.d - scale v p * q.d
    ⟨(u*v.1,u*v.2),z,scale v p * q.d * q.h - scale v q * p.d * p.h⟩

def cuts (A B : Cell) (g : Plane) :=
  (nodes A).all (fun p => 0 ≤ g.eval p && ((nodes B).contains p || 0 < g.eval p)) &&
  (nodes B).all (fun q => g.eval q ≤ 0)

def separated (A B : Cell) : Bool :=
  (A.owner == B.owner || !(nodes A).all ((nodes B).contains)) &&
  (if A == B then true else cuts A B (propose A B))

def nonflat (A : Cell) : Bool :=
  let distinct := fun p q : Node => p.h != q.h || direction p q != (0,0)
  hdiff A && distinct A.p A.q && distinct A.p A.r && distinct A.q A.r &&
    (nodes A).all fun p => 0 < p.d && p.h ≤ 6
where hdiff (T : Cell) := T.p.h != T.q.h || T.p.h != T.r.h

def test (S : List Cell) := S.all nonflat && S.all (fun A => S.all (separated A))

end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
