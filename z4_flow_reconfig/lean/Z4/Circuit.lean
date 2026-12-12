-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Lean.Elab.Tactic.Basic
import Lean.Elab.Tactic.Grind

/-! Propositional reasoning for five-lane cuts. Each implication below is a
    theorem. The search assembles ordinary Lean applications and cases. -/
namespace Circuit
theorem conj0 (p q : Prop) : ¬(p) → ¬(p ∧ q) := by grind
theorem conj1 (p q : Prop) : (p ∧ q) → (p) := by grind
theorem conj2 (p q : Prop) : ¬(q) → ¬(p ∧ q) := by grind
theorem conj3 (p q : Prop) : (p ∧ q) → (q) := by grind
theorem conj4 (p q : Prop) : (p) → (q) → (p ∧ q) := by grind
theorem conj5 (p q : Prop) : ¬(p ∧ q) → (q) → ¬(p) := by grind
theorem conj6 (p q : Prop) : ¬(p ∧ q) → (p) → ¬(q) := by grind
theorem disj0 (p q : Prop) : (p) → (p ∨ q) := by grind
theorem disj1 (p q : Prop) : ¬(p ∨ q) → ¬(p) := by grind
theorem disj2 (p q : Prop) : (q) → (p ∨ q) := by grind
theorem disj3 (p q : Prop) : ¬(p ∨ q) → ¬(q) := by grind
theorem disj4 (p q : Prop) : ¬(p) → ¬(q) → ¬(p ∨ q) := by grind
theorem disj5 (p q : Prop) : (p ∨ q) → ¬(q) → (p) := by grind
theorem disj6 (p q : Prop) : (p ∨ q) → ¬(p) → (q) := by grind
theorem equiv0 (p q : Prop) : (p) → ¬(q) → ¬(p ↔ q) := by grind
theorem equiv1 (p q : Prop) : (p ↔ q) → ¬(q) → ¬(p) := by grind
theorem equiv2 (p q : Prop) : (p ↔ q) → (p) → (q) := by grind
theorem equiv3 (p q : Prop) : ¬(p) → (q) → ¬(p ↔ q) := by grind
theorem equiv4 (p q : Prop) : (p ↔ q) → (q) → (p) := by grind
theorem equiv5 (p q : Prop) : (p ↔ q) → ¬(p) → ¬(q) := by grind
theorem equiv6 (p q : Prop) : (p) → (q) → (p ↔ q) := by grind
theorem equiv7 (p q : Prop) : ¬(p ↔ q) → (q) → ¬(p) := by grind
theorem equiv8 (p q : Prop) : ¬(p ↔ q) → (p) → ¬(q) := by grind
theorem equiv9 (p q : Prop) : ¬(p) → ¬(q) → (p ↔ q) := by grind
theorem equiv10 (p q : Prop) : ¬(p ↔ q) → ¬(q) → (p) := by grind
theorem equiv11 (p q : Prop) : ¬(p ↔ q) → ¬(p) → (q) := by grind
theorem arrow0 (p q : Prop) : ¬(p) → (p → q) := by grind
theorem arrow1 (p q : Prop) : ¬(p → q) → (p) := by grind
theorem arrow2 (p q : Prop) : (q) → (p → q) := by grind
theorem arrow3 (p q : Prop) : ¬(p → q) → ¬(q) := by grind
theorem arrow4 (p q : Prop) : (p) → ¬(q) → ¬(p → q) := by grind
theorem arrow5 (p q : Prop) : (p → q) → ¬(q) → ¬(p) := by grind
theorem arrow6 (p q : Prop) : (p → q) → (p) → (q) := by grind
theorem neg0 (p : Prop) : (p) → ¬(¬p) := by grind
theorem neg1 (p : Prop) : (¬p) → ¬(p) := by grind
theorem neg2 (p : Prop) : ¬(p) → (¬p) := by grind
theorem neg3 (p : Prop) : ¬(¬p) → (p) := by grind
theorem both0 (x y : Bool) : (x = true) → ¬(y = true) → ¬(x = y) := by revert x y; decide
theorem both1 (x y : Bool) : (x = y) → ¬(y = true) → ¬(x = true) := by revert x y; decide
theorem both2 (x y : Bool) : (x = y) → (x = true) → (y = true) := by revert x y; decide
theorem both3 (x y : Bool) : ¬(x = true) → (y = true) → ¬(x = y) := by revert x y; decide
theorem both4 (x y : Bool) : (x = y) → (y = true) → (x = true) := by revert x y; decide
theorem both5 (x y : Bool) : (x = y) → ¬(x = true) → ¬(y = true) := by revert x y; decide
theorem both6 (x y : Bool) : (x = true) → (y = true) → (x = y) := by revert x y; decide
theorem both7 (x y : Bool) : ¬(x = y) → (y = true) → ¬(x = true) := by revert x y; decide
theorem both8 (x y : Bool) : ¬(x = y) → (x = true) → ¬(y = true) := by revert x y; decide
theorem both9 (x y : Bool) : ¬(x = true) → ¬(y = true) → (x = y) := by revert x y; decide
theorem both10 (x y : Bool) : ¬(x = y) → ¬(y = true) → (x = true) := by revert x y; decide
theorem both11 (x y : Bool) : ¬(x = y) → ¬(x = true) → (y = true) := by revert x y; decide
theorem zero0 (x : Bool) : (x = true) → ¬(x = false) := by revert x; decide
theorem zero1 (x : Bool) : (x = false) → ¬(x = true) := by revert x; decide
theorem zero2 (x : Bool) : ¬(x = true) → (x = false) := by revert x; decide
theorem zero3 (x : Bool) : ¬(x = false) → (x = true) := by revert x; decide

theorem clash (p : Prop) (h : p) (g : ¬p) : False := g h
theorem branch (p : Prop) (a : p → False) (b : (¬p) → False) : False := b a

open Lean Meta Elab Tactic

inductive Op where
  | conj | disj | equiv | arrow | neg | both | zero

structure Rule where
  other : Nat
  target : Nat
  lemmaTerm : Expr
  unary : Bool
  swap : Bool
  deriving Inhabited
structure Table where
  ids : Std.HashMap Expr Nat := {}
  props : Array Expr := #[]
  adj : Array (Array Rule) := #[]
  atoms : Array Nat := #[]

abbrev Build := StateM Table
def add (i j k : Nat) (e : Expr) (one : Bool) : Build Unit := do
  modify fun (s : Table) => {s with adj := s.adj.modify i (·.push ⟨j,k,e,one,false⟩)}
  unless one do
    modify fun (s : Table) => {s with adj := s.adj.modify j (·.push ⟨i,k,e,one,true⟩)}

def gates (op : Op) (a b c : Nat) (u v : Expr) : Build Unit := do
  match op with
  | .conj => do
    add (a + 1) (a + 1) (c + 1) (mkApp2 (mkConst ``conj0) u v) true
    add (c) (c) (a) (mkApp2 (mkConst ``conj1) u v) true
    add (b + 1) (b + 1) (c + 1) (mkApp2 (mkConst ``conj2) u v) true
    add (c) (c) (b) (mkApp2 (mkConst ``conj3) u v) true
    add (a) (b) (c) (mkApp2 (mkConst ``conj4) u v) false
    add (c + 1) (b) (a + 1) (mkApp2 (mkConst ``conj5) u v) false
    add (c + 1) (a) (b + 1) (mkApp2 (mkConst ``conj6) u v) false
  | .disj => do
    add (a) (a) (c) (mkApp2 (mkConst ``disj0) u v) true
    add (c + 1) (c + 1) (a + 1) (mkApp2 (mkConst ``disj1) u v) true
    add (b) (b) (c) (mkApp2 (mkConst ``disj2) u v) true
    add (c + 1) (c + 1) (b + 1) (mkApp2 (mkConst ``disj3) u v) true
    add (a + 1) (b + 1) (c + 1) (mkApp2 (mkConst ``disj4) u v) false
    add (c) (b + 1) (a) (mkApp2 (mkConst ``disj5) u v) false
    add (c) (a + 1) (b) (mkApp2 (mkConst ``disj6) u v) false
  | .equiv => do
    add (a) (b + 1) (c + 1) (mkApp2 (mkConst ``equiv0) u v) false
    add (c) (b + 1) (a + 1) (mkApp2 (mkConst ``equiv1) u v) false
    add (c) (a) (b) (mkApp2 (mkConst ``equiv2) u v) false
    add (a + 1) (b) (c + 1) (mkApp2 (mkConst ``equiv3) u v) false
    add (c) (b) (a) (mkApp2 (mkConst ``equiv4) u v) false
    add (c) (a + 1) (b + 1) (mkApp2 (mkConst ``equiv5) u v) false
    add (a) (b) (c) (mkApp2 (mkConst ``equiv6) u v) false
    add (c + 1) (b) (a + 1) (mkApp2 (mkConst ``equiv7) u v) false
    add (c + 1) (a) (b + 1) (mkApp2 (mkConst ``equiv8) u v) false
    add (a + 1) (b + 1) (c) (mkApp2 (mkConst ``equiv9) u v) false
    add (c + 1) (b + 1) (a) (mkApp2 (mkConst ``equiv10) u v) false
    add (c + 1) (a + 1) (b) (mkApp2 (mkConst ``equiv11) u v) false
  | .arrow => do
    add (a + 1) (a + 1) (c) (mkApp2 (mkConst ``arrow0) u v) true
    add (c + 1) (c + 1) (a) (mkApp2 (mkConst ``arrow1) u v) true
    add (b) (b) (c) (mkApp2 (mkConst ``arrow2) u v) true
    add (c + 1) (c + 1) (b + 1) (mkApp2 (mkConst ``arrow3) u v) true
    add (a) (b + 1) (c + 1) (mkApp2 (mkConst ``arrow4) u v) false
    add (c) (b + 1) (a + 1) (mkApp2 (mkConst ``arrow5) u v) false
    add (c) (a) (b) (mkApp2 (mkConst ``arrow6) u v) false
  | .neg => do
    add (a) (a) (c + 1) (mkApp (mkConst ``neg0) u) true
    add (c) (c) (a + 1) (mkApp (mkConst ``neg1) u) true
    add (a + 1) (a + 1) (c) (mkApp (mkConst ``neg2) u) true
    add (c + 1) (c + 1) (a) (mkApp (mkConst ``neg3) u) true
  | .both => do
    add (a) (b + 1) (c + 1) (mkApp2 (mkConst ``both0) u v) false
    add (c) (b + 1) (a + 1) (mkApp2 (mkConst ``both1) u v) false
    add (c) (a) (b) (mkApp2 (mkConst ``both2) u v) false
    add (a + 1) (b) (c + 1) (mkApp2 (mkConst ``both3) u v) false
    add (c) (b) (a) (mkApp2 (mkConst ``both4) u v) false
    add (c) (a + 1) (b + 1) (mkApp2 (mkConst ``both5) u v) false
    add (a) (b) (c) (mkApp2 (mkConst ``both6) u v) false
    add (c + 1) (b) (a + 1) (mkApp2 (mkConst ``both7) u v) false
    add (c + 1) (a) (b + 1) (mkApp2 (mkConst ``both8) u v) false
    add (a + 1) (b + 1) (c) (mkApp2 (mkConst ``both9) u v) false
    add (c + 1) (b + 1) (a) (mkApp2 (mkConst ``both10) u v) false
    add (c + 1) (a + 1) (b) (mkApp2 (mkConst ``both11) u v) false
  | .zero => do
    add (a) (a) (c + 1) (mkApp (mkConst ``zero0) u) true
    add (c) (c) (a + 1) (mkApp (mkConst ``zero1) u) true
    add (a + 1) (a + 1) (c) (mkApp (mkConst ``zero2) u) true
    add (c + 1) (c + 1) (a) (mkApp (mkConst ``zero3) u) true

partial def insertProp (p : Expr) : Build Nat := do
  let p := p.consumeMData
  if let some i := (← get).ids[p]? then return i
  let i := (← get).props.size * 2
  modify fun (s : Table) => {s with ids := s.ids.insert p i, props := s.props.push p, adj := (s.adj.push #[]).push #[]}
  if p.isAppOfArity ``Eq 3 && p.getAppArgs[0]!.isConstOf ``Bool then
    let x := p.appFn!.appArg!
    let y := p.appArg!
    let atom := fun z => mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) z (mkConst ``Bool.true)
    if y.isConstOf ``Bool.true then
      modify fun (s : Table) => {s with atoms := s.atoms.push i}
    else if y.isConstOf ``Bool.false then
      gates .zero (← insertProp (atom x)) 0 i x x
    else
      gates .both (← insertProp (atom x)) (← insertProp (atom y)) i x y
  else if p.isAppOfArity ``Not 1 then
    let u := p.appArg!
    gates .neg (← insertProp u) 0 i u u
  else if p.isForall then
    let u := p.bindingDomain!
    let v := p.bindingBody!
    gates .arrow (← insertProp u) (← insertProp v) i u v
  else if p.isAppOfArity ``And 2 || p.isAppOfArity ``Or 2 || p.isAppOfArity ``Iff 2 then
    let op := if p.isAppOf ``And then Op.conj else if p.isAppOf ``Or then Op.disj else Op.equiv
    let u := p.appFn!.appArg!
    let v := p.appArg!
    gates op (← insertProp u) (← insertProp v) i u v
  else
    modify fun (s : Table) => {s with atoms := s.atoms.push i}
  return i

private abbrev Given := Array (Option Expr)

partial def proveFalse (db : Table) (ass : Given) (todo : List (Nat × Expr)) : MetaM Expr := do
  let mut seen := ass
  let mut queue := todo
  repeat
    let (i,e) :: rest := queue | break
    queue := rest
    if seen[i]!.isSome then continue
    if let some k := seen[i ^^^ 1]! then
      let p := db.props[i/2]!
      return if i%2 == 0 then mkApp3 (mkConst ``clash) p e k else mkApp3 (mkConst ``clash) p k e
    seen := seen.set! i (some e)
    for r in db.adj[i]! do
      if seen[r.target]!.isSome then continue
      if let some t := seen[r.other]! then
        let z := if r.unary then mkApp r.lemmaTerm e else
          if r.swap then mkApp2 r.lemmaTerm t e else mkApp2 r.lemmaTerm e t
        queue := (r.target,z) :: queue
  let mut best := 0
  let mut score := 0
  for i in db.atoms do
    if seen[i]!.isSome || seen[i+1]!.isSome then continue
    let mut k := 1
    for l in [i,i+1] do
      for r in db.adj[l]! do
        if seen[r.target]!.isNone && seen[r.target ^^^ 1]!.isNone then
          k := k + if r.unary || seen[r.other]!.isSome then 12 else 1
    if k > score then
      best := i
      score := k
  if score == 0 then throwError "cut constraints admit a valuation"
  let p := db.props[best/2]!
  let left ← withLocalDeclD `yes p fun x => do
    mkLambdaFVars #[x] (← proveFalse db seen [(best,x)])
  let right ← withLocalDeclD `no (mkNot p) fun x => do
    mkLambdaFVars #[x] (← proveFalse db seen [(best+1,x)])
  return mkApp3 (mkConst ``branch) p left right

elab "cut_sat" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let mut db : Table := {}
  let mut queue : List (Nat × Expr) := []
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let (i,db') := (insertProp (← instantiateMVars d.type)).run db
    db := db'
    queue := (i,d.toExpr) :: queue
  let (key,db') := (insertProp target).run db
  let refute ← withLocalDeclD `negGoal (mkNot target) fun x => do
    let e ← proveFalse db' (Array.replicate db'.adj.size none) ((key+1,x) :: queue)
    mkLambdaFVars #[x] e
  g.assign (mkApp2 (mkConst ``Classical.byContradiction) target refute)
  replaceMainGoal []
end Circuit
