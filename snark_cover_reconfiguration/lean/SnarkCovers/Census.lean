-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Std

/-! Section 5. Numerical inputs from the two searches. These data are not
used in the mathematical proofs. PrintCensus.lean renders the exact bytes. -/
namespace SnarkCovers.Census
abbrev Hist := List (Nat × Nat)
structure Entry where
  name : String
  perfect : Nat
  layers : Nat
  states : Nat
  fibres : Nat
  split : Nat
  pair : Hist
  flip : Hist
  union : Hist

def ledger : List Entry := [
  ⟨"P",6,4,0,0,0,[],[],[]⟩,
  ⟨"P",6,5,6,6,0,[(1,6)],[(6,1)],[(6,1)]⟩,
  ⟨"P",6,6,1,1,0,[(1,1)],[],[(1,1)]⟩,
  ⟨"B1",20,4,32,16,16,[(1,32)],[(4,8)],[(4,8)]⟩,
  ⟨"B1",20,5,1104,286,254,[(1,520),(2,160),(3,40),(4,16),(6,8),(8,4)],[(1104,1)],[(1104,1)]⟩,
  ⟨"B1",20,6,24,1,1,[(1,4),(2,2),(16,1)],[],[(1,4),(2,2),(16,1)]⟩,
  ⟨"B2",19,4,22,11,6,[(1,12),(2,5)],[(1,14),(2,4)],[(1,4),(2,9)]⟩,
  ⟨"B2",19,5,903,244,170,[(1,221),(2,203),(3,36),(4,40),(8,1)],[(903,1)],[(903,1)]⟩,
  ⟨"B2",19,6,22,1,1,[(2,1),(3,4),(8,1)],[],[(2,1),(3,4),(8,1)]⟩,
  ⟨"L1",36,4,180,36,30,[(1,36),(2,30),(4,12),(6,6)],[(1,48),(2,6),(6,4),(48,2)],[(4,6),(24,2),(54,2)]⟩,
  ⟨"L1",36,5,12996,957,861,[(1,1074),(2,750),(3,144),(4,306),(5,102),(6,252),(7,72),(8,90),(9,48),(10,48),(11,18),(12,72),(13,36),(14,24),(15,36),(16,30),(17,6),(18,18),(20,12),(21,12),(24,12),(26,6),(28,6),(32,6)],[(12996,1)],[(12996,1)]⟩,
  ⟨"L1",36,6,161,1,1,[(1,7),(52,1),(102,1)],[],[(1,7),(52,1),(102,1)]⟩,
  ⟨"L2",36,4,204,36,30,[(1,60),(2,12),(4,6),(5,12),(6,6)],[(1,60),(8,18)],[(4,6),(30,6)]⟩,
  ⟨"L2",36,5,13200,921,867,[(1,1704),(2,570),(3,168),(4,174),(5,336),(6,246),(7,120),(8,90),(9,96),(10,72),(11,12),(12,12),(13,12),(14,30),(15,36),(16,12),(18,12),(19,24),(20,12),(30,12)],[(13200,1)],[(13200,1)]⟩,
  ⟨"L2",36,6,161,1,1,[(1,7),(5,6),(124,1)],[],[(1,7),(5,6),(124,1)]⟩,
  ⟨"J5",32,4,200,32,32,[(1,170),(2,10),(5,2)],[(1,10),(5,20),(7,10),(10,2)],[(1,10),(5,20),(7,10),(10,2)]⟩,
  ⟨"J5",32,5,9832,625,625,[(1,4742),(2,1060),(3,450),(4,70),(5,152),(6,10),(7,20),(10,12),(12,10),(14,10)],[(9832,1)],[(9832,1)]⟩,
  ⟨"J5",32,6,132,1,1,[(1,42),(2,20),(50,1)],[],[(1,42),(2,20),(50,1)]⟩,
  ⟨"J7",128,4,9632,128,128,[(1,4256),(2,1008),(3,364),(5,364),(6,28),(7,14),(10,14),(21,2)],[(1,14),(70,14),(73,28),(74,14),(75,14),(76,28),(77,14),(80,14),(91,2)],[(70,14),(73,28),(75,28),(76,28),(77,14),(80,14),(91,2)]⟩,
  ⟨"J7",128,5,2992416,8125,8125,[(1,221802),(2,112490),(3,95858),(4,35070),(5,49266),(6,29470),(7,15750),(8,16436),(9,11746),(10,12390),(11,4928),(12,7868),(13,8778),(14,5768),(15,3850),(16,3668),(17,2408),(18,3276),(19,3136),(20,2982),(21,1318),(22,1064),(23,490),(24,868),(25,1162),(26,1680),(27,882),(28,406),(29,826),(30,308),(31,896),(32,252),(33,168),(34,378),(35,700),(36,882),(37,336),(38,84),(39,378),(40,224),(41,56),(42,86),(43,196),(44,140),(45,84),(46,126),(47,112),(48,154),(49,98),(50,126),(51,112),(52,70),(53,84),(54,98),(55,56),(57,56),(58,56),(59,112),(61,14),(63,42),(64,56),(65,28),(66,98),(67,56),(68,56),(69,28),(71,126),(72,28),(73,84),(74,28),(75,84),(80,56),(82,28),(85,14),(90,28),(91,2),(112,14),(124,14),(137,14),(139,14),(140,28),(143,14),(152,14),(155,14),(191,14)],[(2992416,1)],[(2992416,1)]⟩,
  ⟨"J7",128,6,13776,1,1,[(1,728),(2,560),(50,84),(336,14),(3024,1)],[],[(1,728),(2,560),(50,84),(336,14),(3024,1)]⟩]

def renderHist : Hist → String
  | [] => "-"
  | h => String.intercalate "," (h.map fun p => toString p.1 ++ "x" ++ toString p.2)

def render (r : Entry) := String.intercalate " " [r.name, toString r.perfect,
  toString r.layers, toString r.states, toString r.fibres, toString r.split,
  renderHist r.pair,renderHist r.flip,renderHist r.union] ++ "\n"

def mass (h : Hist) := (h.map fun p => p.1 * p.2).sum
def parts (h : Hist) := (h.map Prod.snd).sum
def isolated (h : Hist) := (h.map fun p => if p.1 = 1 then p.2 else 0).sum

def ordered (prev : Nat) : Hist → Bool
  | [] => true
  | (x,y)::tail => prev < x && 0 < y && ordered x tail

def valid (r : Entry) : Bool :=
  [r.pair,r.flip,r.union].all (ordered 0) &&
  mass r.pair == r.states && mass r.union == r.states &&
  r.split ≤ r.fibres && r.fibres + r.split ≤ parts r.pair &&
  parts r.union ≤ parts r.pair &&
  if r.layers = 6 then r.flip.isEmpty && r.pair == r.union && r.fibres == 1
  else mass r.flip == r.states && parts r.union ≤ parts r.flip &&
    (if r.layers = 5 then r.flip == [(r.states,1)] && r.union == r.flip else r.layers == 4)

def table : List Entry → List (List Nat)
  | a::b::c::rs =>
    [a.states,a.split,a.fibres,parts a.pair,parts a.flip,parts a.union,isolated a.pair,
     c.states,parts c.pair,isolated c.pair,b.states,parts b.flip] :: table rs
  | _ => []

def grouped : List Entry → Bool
  | [] => true
  | a::b::c::rs => a.name == b.name && a.name == c.name && a.perfect == b.perfect &&
    a.perfect == c.perfect && a.layers == 4 && b.layers == 5 && c.layers == 6 && grouped rs
  | _ => false

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
theorem consistency : ledger.length = 21 ∧ grouped ledger = true ∧ ledger.all valid = true := by
  decide +kernel

-- The nine columns of the printed table (S and H separately), then the
-- five-layer state count and number of flip components, in the same order.
theorem table_numbers :
    (ledger.filter fun r => r.layers == 4).map (fun r => (r.name,r.perfect)) =
      [("P",6),("B1",20),("B2",19),("L1",36),("L2",36),("J5",32),("J7",128)] ∧
    table ledger = [
      [0,0,0,0,0,0,0,1,1,1,6,1],
      [32,16,16,32,8,8,32,24,7,4,1104,1],
      [22,6,11,17,18,13,12,22,6,0,903,1],
      [180,30,36,84,60,10,36,161,9,7,12996,1],
      [204,30,36,96,78,12,60,161,14,7,13200,1],
      [200,32,32,182,42,42,170,132,63,42,9832,1],
      [9632,128,128,6050,142,128,4256,13776,1387,728,2992416,1]] := by
  decide +kernel

end SnarkCovers.Census
