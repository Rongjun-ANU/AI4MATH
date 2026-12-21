/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Evaluation

namespace JFlat

def sign (v : Vertex) : Int := if [(0,1,2),(1,2,0),(2,0,1)].contains v then 1 else -1
def rev (v : Vertex) : Vertex := (v.1,v.2.2,v.2.1)
def colored (f : Nat → Nat) (v : Vertex) : Vertex := (f v.1, f v.2.1, f v.2.2)
def charge (w : Web) (f : Nat → Nat) : Int := (w.map fun v => sign (colored f v)).sum
def tait (w : Web) (f : Nat → Nat) : Prop := ∀ v ∈ w, colored f v ∈ permutations3
def flipped (l : List (Vertex × Bool)) : Web := l.map fun (v,b) => if b then rev v else v

theorem rev_rule (v : Vertex) (h : v ∈ permutations3) :
    rev v ∈ permutations3 ∧ sign (rev v) = -sign v := by
  simp only [permutations3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem flip_tait (l : List (Vertex × Bool)) (f : Nat → Nat) :
    tait (flipped l) f ↔ tait (l.map Prod.fst) f := by
  induction l with
  | nil => simp [tait, flipped]
  | cons h l ih =>
    obtain ⟨v,b⟩ := h
    have u : colored f (rev v) ∈ permutations3 ↔ colored f v ∈ permutations3 :=
      ⟨fun k => (rev_rule _ k).1, fun k => (rev_rule _ k).1⟩
    have cons : ∀ v w, tait (v::w) f ↔ colored f v ∈ permutations3 ∧ tait w f :=
      fun v w => by simp [tait]
    cases b <;> simp only [flipped, List.map_cons, Bool.false_eq_true, ite_false,
      ite_true, cons, u] at * <;> rw [ih]

theorem flip_charge (l : List (Vertex × Bool)) (f : Nat → Nat)
    (h : tait (l.map Prod.fst) f) :
    charge (flipped l) f % 4 =
      (charge (l.map Prod.fst) f + 2 * (l.countP Prod.snd : Int)) % 4 := by
  induction l with
  | nil => simp [charge,flipped]
  | cons p l ih =>
    obtain ⟨v,b⟩ := p
    have hv : colored f v ∈ permutations3 := h _ (by simp)
    have ht : tait (l.map Prod.fst) f := fun w hw => h w (List.mem_cons_of_mem _ hw)
    specialize ih ht
    have r : sign (colored f (rev v)) = -sign (colored f v) := (rev_rule _ hv).2
    have s : sign (colored f v) = 1 ∨ sign (colored f v) = -1 := by
      unfold sign
      split <;> simp
    have eq : ∀ z w, charge (z::w) f = sign (colored f z) + charge w f := by
      intro z w
      simp [charge]
    change charge ((if b then rev v else v) :: flipped l) f % 4 = _
    rw [eq, List.map_cons, eq, List.countP_cons]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, r, Int.natCast_add, Int.natCast_one] <;> omega

/-- Theorem 6.6, all ribbon webs represented by cyclic edge triples.
A mask bit marks exactly the vertices whose cyclic order is reversed. -/
theorem flip_parity (l : List (Vertex × Bool))
    (existsColor : ∃ f, tait (l.map Prod.fst) f)
    (allEligible : ∀ f, tait (l.map Prod.fst) f → charge (l.map Prod.fst) f % 4 = 0)
    (odd : l.countP Prod.snd % 2 = 1) :
    (∃ f, tait (flipped l) f) ∧ ∀ f, tait (flipped l) f → charge (flipped l) f % 4 = 2 := by
  constructor
  · exact existsColor.imp fun f h => (flip_tait l f).mpr h
  · intro f h
    have hf := (flip_tait l f).mp h
    rw [flip_charge l f hf]
    have := allEligible f hf
    omega

/-- The signed endpoint accounting after removing the tetrahedral links. -/
theorem seam_balance (endpoints links : List Int) (V : Int)
    (cancel : ∀ k ∈ endpoints, k = 0) (tetra : ∀ k ∈ links, k = 4 ∨ k = -4)
    (boundary : V + links.sum = endpoints.sum) :
    V % 4 = 0 ∧ (links = [] → V = 0) := by
  have z : endpoints.sum = 0 := by
    clear boundary
    induction endpoints with
    | nil => rfl
    | cons a l ih =>
      simp only [List.forall_mem_cons] at cancel
      rw [List.sum_cons,cancel.1,ih cancel.2]
      rfl
  have t : links.sum % 4 = 0 := by
    clear boundary
    induction links with
    | nil => rfl
    | cons a l ih =>
      simp only [List.forall_mem_cons] at tetra
      rw [List.sum_cons]
      specialize ih tetra.2
      rcases tetra.1 with rfl | rfl <;> omega
  exact ⟨by omega,by rintro rfl; simp only [List.sum_nil] at boundary; omega⟩

/-- The mod-two intersection criterion in a torus homology basis. -/
theorem torus_intersection (a b c d : Bool) :
    ((a && d) ^^ (b && c)) = false ↔
      (a = false ∧ b = false) ∨ (c = false ∧ d = false) ∨ (a = c ∧ b = d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def fromAdj (g : Web) : Web :=
  let es := g.zipIdx.flatMap fun (v,i) =>
    (labels v).filterMap fun j => if i < j then some (i,j) else none
  g.zipIdx.map fun (v,i) =>
    let e := fun j => es.idxOf (min i j,max i j) + 1
    (e v.1,e v.2.1,e v.2.2)

def petersen := fromAdj [(1,4,5),(2,6,0),(3,7,1),(4,2,8),(0,9,3),
  (0,7,8),(1,8,9),(2,9,5),(3,5,6),(4,6,7)]
def cube := fromAdj [(1,4,3),(0,5,2),(1,6,3),(2,7,0),(0,7,5),(4,6,1),(5,7,2),(6,4,3)]
def k33 := fromAdj [(1,5,3),(0,2,4),(3,1,5),(2,4,0),(5,3,1),(4,0,2)]

def charges (g : Web) := (enumerate g).map fun c => charge g (fun e => c[e]!)
def summary (g : Web) : Vertex :=
  let vs := charges g
  (vs.size,(vs.filter (· % 4 == 0)).size,(vs.filter (· == 0)).size)

def hSingle (p t : Nat) : Web :=
  (List.range p).map (fun j => (3*j+1,3*j+2,3*j+3)) ++
  (List.range p).map (fun j => (3*j+1,3*((j+p-1)%p)+2,3*((j+p-t)%p)+3))

def heawood (t : Nat) : Bool :=
  let v := (charges (hSingle 7 t)).toList
  v.length == 48 && v.count (-14) == 3 && v.count (-2) == 21 &&
  v.count 2 == 21 && v.count 14 == 3

def surfaceOK : Bool :=
  let g := (corners petersen 3).getD (#[],#[])
  g.1.map summary == #[(0,0,0),(12,0,0),(18,0,0),(6,0,0)] &&
  summary cube == (24,0,0) && summary k33 == (12,6,6) &&
  summary (rev k33.head! :: k33.tail) == (12,6,0) &&
  heawood 3 && heawood 5

theorem surface_examples : surfaceOK = true := by native_decide

end JFlat
