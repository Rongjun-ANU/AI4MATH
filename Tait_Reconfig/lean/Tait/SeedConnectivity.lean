import Tait.Connectivity
import Tait.Finite

namespace Tait.Cyclic

/-- Test connectedness after deleting specified vertices and edges by closing the
set reached from the first surviving vertex under undirected adjacency. -/
def spread [DecidableEq V] (seen : List V) (e : Edge V) : List V :=
  if e.1.1 ∈ seen then
    if e.2.1 ∈ seen then seen else e.2.1 :: seen
  else if e.2.1 ∈ seen then e.1.1 :: seen else seen

def sweep [DecidableEq V] (es : List (Edge V)) (seen : List V) : List V := es.foldl spread seen

def reach [DecidableEq V] (es : List (Edge V)) : Nat → List V → List V
  | 0, seen => seen
  | n+1, seen => reach es n (sweep es seen)

def connTest [DecidableEq V] (g : Net V) (del : List V) (ban : List (Edge V)) :=
  let vs := g.vs.filter (· ∉ del)
  let es := g.es.filter (fun e => e ∉ ban && e.1.1 ∉ del && e.2.1 ∉ del)
  match vs with
  | [] => true
  | r :: others => let found := reach es g.vs.length [r]
                   others.all (found.contains ·)

private theorem spread_uniform [DecidableEq V] (s : V → Bool) (b : Bool) (es : List (Edge V)) (seen : List V)
    (edges : ∀ e ∈ es, s e.1.1 = s e.2.1) (start : ∀ v ∈ seen,s v = b) :
    ∀ v ∈ sweep es seen, s v = b := by
  induction es generalizing seen with
  | nil => exact start
  | cons e es ih =>
    apply ih _ (by intro e' h; exact edges e' (by simp [h]))
    have same := edges e (by simp)
    unfold spread
    split <;> split <;> simp_all

private theorem reach_uniform [DecidableEq V] (s : V → Bool) (es : List (Edge V)) (n : Nat)
    (edges : ∀ e ∈ es, s e.1.1 = s e.2.1) (b : Bool) (seen : List V)
    (start : ∀ v ∈ seen, s v = b) : ∀ v ∈ reach es n seen, s v = b := by
  induction n generalizing seen with
  | zero => exact start
  | succ n ih => exact ih _ (spread_uniform s b es seen edges start)

theorem connTest_sound [DecidableEq V] (g : Net V) (del : List V) (ban : List (Edge V))
    (h : connTest g del ban = true) (s : V → Bool)
    (agree : ∀ e ∈ g.es, e ∉ ban → e.1.1 ∉ del → e.2.1 ∉ del → s e.1.1 = s e.2.1)
    (x y : V) (a : x ∉ del) (b : y ∉ del) : s x = s y := by
  let es := g.es.filter (fun e => e ∉ ban && e.1.1 ∉ del && e.2.1 ∉ del)
  have ok : ∀ e ∈ es, s e.1.1 = s e.2.1 := by
    intro e he; simp [es] at he
    exact agree _ he.1 he.2.1.1 he.2.1.2 he.2.2
  let vs := g.vs.filter (· ∉ del)
  have ha : x ∈ vs := by simp [vs,g.complete,a]
  have hb : y ∈ vs := by simp [vs,g.complete,b]
  cases he : vs with
  | nil => simp [he] at ha
  | cons r others =>
    have he' : g.vs.filter (· ∉ del) = r :: others := he
    have tested : ∀ v ∈ others, v ∈ reach es g.vs.length [r] := by
      unfold connTest at h
      rw [he'] at h
      simpa [List.all_eq_true,es] using h
    have eqp := reach_uniform s es g.vs.length ok (s r) [r] (by simp)
    have eqv (v) (hv : v ∈ vs) : s v = s r := by
      rcases List.mem_cons.mp (he ▸ hv) with rfl | hm
      · rfl
      · exact eqp _ (tested _ hm)
    exact (eqv x ha).trans (eqv y hb).symm

def smallDeletions (xs : List α) : List (List α) :=
  [[]] ++ xs.map ([·]) ++ xs.flatMap fun x => xs.map (fun y => [x,y])

theorem in_small {ys xs : List α} (len : ys.length ≤ 2) (inc : ys ⊆ xs) : ys ∈ smallDeletions xs := by
  cases ys with
  | nil => simp [smallDeletions]
  | cons a rest =>
    have ha := inc (show a ∈ a::rest by simp)
    cases rest with
    | nil => simp [smallDeletions,ha]
    | cons b tail =>
      have hb := inc (show b ∈ a::b::tail by simp)
      cases tail with
      | nil => simp [smallDeletions,ha,hb]
      | cons c cs => simp at len

private theorem cut_size (es : List (Edge V)) (s : V → Bool) :
    cut es s = (es.filter fun e => s e.1.1 != s e.2.1).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases ha : s e.1.1 <;> cases hb : s e.2.1 <;> simp [cut,crosses,ha,hb] at ih ⊢ <;> omega

def edgeCheck [DecidableEq V] (g : Net V) := (smallDeletions g.es).all (connTest g [])
def vertexCheck [DecidableEq V] (g : Net V) := (smallDeletions g.vs).all (fun vs => connTest g vs [])

theorem edgeCheck_sound [DecidableEq V] (g : Net V) (test : edgeCheck g = true) : threeCuts g.es := by
  intro s ⟨x,y,ne⟩
  apply Nat.le_of_not_lt; intro small
  let ban := g.es.filter fun e => s e.1.1 != s e.2.1
  have atMost : ban.length ≤ 2 := by rw [cut_size] at small; exact Nat.le_of_lt_succ small
  have hm : ban ∈ smallDeletions g.es := in_small atMost (by intro e he; exact (List.mem_filter.mp he).1)
  have eqp := connTest_sound g [] ban (List.all_eq_true.mp test _ hm) s
  exact ne (eqp (by intro e he hn _ _; simp [ban,he] at hn; exact hn) _ _ (by simp) (by simp))

theorem vertexCheck_sound [DecidableEq V] (g : Net V) (test : vertexCheck g = true) : ThreeVertex g.es := by
  intro removed len s agree x y hx hy
  have hit := List.all_eq_true.mp test _ (in_small len (by intro v _; exact g.complete v))
  exact connTest_sound g removed [] hit s (fun e he _ => agree e he) _ _ hx hy

namespace Seed

abbrev Vertex := Fin 28

def neighbor (v : Vertex) (i : Port) : Vertex := Fin.ofNat 28 ((Finite.c28[v.val]!).get i)

def back (v w : Vertex) : Port :=
  (ports.find? (fun i => neighbor w i == v)).getD 0

def vertices : List Vertex := List.finRange 28

def edges : List (Edge Vertex) := vertices.flatMap fun v =>
  ports.filterMap fun i => let w := neighbor v i
                           if v < w then some ((v,i),(w,back v w)) else none

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def c28Net : Net Vertex where
  vs := vertices
  complete := by intro v; simp [vertices]
  nodup := by decide +kernel
  es := edges
  once := by decide +kernel
  loopless := by decide +kernel

theorem c28_three_cuts : threeCuts c28Net.es :=
  edgeCheck_sound _ (by native_decide)

theorem c28_three_vertex : ThreeVertex c28Net.es :=
  vertexCheck_sound _ (by native_decide)

end Seed
end Tait.Cyclic
