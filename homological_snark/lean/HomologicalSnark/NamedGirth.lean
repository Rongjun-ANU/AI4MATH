import HomologicalSnark.NamedSharpness
import HomologicalSnark.CubicCuts

/-! Short-cycle tests and the pentagon assertion in the sharpness remark.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.NamedExamples
open CubicCuts

def labelSum (f : α → BitVec m) (xs : List α) := (xs.map f).foldr (· ^^^ ·) 0

/-- Check all nonempty sublists of at most n entries with a prescribed
binary sum. The partial list is accumulated in reverse order. -/
def search (f : α → BitVec m) (ok : List α → Bool) :
    List α → Nat → List α → BitVec m → Bool
  | [],_,_,_ => true
  | _ :: _,0,_,_ => true
  | x :: xs,n+1,sel,a =>
    let t := f x ^^^ a
    (t != 0 || ok (x::sel)) && search f ok xs n (x::sel) t && search f ok xs (n+1) sel a

theorem search_sound {f : α → BitVec m} {ok : List α → Bool}
    {xs ys : List α} {a : BitVec m} {n : Nat} {sel : List α}
    (test : search f ok xs n sel a = true)
    (sub : ys.Sublist xs) (ne : ys ≠ []) (small : ys.length ≤ n)
    (sum : labelSum f ys = a) : ok (ys.reverse ++ sel) = true := by
  induction sub generalizing n sel a with
  | slnil => contradiction
  | cons x h ih =>
    cases n with
    | zero => exact (ne (List.eq_nil_of_length_eq_zero (by omega))).elim
    | succ n =>
      rw [search] at test
      exact ih (Bool.and_eq_true _ _ |>.mp test).2 ne small sum
  | @cons_cons ys xs x h ih =>
    cases n with
    | zero => simp at small
    | succ n =>
      simp only [search,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at test
      change f x ^^^ labelSum f ys = a at sum
      have t : labelSum f ys = f x ^^^ a := by
        rw [← sum,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
      by_cases emp : ys = []
      · subst ys
        exact test.1.1.resolve_left (fun bad => bad t.symm)
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih test.1.2 emp (Nat.le_of_succ_le_succ small) t

def Girth (es : List (Edge v)) (k : Nat) :=
  (∃ cs, cs.Sublist es ∧ cs ≠ [] ∧ edgeBoundary cs = 0 ∧ cs.length = k) ∧
  ∀ cs, cs.Sublist es → cs ≠ [] → edgeBoundary cs = 0 → k ≤ cs.length

private theorem girth_of_check {es : List (Edge v)} {k : Nat} (cs : List (Edge v))
    (cycle : cs.Sublist es ∧ cs ≠ [] ∧ edgeBoundary cs = 0 ∧ cs.length = k)
    (test : search column (fun _ => false) es (k-1) [] 0 = true) : Girth es k := by
  refine ⟨⟨cs,cycle⟩,fun ys sub ne h => ?_⟩
  apply Nat.le_of_not_gt
  intro lt
  have := search_sound test sub ne (by omega) h
  contradiction

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option Elab.async false

def doubleGraph : List (Edge 20) :=
  [(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),
    (6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9),
    (11,12),(12,13),(13,14),(14,10),(15,17),(17,19),(19,16),
    (16,18),(18,15),(10,15),(11,16),(12,17),(13,18),(14,19),
    (0,10),(1,11)]

theorem double_edge_labels :
    doubleGraph.map (fun e => (e.1.val,e.2.val)) = doubleEdges := by decide +kernel

theorem double_cubic : Cubic doubleGraph := by unfold Cubic; decide +kernel

theorem double_girth : Girth doubleGraph 5 :=
  girth_of_check [(1,2),(2,3),(6,8),(1,6),(3,8)] (by decide +kernel) (by decide +kernel)

def hogGraph : List (Edge 20) :=
  [(0,4),(2,4),(1,5),(3,5),(4,5),(2,7),(3,7),
    (6,7),(0,8),(3,8),(2,9),(8,9),(9,11),(10,11),
    (0,12),(1,13),(11,13),(12,13),(1,14),(12,15),(6,16),
    (10,16),(14,17),(15,17),(16,17),(6,18),(14,18),(10,19),
    (15,19),(18,19)]

theorem hog_edge_labels :
    hogGraph.map (fun e => (e.1.val,e.2.val)) = (decodeSmall hog6).2 := by decide +kernel

theorem hog_cubic : Cubic hogGraph := by unfold Cubic; decide +kernel

theorem hog_girth : Girth hogGraph 5 :=
  girth_of_check [(0,4),(2,4),(0,8),(2,9),(8,9)] (by decide +kernel) (by decide +kernel)

def goldbergGraph : List (Edge 24) :=
  [(0,1),(2,3),(2,4),(3,5),(4,1),(4,7),(1,5),
    (5,6),(6,7),(7,14),(3,10),(0,8),(8,9),(10,11),
    (10,12),(11,13),(12,9),(12,15),(9,13),(13,14),(14,15),
    (15,22),(11,18),(8,16),(16,17),(18,19),(18,20),(19,21),
    (20,17),(20,23),(17,21),(21,22),(22,23),(23,6),(19,2),
    (16,0)]

theorem goldberg_edge_labels :
    goldbergGraph.map (fun e => (e.1.val,e.2.val)) = goldbergEdges := by decide +kernel

theorem goldberg_cubic : Cubic goldbergGraph := by unfold Cubic; decide +kernel

theorem goldberg_girth : Girth goldbergGraph 3 :=
  girth_of_check [(0,8),(8,16),(16,0)] (by decide +kernel) (by decide +kernel)


def firstCopyLabels := (List.finRange 30).filter fun i => i.val < 14

def doubleColumn (e : Fin 30) := column doubleGraph[e.val]!

def pentagonCheck (es : List (Fin 30)) :=
  es.length != 5 || doublePetersenFactors.all fun x =>
    hits es (~~~x) == 0 || hits es (~~~x) == 2

theorem every_double_pentagon (es : List (Fin 30)) (first : es.Sublist firstCopyLabels)
    (len : es.length = 5) (cycle : labelSum doubleColumn es = 0)
    (x : BitVec 30) (hx : doublePetersen.PerfectMatching x) :
    hits es x = 0 ∨ hits es x = 2 := by
  have test : search doubleColumn pentagonCheck firstCopyLabels 5 [] 0 = true :=
    by decide +kernel
  have h := search_sound test first (fun e => by simp [e] at len) (by omega) cycle
  simp only [List.append_nil,pentagonCheck,List.length_reverse,len,bne_self_eq_false,
    Bool.false_or,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  have perm : es.reverse.Perm es := List.reverse_perm _
  have eq : hits es.reverse x = hits es x :=
    (perm.map (fun e : Fin 30 => (x.getLsbD e.val).toNat)).sum_nat
  simpa only [BitVec.not_not,eq] using h _ ((doublePetersen_exact.1 _).mpr hx)

end HomologicalSnark.NamedExamples
