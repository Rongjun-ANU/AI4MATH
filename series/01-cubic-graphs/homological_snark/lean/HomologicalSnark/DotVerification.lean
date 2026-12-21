import HomologicalSnark.DotColouring
import HomologicalSnark.DotConnectivity
import HomologicalSnark.DotObstruction

/-! Checking a representative against its concrete edge list.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Dots
open NamedExamples Presentation

structure Evidence where
  edges : Nat
  stars : List Nat
  visit : List Nat
  factors : List Nat
  triples : Nat
  numbers : Nat
  last : Nat

def shape (G : Graph) := inside G && cubicTest G &&
  G.nodes.all fun v => !(neigh G v).contains v && decide (neigh G v).Nodup

def SimpleCubic (G : Graph) := Good G ∧ ∀ v ∈ G.nodes,
  (neigh G v).length = 3 ∧ v ∉ neigh G v ∧ (neigh G v).Nodup

theorem shape_sound {G : Graph} (t : shape G = true) : SimpleCubic G := by
  simp only [shape,inside,cubicTest,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem] at t
  exact ⟨good_of_edges t.1.1,fun i hi => ⟨t.1.2 i hi,t.2 i hi⟩⟩

def star (m : Nat) [NeZero m] (k : Nat) : Star m :=
  (Fin.ofNat m (k%64),Fin.ofNat m (k/64%64),Fin.ofNat m (k/4096%64))

def verifyWith (G : Graph) (d : Evidence) (m : Nat) [NeZero m] : Bool :=
  let P : Presentation m := ⟨d.stars.map (star m)⟩
  (shape G && ordering G d.numbers d.last) &&
  (incidenceMatches P G.n G.edges && (P.stars.all fun s =>
    s.1 != s.2.1 && s.1 != s.2.2 && s.2.1 != s.2.2)) &&
  (blocked (d.visit.filterMap fun i => P.stars[i]?) &&
    obstruction P (d.factors.map (BitVec.ofNat m)) d.triples)

def verify (G : Graph) (d : Evidence) :=
  match d.edges with
  | 0 => false
  | m+1 => verifyWith G d (m+1)

def Realized (G : Graph) (P : Presentation m) :=
  SimpleCubic G ∧ ConnectedBridgeless G ∧ incidenceMatches P G.n G.edges = true ∧
    DistinctStars P ∧ ¬ TaitColorable P

def Verified (G : Graph) :=
  ∃ m, ∃ P : Presentation m, Realized G P ∧ OddSumLength P 5 ∧ ExcludesFour P ∧
    ∃ r, P.HasRank r ∧ 5 ≤ r

theorem verify_sound {G : Graph} {d : Evidence} (ok : verify G d = true) : Verified G := by
  unfold verify at ok
  split at ok
  · contradiction
  rename_i m _
  let P : Presentation (m+1) := ⟨d.stars.map (star (m+1))⟩
  simp only [verifyWith,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨shape,conn⟩,inc,dist⟩,color,span⟩ := ok
  have dt : DistinctStars P := by
    simp only [List.all_eq_true,Bool.and_eq_true,bne_iff_ne] at dist
    exact fun s hs => ⟨(dist s hs).1.1,(dist s hs).1.2,(dist s hs).2⟩
  have no : ¬ TaitColorable P := by
    apply blocked_sound _ color
    intro s hs
    obtain ⟨i,hi,h⟩ := List.mem_filterMap.mp hs
    exact List.mem_of_getElem? h
  obtain ⟨excludes,five⟩ := obstruction_sound span
  obtain ⟨xs,hx,len,odd,zero⟩ := five
  have cover : OddMatchingCover P := (odd_sum_iff_odd_matching_cover P).mp
    ⟨xs,hx,len.symm ▸ odd,zero⟩
  obtain ⟨r,rank,lower,_⟩ := odd_cover_rank_at_least_four P dt (by omega) no cover
  refine ⟨_,P,⟨shape_sound shape,ordering_sound conn,inc,dt,no⟩,
    ⟨xs,hx,len,odd,zero⟩,excludes,r,rank,?_⟩
  by_cases h : r = 4
  · subst r
    obtain ⟨L,sf⟩ := rank.2.1
    exact False.elim (excludes L sf)
  omega

def verifyAll : List Graph → List Evidence → Bool
  | [],[] => true
  | G::gs,d::ds => verify G d && verifyAll gs ds
  | _,_ => false

theorem batch_sound {gs : List Graph} {ds : List Evidence} (ok : verifyAll gs ds = true) :
    ∀ G ∈ gs, Verified G := by
  induction gs generalizing ds with
  | nil => simp
  | cons G gs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [verifyAll,Bool.and_eq_true] at ok
      intro J hJ
      rcases List.mem_cons.mp hJ with rfl|hJ
      · exact verify_sound ok.1
      exact ih ok.2 J hJ

end HomologicalSnark.Dots
