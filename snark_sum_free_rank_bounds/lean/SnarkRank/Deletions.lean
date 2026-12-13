import SnarkRank.Supplement
import SnarkRank.Girth
/-! The edge-deletion calculation for the two-copy ring.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Ring.Two
open Colour Bl
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option maxRecDepth 64000
abbrev V := Fin 36
abbrev E := Fin 54
abbrev D := List E
def vertices := List.finRange 36
def portsAt (i : V) : D := ports ((stars 2)[i.val]'(by rw [order]; exact i.isLt))

/-- Sorted lists represent sets, without permutations or repetition. -/
def subsets : Nat → List D
  | 0 => [[]]
  | n+1 => [] :: (List.finRange 54).flatMap fun a =>
    ((subsets n).filter fun d => d.all (fun b => a < b)).map (a :: ·)

theorem members (n : Nat) (d : D) :
    d ∈ subsets n ↔ d.Pairwise (· < ·) ∧ d.length ≤ n := by
  induction n generalizing d with
  | zero => cases d <;> simp [subsets]
  | succ n ih =>
    cases d with
    | nil => simp [subsets]
    | cons a d =>
      simp only [subsets,List.mem_cons,List.mem_flatMap,List.mem_map,List.mem_filter,
        List.all_eq_true,decide_eq_true_eq,ih,List.mem_finRange,List.cons.injEq,
        List.pairwise_cons,List.length_cons,Nat.succ_le_succ_iff]
      constructor
      · rintro (e|⟨b,_,t,⟨⟨p,l⟩,h⟩,rfl,rfl⟩)
        · contradiction
        exact ⟨⟨h,p⟩,l⟩
      · rintro ⟨⟨h,p⟩,l⟩
        exact .inr ⟨a,trivial,d,⟨⟨p,l⟩,h⟩,rfl,rfl⟩

theorem distinct (n : Nat) : (subsets n).Nodup := by
  induction n with
  | zero => simp [subsets]
  | succ n ih =>
    rw [subsets,List.nodup_cons]
    refine ⟨by simp, List.pairwise_flatMap.mpr ⟨?_,?_⟩⟩
    · intro a _
      apply List.pairwise_map.mpr
      apply (ih.filter _).imp
      exact fun h eq => h (List.cons.inj eq).2
    · apply (List.nodup_finRange _).imp
      intro a b ne x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact fun eq => ne (List.cons.inj eq).1

def candidates := (subsets 3).filter (fun d => !d.isEmpty)

theorem candidate_iff (d : D) :
    d ∈ candidates ↔ d.Pairwise (· < ·) ∧ 1 ≤ d.length ∧ d.length ≤ 3 := by
  simp only [candidates,List.mem_filter,members,Bool.not_eq_true']
  cases d <;> simp

abbrev Link := V × V × E

def links : List Link := vertices.flatMap fun i => vertices.flatMap fun j =>
  if i < j then ((portsAt i).filter (portsAt j).contains).map (fun e => (i,j,e)) else []

/-- A cut indicator constant across every surviving edge. -/
def Respects (d : D) (p : V → Bool) :=
  ∀ i j : V, ∀ e ∈ portsAt i, e ∈ portsAt j → e ∉ d → p i = p j

def ConnectedOn (d : D) (vs : List V) :=
  ∀ p, Respects d p → ∀ i ∈ vs, ∀ j ∈ vs, p i = p j

def Disconnected (d : D) :=
  ∃ p, Respects d p ∧ ∃ i j, p i ≠ p j

private def pass (d : D) (seen : List V) (t : Link) : List V :=
  if d.contains t.2.2 then seen
  else if seen.contains t.1 then if seen.contains t.2.1 then seen else t.2.1 :: seen
  else if seen.contains t.2.1 then t.1 :: seen else seen

private def reach (d : D) : Nat → List V → List V
  | 0, vs => vs
  | n+1, vs =>
    let ws := links.foldl (pass d) vs
    if ws.length == vs.length then ws else reach d n ws

def checkReach (d : D) (vs : List V) : Bool :=
  match vs with
  | [] => true
  | a :: _ => let found := reach d 36 [a]; vs.all found.contains

private theorem adjacent {d : D} {p} (hp : Respects d p) (t) (ht : t ∈ links)
    (ok : t.2.2 ∉ d) : p t.1 = p t.2.1 := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
  split at h
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,r⟩ := List.mem_filter.mp he
    exact hp _ _ _ l (List.contains_iff_mem.mp r) ok
  · contradiction

private theorem propagate {d : D} {p} (hp : Respects d p) (a : V)
    (ts : List Link) (sub : ts ⊆ links) (vs : List V) (h : ∀ v ∈ vs, p v = p a) :
    ∀ v ∈ ts.foldl (pass d) vs, p v = p a := by
  induction ts generalizing vs with
  | nil => exact h
  | cons t ts ih =>
    refine ih (fun _ hu => sub (List.mem_cons_of_mem _ hu)) (pass d vs t) ?_
    unfold pass
    split
    · exact h
    next he =>
      have same := adjacent hp t (sub List.mem_cons_self) (fun m => he (List.contains_iff_mem.mpr m))
      split
      · next left =>
        split
        · exact h
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|m
          · exact same.symm.trans (h _ (List.contains_iff_mem.mp left))
          · exact h _ m
      · split
        · next right =>
          intro v hv
          rcases List.mem_cons.mp hv with rfl|m
          · exact same.trans (h _ (List.contains_iff_mem.mp right))
          · exact h _ m
        · exact h

private theorem reached {d : D} {p} (hp : Respects d p) (a : V) (n : Nat)
    (vs : List V) (h : ∀ v ∈ vs, p v = p a) : ∀ v ∈ reach d n vs, p v = p a := by
  induction n generalizing vs with
  | zero => exact h
  | succ n ih =>
    have g := propagate hp a links (fun _ h => h) vs h
    rw [reach]
    split
    · exact g
    · exact ih _ g

theorem connected {d vs} (ok : checkReach d vs) : ConnectedOn d vs := by
  intro p hp i hi j hj
  cases vs with
  | nil => contradiction
  | cons a vs =>
    have eq (v) (hv : v ∈ a :: vs) : p v = p a :=
      reached hp a 36 [a] (by simp) v (List.contains_iff_mem.mp (List.all_eq_true.mp ok v hv))
    exact (eq i hi).trans (eq j hj).symm

def isolated (d : D) (i : V) := (portsAt i).all d.contains
def rest (i : V) := vertices.filter (· != i)
def removed := candidates.filter (fun d => vertices.any (isolated d))

theorem isolatedDisconnects {d i} (iso : isolated d i) : Disconnected d := by
  have loss (e) (he : e ∈ portsAt i) := List.contains_iff_mem.mp (List.all_eq_true.mp iso e he)
  refine ⟨fun j => j == i,?_,i,if i = 0 then 1 else 0,?_⟩
  · intro j k e hj hk he
    have a : j ≠ i := by rintro rfl; exact he (loss e hj)
    have b : k ≠ i := by rintro rfl; exact he (loss e hk)
    exact (beq_eq_false_iff_ne.mpr a).trans (beq_eq_false_iff_ne.mpr b).symm
  · have h : ∀ j : V, (j == j) ≠ ((if j = 0 then (1 : V) else 0) == j) := by decide
    exact h i

/-! Counting the sorted candidates uses Pascal's recurrence. Restrict the
available indices to the top r edges and split on whether the least one
is present. This avoids reducing the whole list in the kernel. -/
private def upper (n t : Nat) :=
  (subsets n).filter fun d => d.all fun e => t ≤ e.val

private theorem upper_iff (n t : Nat) (d : D) :
    d ∈ upper n t ↔ d.Pairwise (· < ·) ∧ d.length ≤ n ∧ ∀ e ∈ d, t ≤ e.val := by
  simp only [upper,List.mem_filter,members,List.all_eq_true,decide_eq_true_eq,and_assoc]

private theorem upper_nd (n t : Nat) : (upper n t).Nodup := (distinct n).filter _

private theorem sameLen {xs ys : List D} (a : xs.Nodup) (b : ys.Nodup)
    (h : ∀ d, d ∈ xs ↔ d ∈ ys) : xs.length = ys.length :=
  Nat.le_antisymm (a.length_le_of_subset (fun d hd => (h d).mp hd))
    (b.length_le_of_subset (fun d hd => (h d).mpr hd))

private theorem splitLen (n : Nat) (a : E) :
    (upper (n+1) a.val).length =
      (upper (n+1) (a.val+1)).length + (upper n (a.val+1)).length := by
  let xs := upper (n+1) (a.val+1)
  let ys := (upper n (a.val+1)).map (a :: ·)
  have nd : (xs ++ ys).Nodup := by
    rw [List.nodup_append]
    refine ⟨upper_nd _ _,List.pairwise_map.mpr ((upper_nd _ _).imp ?_),?_⟩
    · exact fun h e => h (List.cons.inj e).2
    · intro d hd t ht eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
      have high := ((upper_iff _ _ _).mp hd).2.2
      rw [eq] at high
      exact (Nat.not_succ_le_self _) (high a (by simp))
  have full : (upper (n+1) a.val).length = (xs ++ ys).length := by
    apply sameLen (upper_nd _ _) nd
    intro d
    rw [List.mem_append]
    cases d with
    | nil => simp [upper,subsets,xs]
    | cons e d =>
      simp only [xs,ys,List.mem_map,upper_iff,List.cons.injEq,List.pairwise_cons,
        List.length_cons,Nat.succ_le_succ_iff,List.forall_mem_cons]
      constructor
      · rintro ⟨⟨he,p⟩,len,low,high⟩
        by_cases eq : e = a
        · subst e
          exact .inr ⟨d,⟨p,len,fun z hz => he z hz⟩,rfl,rfl⟩
        · have lt : a.val < e.val := Nat.lt_of_le_of_ne low (fun h => eq (Fin.ext h.symm))
          exact .inl ⟨⟨he,p⟩,len,lt,fun z hz => Nat.lt_trans lt (he z hz)⟩
      · rintro (⟨p,len,lo,hi⟩|⟨t,⟨p,len,hi⟩,rfl,rfl⟩)
        · exact ⟨p,len,by omega,fun z hz => Nat.le_of_succ_le (hi z hz)⟩
        · exact ⟨⟨fun z hz => hi z hz,p⟩,len,Nat.le_refl _,fun z hz => Nat.le_of_succ_le (hi z hz)⟩
  simpa only [xs,ys,List.length_append,List.length_map] using full

private def ways : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | r+1, n+1 => ways r (n+1) + ways r n

private theorem waysCorrect (r n : Nat) (h : r ≤ 54) :
    (upper n (54-r)).length = ways r n := by
  induction r generalizing n with
  | zero =>
    rw [ways]
    change (upper n 54).length = ([[]] : List D).length
    apply sameLen (upper_nd _ _) (by simp)
    intro d
    cases d with
    | nil => simp [upper_iff]
    | cons a d =>
      simp only [upper_iff,List.forall_mem_cons,List.mem_singleton]
      exact ⟨fun t => (Nat.not_le_of_lt a.isLt t.2.2.1).elim,by simp⟩
  | succ r ih =>
    cases n with
    | zero => rfl
    | succ n =>
      let a : E := ⟨54-(r+1),by omega⟩
      have eq : a.val+1 = 54-r := by unfold a; simp; omega
      rw [ways, show 54-(r+1) = a.val from rfl,splitLen,eq,ih _ (by omega),ih _ (by omega)]

private theorem candidateCount : candidates.length = 26289 := by
  have eq : (upper 3 0).length = ([] :: candidates).length := by
    apply sameLen (upper_nd _ _) (List.nodup_cons.mpr ⟨by simp,(distinct 3).filter _⟩)
    intro d
    cases d <;> simp [upper_iff,members]
  have h := waysCorrect 54 3 (by decide)
  rw [show ways 54 3 = 26290 by decide +kernel] at h
  change (upper 3 0).length = 26290 at h
  rw [h,List.length_cons] at eq
  omega

private def sorted (i : V) := (List.finRange 54).filter (portsAt i).contains

private theorem starsOK : ∀ i, (sorted i).Pairwise (· < ·) ∧
    (sorted i).length = 3 ∧ (sorted i).Perm (portsAt i) := by decide +kernel

private theorem separate : (vertices.map sorted).Nodup := by decide +kernel


private theorem atStar (i : V) : sorted i ∈ candidates ∧ isolated (sorted i) i = true := by
  obtain ⟨ord,len,perm⟩ := starsOK i
  refine ⟨(candidate_iff _).mpr ⟨ord,by omega,by omega⟩,?_⟩
  exact List.all_eq_true.mpr fun _ h => List.contains_iff_mem.mpr (perm.mem_iff.mpr h)

private theorem starUnique {d : D} (hc : d ∈ candidates) {i} (hi : isolated d i = true) :
    d = sorted i := by
  obtain ⟨ord,_,bound⟩ := (candidate_iff d).mp hc
  obtain ⟨so,len,perm⟩ := starsOK i
  have ns : (sorted i).Nodup := so.imp fun h => Fin.ne_of_lt h
  have nd : d.Nodup := ord.imp fun h => Fin.ne_of_lt h
  have sub : sorted i ⊆ d :=
    fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp hi e (perm.mem_iff.mp he))
  have rev : d ⊆ sorted i := by
    intro e he
    apply Classical.byContradiction
    intro hn
    have le : (e :: sorted i).length ≤ d.length := by
      apply (List.nodup_cons.mpr ⟨hn,ns⟩).length_le_of_subset
      intro a ha
      rcases List.mem_cons.mp ha with rfl|m
      · exact he
      · exact sub m
    rw [List.length_cons,len] at le
    omega
  apply List.Perm.eq_of_pairwise (fun a b _ _ h g => (Fin.lt_irrefl a (Fin.lt_trans h g)).elim) ord so
  apply List.perm_iff_count.mpr
  intro e
  rw [nd.count,ns.count]
  have eq : e ∈ d ↔ e ∈ sorted i := ⟨fun h => rev h,fun h => sub h⟩
  simp only [eq]

private theorem removedCount : removed.length = 36 := by
  have eq : removed.length = (vertices.map sorted).length := by
    have nd : removed.Nodup := ((distinct 3).filter _).filter _
    apply sameLen nd separate
    intro d
    rw [removed,List.mem_filter,List.any_eq_true,List.mem_map]
    constructor
    · rintro ⟨hc,i,hi,iso⟩
      exact ⟨i,hi,(starUnique hc iso).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(atStar i).1,i,hi,(atStar i).2⟩
  simpa [vertices] using eq

/-! Each edge has an integer label. The XOR of the three labels at
every vertex is zero. It follows that every cut also has XOR zero,
since an internal edge is counted twice. We check that a nonempty set
of at most three distinct labels has XOR zero only at a vertex star. -/
private def label (e : E) : Nat :=
  ([370455,630756,116752,188152,619755,655978,772730,320609,801011,
   976395,338411,764435,118154,590255,315614,337460,150262,740185,
   617255,564685,806163,964423,851377,945517,681881,366230,105570,
   831634,877956,711510,435757,739124,708959,2569,893540,120086,
   488251,586514,909593,348534,542799,180371,249191,475059,1013756,
   129344,62644,144423,684284,872271,834203,569455,833039,572667] : List Nat).getD e.val 0

private def ends (e : E) : V × V :=
  ([(5,7),(0,5),(1,2),(6,8),(1,6),(2,3),(2,7),(3,4),
   (5,8),(3,8),(0,4),(6,9),(4,9),(13,15),(14,16),(10,11),
   (15,17),(10,15),(11,12),(13,16),(11,16),(14,17),(12,17),(7,10),
   (9,14),(12,18),(13,19),(23,25),(18,23),(19,20),(24,26),(19,24),
   (20,21),(20,25),(21,22),(23,26),(21,26),(18,22),(24,27),(22,27),
   (31,33),(32,34),(28,29),(33,35),(28,33),(29,30),(31,34),(29,34),
   (32,35),(30,35),(25,28),(27,32),(0,30),(1,31)] : List (V × V)).getD e.val (0,0)

private def byVertex := vertices.flatMap fun i => (portsAt i).map (fun e => (e,i))
private def byEdge := (List.finRange 54).flatMap fun e => [(e,(ends e).1),(e,(ends e).2)]

private theorem incidences : byVertex.Perm byEdge := by decide +kernel

private theorem endpoint (e : E) (v : V) :
    e ∈ portsAt v ↔ v = (ends e).1 ∨ v = (ends e).2 := by
  have h : (e,v) ∈ byVertex ↔ (e,v) ∈ byEdge := incidences.mem_iff
  simp [byVertex,byEdge,vertices,List.mem_flatMap] at h
  constructor
  · intro he
    obtain ⟨a,ha⟩ := h.mp ⟨v,e,he,rfl,rfl⟩
    rcases ha with ⟨rfl,p⟩|⟨rfl,p⟩
    · exact .inl p
    · exact .inr p
  · intro he
    obtain ⟨i,x,hi,rfl,rfl⟩ := h.mpr ⟨e,by simpa using he⟩
    exact hi

private def total {α : Type} (f : α → Nat) (xs : List α) :=
  xs.foldr (fun x n => f x ^^^ n) 0

private theorem total_perm {α : Type} (f : α → Nat) {xs ys : List α} (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (f a ^^^ ·) ih
  | swap a b t => simp only [total,List.foldr_cons,← Nat.xor_assoc,Nat.xor_comm (f b) (f a)]
  | trans _ _ i j => exact i.trans j

private theorem total_app {α : Type} (f : α → Nat) (x y : List α) :
    total f (x ++ y) = total f x ^^^ total f y := by
  induction x with
  | nil => simp [total]
  | cons a t ih =>
    change f a ^^^ total f (t ++ y) = (f a ^^^ total f t) ^^^ total f y
    rw [ih,Nat.xor_assoc]

private def valAt (p : V → Bool) (t : E × V) := if p t.2 then label t.1 else 0
private def crosses (p : V → Bool) (e : E) := p (ends e).1 != p (ends e).2
private def cut (p : V → Bool) := (List.finRange 54).filter (crosses p)

private theorem zeroVertex (p : V → Bool) (i : V) :
    total (valAt p) ((portsAt i).map (fun e => (e,i))) = 0 := by
  have rule : ∀ v, total label (portsAt v) = 0 := by decide +kernel
  have h := rule i
  obtain ⟨a,b,c,eq⟩ : ∃ a b c, portsAt i = [a,b,c] :=
    ⟨_,_,_,rfl⟩
  rw [eq] at h ⊢
  cases e : p i
  · simp [valAt,e,total]
  · simpa [valAt,e,total] using h

private theorem zeroCut (p : V → Bool) : total label (cut p) = 0 := by
  have h : total (valAt p) byVertex = 0 := by
    unfold byVertex
    induction vertices with
    | nil => rfl
    | cons i vs ih => rw [List.flatMap_cons,total_app,zeroVertex,ih,Nat.zero_xor]
  rw [total_perm _ incidences] at h
  rw [← h]
  unfold cut byEdge
  induction List.finRange 54 with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons,total_app,← ih,List.filter_cons]
    cases a : p (ends e).1 <;> cases b : p (ends e).2 <;>
      simp [crosses,valAt,total,a,b]

/-- A checked left inverse for the 54 labels. The low nine bits suffice
to index a table of six-bit edge numbers. -/
private def table := (List.finRange 54).foldl
  (fun n e => n ||| (e.val <<< (6*(label e % 512)))) 0

private def lookup (x : Nat) : E :=
  ⟨((table >>> (6*(x%512))) &&& 63) % 54,by omega⟩

private theorem lookupOK : ∀ e, label e ≠ 0 ∧ lookup (label e) = e := by decide +kernel

private theorem thirds : ∀ a b : E, a ≠ b →
    let t := label a ^^^ label b
    label (lookup t) = t → vertices.any (isolated [a,b,lookup t]) = true := by
  decide +kernel

private theorem xorCancel (a b : Nat) (z : a ^^^ b = 0) : a = b := by
  have h := congrArg (· ^^^ b) z
  simpa [Nat.xor_assoc] using h

private theorem smallZero (d : D) (nd : d.Nodup) (nz : d ≠ []) (len : d.length ≤ 3)
    (z : total label d = 0) : ∃ i, isolated d i = true := by
  match d with
  | [] => contradiction
  | [a] => exact ((lookupOK a).1 (by simpa [total] using z)).elim
  | [a,b] =>
    have eq : label a = label b := xorCancel _ _ (by simpa [total] using z)
    have same : a = b := by rw [← (lookupOK a).2,eq,(lookupOK b).2]
    simp [same] at nd
  | [a,b,c] =>
    have eq : label a ^^^ label b = label c := by
      simp only [total,List.foldr_cons,List.foldr_nil,Nat.xor_zero,← Nat.xor_assoc] at z
      exact xorCancel _ _ z
    have h := thirds a b (by intro e; simp [e] at nd)
    dsimp only at h
    rw [eq,(lookupOK c).2] at h
    obtain ⟨i,_,t⟩ := List.any_eq_true.mp (h rfl)
    exact ⟨i,t⟩
  | _::_::_::_::_ => simp at len

private theorem cutSubset {d : D} {p : V → Bool} (hp : Respects d p) : cut p ⊆ d := by
  intro e he
  have hc := (List.mem_filter.mp he).2
  apply Classical.byContradiction
  intro h
  exact bne_iff_ne.mp hc (hp _ _ e ((endpoint _ _).mpr (.inl rfl))
    ((endpoint _ _).mpr (.inr rfl)) h)

private theorem respectsCut (p : V → Bool) : Respects (cut p) p := by
  intro i j e hi hj he
  have eq : p (ends e).1 = p (ends e).2 := by
    apply Classical.byContradiction
    intro hn
    exact he (List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr hn⟩)
  rcases (endpoint e i).mp hi with rfl|rfl <;>
    rcases (endpoint e j).mp hj with rfl|rfl <;> first | rfl | exact eq | exact eq.symm

private theorem cutNonempty {p : V → Bool} (changeSide : ∃ i j, p i ≠ p j) :
    cut p ≠ [] := by
  intro empty
  have h := respectsCut p
  rw [empty] at h
  obtain ⟨i,j,ne⟩ := changeSide
  have base : checkReach [] vertices = true := by decide +kernel
  exact ne (connected base p h i (List.mem_finRange _) j (List.mem_finRange _))

/-- A nonconstant shore respecting at most three deletions cuts exactly
the three edges of one star. In particular every deletion must cross. -/
private theorem necessary {d : D} (len : d.length ≤ 3) {p : V → Bool} (hp : Respects d p)
    (ne : ∃ i j, p i ≠ p j) :
    (∃ i, isolated d i = true) ∧ ∀ e ∈ d, p (ends e).1 ≠ p (ends e).2 := by
  have nd : (cut p).Nodup := (List.nodup_finRange _).filter _
  have sub := cutSubset hp
  have le := nd.length_le_of_subset sub
  obtain ⟨i,hi⟩ := smallZero _ nd (cutNonempty ne) (by omega) (zeroCut p)
  have star : sorted i ⊆ cut p := fun e he =>
    List.contains_iff_mem.mp (List.all_eq_true.mp hi e ((starsOK i).2.2.mem_iff.mp he))
  have single : (sorted i).Nodup := (starsOK i).1.imp fun h => Fin.ne_of_lt h
  have lower := single.length_le_of_subset star
  rw [(starsOK i).2.1] at lower
  refine ⟨⟨i,List.all_eq_true.mpr fun e he =>
    List.contains_iff_mem.mpr (sub (star ((starsOK i).2.2.mem_iff.mpr he)))⟩,?_⟩
  intro e he eq
  have absent : e ∉ cut p := fun h => bne_iff_ne.mp (List.mem_filter.mp h).2 eq
  have bound : (e :: cut p).length ≤ d.length := by
    apply (List.nodup_cons.mpr ⟨absent,nd⟩).length_le_of_subset
    intro a ha
    rcases List.mem_cons.mp ha with rfl|m
    · exact he
    · exact sub m
  rw [List.length_cons] at bound
  omega

/-- If the remaining vertices split after deleting a star, give the
isolated vertex the same side as one neighbour. This yields a nonconstant
shore in which a deleted edge no longer crosses, contradicting necessity. -/
private theorem connectedRest (i : V) : ConnectedOn (sorted i) (rest i) := by
  intro p hp a ha b hb
  have na := bne_iff_ne.mp (List.mem_filter.mp ha).2
  have nb := bne_iff_ne.mp (List.mem_filter.mp hb).2
  obtain ⟨e,he⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (sorted i).length by rw [(starsOK i).2.1]; decide)
  let q := fun j => if j = i then
    (if (ends e).1 = i then p (ends e).2 else p (ends e).1) else p j
  have same : q (ends e).1 = q (ends e).2 := by
    have endsHere := (endpoint e i).mp ((starsOK i).2.2.mem_iff.mp he)
    by_cases h₁ : (ends e).1 = i <;> by_cases h₂ : (ends e).2 = i <;>
      simp only [q,h₁,h₂,ite_true,ite_false] <;> grind
  have hq : Respects (sorted i) q := by
    intro u v f hu hv hf
    have un : u ≠ i := by
      rintro rfl
      exact hf ((starsOK _).2.2.mem_iff.mpr hu)
    have vn : v ≠ i := by
      rintro rfl
      exact hf ((starsOK _).2.2.mem_iff.mpr hv)
    simp only [q,ite_eq_right un,ite_eq_right vn]
    exact hp u v f hu hv hf
  apply Classical.byContradiction
  intro hn
  have diff : q a ≠ q b := by simpa only [q,ite_eq_right na,ite_eq_right nb] using hn
  exact (necessary (Nat.le_of_eq (starsOK i).2.1) hq ⟨a,b,diff⟩).2 e he same

theorem exactDeletions :
    candidates.Nodup ∧ candidates.length = 26289 ∧
    removed.Nodup ∧ removed.length = 36 ∧
    (∀ d, d ∈ removed ↔ d ∈ candidates ∧ Disconnected d) ∧
    ∀ d ∈ removed, ∃ i, (∀ e ∈ portsAt i, e ∈ d) ∧ ConnectedOn d (rest i) := by
  have all (d) (hd : d ∈ candidates) (bad : Disconnected d) :
      ∃ i, isolated d i = true ∧ ConnectedOn d (rest i) := by
    obtain ⟨p,hp,ne⟩ := bad
    have len := ((candidate_iff _).mp hd).2.2
    obtain ⟨i,hi⟩ := (necessary len hp ne).1
    exact ⟨i,hi,by rw [starUnique hd hi]; exact connectedRest i⟩
  have iffD (d) : d ∈ removed ↔ d ∈ candidates ∧ Disconnected d := by
    rw [removed,List.mem_filter,List.any_eq_true]
    constructor
    · rintro ⟨hd,i,_,h⟩; exact ⟨hd,isolatedDisconnects h⟩
    · rintro ⟨hd,h⟩
      obtain ⟨i,hi,_⟩ := all _ hd h
      exact ⟨hd,i,List.mem_finRange _,hi⟩
  have nd : candidates.Nodup := (distinct 3).filter _
  refine ⟨nd,candidateCount,nd.filter _,removedCount,iffD,?_⟩
  intro d hd
  obtain ⟨hc,hb⟩ := (iffD d).mp hd
  obtain ⟨i,hi,ok⟩ := all _ hc hb
  exact ⟨i,fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp hi _ he),ok⟩

def seam : D := [25,26,52,53]
def side (v : V) := decide (v.val < 18)
def half (b : Bool) := vertices.filter fun v => side v == b

def tour (d : D) : V → List V → Bool
  | _, [] => true
  | i, j :: js => (portsAt i).any (fun e => (portsAt j).contains e && !d.contains e) && tour d j js

theorem tourStep (d : D) (i j : V) (js : List V) :
    tour d i (j :: js) = true ↔ (∃ e ∈ portsAt i, e ∈ portsAt j ∧ e ∉ d) ∧ tour d j js = true := by
  simp [tour,List.any_eq_true,← Bool.not_eq_true]

def CyclicOn (d : D) (vs : List V) :=
  ∃ a : V, ∃ xs : List V, (a :: xs).Nodup ∧ 3 ≤ (a :: xs).length ∧
    (∀ v ∈ a :: xs, v ∈ vs) ∧
    tour d a (xs ++ [a]) = true

theorem splitRing :
    seam.Nodup ∧ seam.length = 4 ∧ Respects seam side ∧
    (∀ b, (half b).length = 18 ∧ ConnectedOn seam (half b) ∧ CyclicOn seam (half b)) := by
  have reachBoth : ∀ b, checkReach seam (half b) = true := by decide +kernel
  refine ⟨by decide,rfl,?_,?_⟩
  · have eq : cut side = seam := by decide +kernel
    rw [← eq]
    exact respectsCut side
  · intro b
    refine ⟨by revert b; decide,connected (reachBoth b),?_⟩
    cases b
    · exact ⟨18,[22,21,26,23],by decide +kernel⟩
    · exact ⟨0,[4,3,8,5],by decide +kernel⟩

theorem exactTwo :
    Census.HasGirth twoCopies 5 ∧
    ∃ fs : List (BitVec 54), fs.Nodup ∧ fs.length = 192 ∧
      (∀ x, x ∈ fs ↔ twoCopies.Factor x) ∧
      (fs.map (fun x => phi1 (restrictTo (slot (0 : Fin 2)) x))).eraseDups.length = 9 := by
  obtain ⟨h,g,len,size⟩ := twoCheck
  obtain ⟨nd,e⟩ := Census.exactEnumeration _ h
  exact ⟨Census.girthCorrect _ _ g,_,nd,len,e,size⟩

end SnarkRank.Ring.Two
