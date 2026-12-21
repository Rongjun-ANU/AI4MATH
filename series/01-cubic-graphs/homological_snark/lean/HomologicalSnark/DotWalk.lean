import HomologicalSnark.DotGraph

/-! A separating isomorphism invariant for the dot products in Table 2.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Dots

def neigh (G : Graph) (v : Nat) : List Nat :=
  (darts G.edges).filterMap fun e => if e.1 = v then some e.2 else none

def walks (G : Graph) : Nat → Nat → Nat → Nat
  | 0,v,u => if v = u then 1 else 0
  | k+1,v,u => ((neigh G v).map fun w => walks G k w u).sum

/-- Sum of the squares of the numbers of length-nine closed walks based
at individual vertices. -/
def invariant (G : Graph) := (G.nodes.map fun v => (walks G 9 v v)^2).sum

variable {G H : Graph} {f : Nat → Nat}

private theorem neigh_valid (g : Good G) (v w) (h : w ∈ neigh G v) : w < G.n := by
  obtain ⟨e,he,hw⟩ := List.mem_filterMap.mp h
  split at hw
  · cases hw
    exact (g e he).2
  contradiction

private theorem neigh_perm (r : Relabel G H f) (v) (hv : v < G.n) :
    ((neigh G v).map f).Perm (neigh H (f v)) := by
  unfold neigh
  have eq := r.edges.filterMap (fun e => if e.1 = f v then some e.2 else none)
  rw [List.filterMap_map] at eq
  refine List.Perm.trans ?_ eq
  have b := r.good
  unfold Good at b
  generalize darts G.edges = ds at b ⊢
  induction ds with
  | nil => exact .refl _
  | cons e ds ih =>
    have inj : f e.1 = f v ↔ e.1 = v :=
      ⟨r.inj (b e List.mem_cons_self).1 hv,congrArg f⟩
    have h := ih (fun d hd => b d (List.mem_cons_of_mem e hd))
    by_cases t : e.1 = v
    · simp only [List.filterMap_cons,Function.comp_apply,send,t,ite_true,List.map_cons]
      exact h.cons _
    simp only [List.filterMap_cons,Function.comp_apply,send,inj,t,ite_false]
    exact h

private theorem walks_map (r : Relabel G H f) (k v u : Nat) (hv : v < G.n) (hu : u < G.n) :
    walks G k v u = walks H k (f v) (f u) := by
  induction k generalizing v with
  | zero =>
    simp only [walks,show f v = f u ↔ v = u from ⟨r.inj hv hu,congrArg f⟩]
  | succ k ih =>
    rw [walks,walks,← ((neigh_perm r v hv).map (fun w => walks H k w (f u))).sum_nat,
      List.map_map]
    exact congrArg List.sum (List.map_congr_left fun w hw =>
      ih w (neigh_valid r.good v w hw))

theorem Iso.invariant_eq (i : Iso G H) : invariant G = invariant H := by
  induction i with
  | @relabel G H f r =>
    unfold invariant
    rw [← (r.vertices.map (fun w => (walks H 9 w w)^2)).sum_nat,List.map_map]
    exact congrArg List.sum (List.map_congr_left fun v hv =>
      congrArg (· ^ 2) (walks_map r 9 v v (List.mem_range.mp hv) (List.mem_range.mp hv)))
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ab bc => exact ab.trans bc

/- All start vertices can be counted at once. Each coordinate fits
in a sixteen-bit block since 3^9 < 65536. -/
private def base := 65536

private theorem pos : 0 < base := by decide

private def poly (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => poly c n + c n * base^n

private theorem poly_zero (n : Nat) (c : Nat → Nat) (z : ∀ i, i < n → c i = 0) :
    poly c n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [poly,z n (by omega),ih (fun i hi => z i (by omega))]

private theorem poly_one (n v : Nat) (h : v < n) :
    poly (fun u => if v = u then 1 else 0) n = base^v := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [poly]
    by_cases t : v = n
    · subst v
      rw [poly_zero n _ (fun i hi => ite_eq_right (by omega))]
      simp
    simp [t,ih (by omega)]

private theorem poly_add (a b : Nat → Nat) (n) :
    poly (fun i => a i + b i) n = poly a n + poly b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [poly,poly,poly,ih,Nat.add_mul]; omega

private theorem poly_sum (a : Nat → Nat → Nat) (xs : List Nat) (n : Nat) :
    poly (fun i => (xs.map fun x => a x i).sum) n =
      (xs.map fun x => poly (a x) n).sum := by
  induction xs with
  | nil => exact poly_zero _ _ (by simp)
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [poly_add _ (fun i => (xs.map fun y => a y i).sum),ih]

private theorem poly_lt (c : Nat → Nat) (h : ∀ i, c i < base) (n : Nat) :
    poly c n < base^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have l := Nat.mul_le_mul_right (base^n) (h n)
    rw [Nat.succ_mul] at l
    rw [poly,Nat.pow_succ,Nat.mul_comm _ base]
    omega

private theorem digit (c : Nat → Nat) (h : ∀ i, c i < base) (n v : Nat) (hv : v < n) :
    poly c n / base^v % base = c v := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [poly]
    by_cases t : v = n
    · subst v
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos pos),Nat.div_eq_of_lt (poly_lt c h n),
        Nat.zero_add,Nat.mod_eq_of_lt (h _)]
    have eq : c n * base^n = c n * base^(n-v-1) * base * base^v := by
      rw [Nat.mul_assoc _ base,Nat.mul_assoc,Nat.mul_comm base (base^v),
        ← Nat.pow_succ,← Nat.pow_add,show n-v-1+v.succ = n by omega]
    rw [eq,Nat.add_mul_div_right _ _ (Nat.pow_pos pos),Nat.add_mul_mod_self_right]
    exact ih (by omega)

def cubicTest (G : Graph) := G.nodes.all fun v => (neigh G v).length == 3

private theorem walk_bound (good : Good G) (cubic : cubicTest G = true)
    (k v u : Nat) (hv : v < G.n) : walks G k v u ≤ 3^k := by
  induction k generalizing v with
  | zero => simp [walks]; split <;> decide
  | succ k ih =>
    have len := beq_iff_eq.mp (List.all_eq_true.mp cubic v (List.mem_range.mpr hv))
    have b (w) (hw : w ∈ neigh G v) := ih w (neigh_valid good v w hw)
    rw [walks,Nat.pow_succ]
    generalize neigh G v = ns at len b ⊢
    have sum (l : List Nat) (bound : ∀ w ∈ l, walks G k w u ≤ 3^k) :
        (l.map fun w => walks G k w u).sum ≤ 3^k*l.length := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
        have t := bound x List.mem_cons_self
        have z := ih (fun w hw => bound w (List.mem_cons_of_mem _ hw))
        omega
    simpa only [len] using sum ns b

private def walkRows (G : Graph) : Nat → List Nat
  | 0 => G.nodes.map fun v => base^v
  | k+1 =>
    let prev := walkRows G k
    G.nodes.map fun v => ((neigh G v).map fun w => prev[w]!).sum

private theorem read_node (f : Nat → Nat) {v} (hv : v < G.n) :
    (G.nodes.map f)[v]! = f v := by
  unfold Graph.nodes
  rw [getElem!_pos _ _ (by simpa),List.getElem_map,List.getElem_range]

private theorem rows_eq (good : Good G) (k v : Nat) (hv : v < G.n) :
    (walkRows G k)[v]! = poly (walks G k v) G.n := by
  induction k generalizing v with
  | zero =>
    rw [walkRows,read_node _ hv]
    exact (poly_one G.n v hv).symm
  | succ k ih =>
    simp only [walkRows]
    rw [read_node _ hv]
    change _ = poly (fun i => ((neigh G v).map fun w => walks G k w i).sum) G.n
    rw [poly_sum (walks G k)]
    exact congrArg List.sum (List.map_congr_left fun w hw =>
      ih w (neigh_valid good v w hw))

def fastInvariant (G : Graph) :=
  let prev := walkRows G 9
  (G.nodes.map fun v => ((prev[v]! / base^v) % base)^2).sum

theorem fast_eq (good : Good G) (cubic : cubicTest G = true) :
    fastInvariant G = invariant G := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  have h := List.mem_range.mp hv
  rw [rows_eq good 9 v h,digit _ (fun i =>
    Nat.lt_of_le_of_lt (walk_bound good cubic 9 v i h) (by decide : 3^9 < base)) _ _ h]

end HomologicalSnark.Dots
