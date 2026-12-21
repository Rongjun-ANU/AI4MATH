/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Action
import JFlat.Profiles
import JFlat.Supports

/-! Everything that the closed and middle evaluation laws must supply can
be stated using functions on color indices with values in a field. No
encoded column or binary Gram entry occurs in these hypotheses. -/
namespace JFlat.Disk.Roots
noncomputable section

variable {K : Type} [Field K] (r : Roots K) {A B : Boundary} {n : ℕ}

def scalar (n : ℕ) (x y : ℕ → K) : K := ((List.range n).map fun i => x i * y i).sum

theorem full_eq {a b : Column} (h : a.entries.size = n) :
    r.full a b = scalar n (r.entries a) (r.entries b) := by
  unfold full scalar entries
  congr 1
  apply List.ext_getElem
  · simp [h]
  intro i hi hj
  have p : i < a.entries.size := by simpa using hi
  rw [List.getElem_map,List.getElem_map,List.getElem_zipIdx,List.getElem_range]
  simp [getElem!_pos a.entries i p]

theorem compatible {a b : Column} (ha : clean n a) (hb : clean n b) : valid a b := by
  refine ⟨congrArg Column.support ha.2.1,?_⟩
  rintro ⟨x,i⟩ hi
  obtain ⟨_,bound,eq⟩ := List.mem_zipIdx hi
  have h : i < a.entries.size := by simpa using bound
  have hx : x = a.entries[i]! := by simpa [getElem!_pos a.entries i h] using eq
  change x < 4 ∧ i < b.entries.size ∧ b.entries[i]! < 4
  rw [hx,hb.1,← ha.1]
  exact ⟨ha.2.2 i,h,hb.2.2 i⟩

/-- Only coordinates with indices less than n participate. The same
ordinary element can be represented by different homogeneous lifts. -/
structure Evaluation (A : Boundary) (n : ℕ) (K : Type) [Field K] where
  represents : A.Free → ℤ → (ℕ → K) → Prop
  congr : ∀ {x d u v}, represents x d u → (∀ i < n, u i = v i) → represents x d v
  closed : ∀ {x y d e u v}, represents x d u → represents y e v →
    ∃ q : ℕ →₀ F, Homogeneous q (d+e) ∧
      scalar n u v = (if unitValue q = 0 then 0 else 1) ∧
      A.testing y (A.classOf x) = q 0

def law (X : Evaluation A n K) : r.Law A where
  represents x a := clean n a ∧ X.represents x a.degree (r.entries a)
  entries a b := compatible a.1 b.1
  closed := by
    intro x y a b p q
    simp only [r.full_eq (a:=a) (b:=b) p.1.1]
    exact X.closed p.2 q.2

def valueSum (e : Expression) (c : Paint) :=
  (e.terms.map fun u => r.fieldValue u.dots (sewn u.path c)).sum

theorem expression (e : Expression) (c : Paint) :
    e.value c < 4 ∧ r.val (e.value c) = r.valueSum e c := by
  have go (l : List Word) (z : ℕ) (hz : z < 4) :
      let v := l.foldl (fun t u => t ^^^ u.value c) z
      v < 4 ∧ r.val v = r.val z + (l.map fun u => r.fieldValue u.dots (sewn u.path c)).sum := by
    induction l generalizing z with
    | nil => simp [hz]
    | cons u l ih =>
      have smallU : u.value c < 4 := by
        unfold Word.value
        split
        · decide
        · exact root_lt _
      have a := r.add hz smallU
      simpa only [List.foldl_cons,List.map_cons,List.sum_cons,a.2,r.weight,add_assoc] using
        ih _ a.1
  simpa only [show r.val 0 = 0 from rfl,zero_add,Expression.value,valueSum] using go e.terms 0 (by decide)

def coordinates (t : Frame) (j : ℕ) (e : Expression) (i : ℕ) : K :=
  r.valueSum e (t.input.colors[j]!)[i]!

theorem observe (t : Frame) (j : ℕ) (e : Expression) :
    clean t.input.colors[j]!.size (t.observe j e) ∧
    ∀ i < t.input.colors[j]!.size, r.entries (t.observe j e) i = r.coordinates t j e i := by
  have h (i : ℕ) (hi : i < t.input.colors[j]!.size) :
      (t.observe j e).entries[i]! = e.value (t.input.colors[j]!)[i]! := by
    change (t.input.colors[j]!.map e.value)[i]! = _
    rw [getElem!_pos _ _ (by simpa using hi),Array.getElem_map,getElem!_pos t.input.colors[j]! i hi]
  have size : (t.observe j e).entries.size = t.input.colors[j]!.size := Array.size_map
  refine ⟨⟨size,rfl,?_⟩,?_⟩
  · intro i
    by_cases hi : i < t.input.colors[j]!.size
    · rw [h i hi]
      exact (r.expression e _).1
    · rw [getElem!_neg _ _ (by rw [size]; exact hi)]
      decide
  · intro i hi
    unfold entries coordinates
    rw [h i hi,(r.expression e _).2]

/-- An attachment law refers to the unencoded disk sum, all matching
exterior colorings, and, only in the enlarged case, the chosen lift. -/
structure Glue (D : Saddle A B) (t : Frame) (j : ℕ) (lift : Bool)
    (X : Evaluation A t.input.colors[j]!.size K)
    (Y : Evaluation B t.input.colors[(j+1)%4]!.size K) : Prop where
  disk : ∀ u : Word, Assembly t.input.web[j]! u.path →
    u.dots ∈ dots (u.path.countP fun z => z.r.length == 2) →
    ∃ x, X.represents x u.deg (fun i => r.fieldValue u.dots (sewn u.path (t.input.colors[j]!)[i]!))
  push : ∀ x d v, X.represents x d v →
    Y.represents (D.onFree x) (d + shift[j]!) (r.action t.input j v)
  divided : lift = true → ∃ x, X.represents x (t.original j 127).deg
    (r.coordinates t j (t.original j 127))

variable {r} {D : Saddle A B} {t : Frame} {j : ℕ} {lift : Bool}
    {X : Evaluation A t.input.colors[j]!.size K}
    {Y : Evaluation B t.input.colors[(j+1)%4]!.size K}

theorem Glue.rules (h : r.Glue D t j lift X Y) (cert : Interface.check t j = true) :
    Rules D (r.law X).character (r.law Y).character Assembly t j lift where
  disk := by
    intro u a b
    obtain ⟨x,e⟩ := h.disk u a b
    let v : Expression := ⟨[u],false⟩
    obtain ⟨c,g⟩ := r.observe t j v
    refine ⟨x,c,?_⟩
    have d : (t.observe j v).degree = u.deg := by simp [Frame.observe,column,Expression.deg,v]
    change X.represents x (t.observe j v).degree (r.entries (t.observe j v))
    rw [d]
    apply X.congr e
    intro i hi
    rw [g i hi]
    simp [coordinates,valueSum,v]
  motion := by
    intro x v hv
    obtain ⟨c,p⟩ := hv
    obtain ⟨c',d,g⟩ := r.saddle_action cert c
    refine ⟨c',?_⟩
    rw [d]
    exact Y.congr (h.push _ _ _ p) (fun i hi => (g i hi).symm)
  divided := by
    intro a
    obtain ⟨x,p⟩ := h.divided a
    obtain ⟨c,g⟩ := r.observe t j (t.original j 127)
    exact ⟨x,c,X.congr p (fun i hi => (g i hi).symm)⟩

structure RealizesField (r : Roots K) (D : Diagram) (t : Frame) (lift : Bool) where
  x : Evaluation D.L0 t.input.colors[0]!.size K
  y : Evaluation D.L1 t.input.colors[1]!.size K
  z : Evaluation D.K0 t.input.colors[2]!.size K
  w : Evaluation D.K1 t.input.colors[3]!.size K
  a : r.Glue D.a t 0 lift x y
  b : r.Glue D.b t 1 false y z
  c : r.Glue D.c t 2 false z w
  d : r.Glue D.d t 3 false w x

def RealizesField.geometric {D : Diagram} (h : r.RealizesField D t lift)
    (cert : Interface.allFour t = true) : Geometric D t lift := by
  simp only [Interface.allFour,Bool.and_eq_true] at cert
  exact ⟨Assembly,assembly_collars,(r.law h.x).character,(r.law h.y).character,
    (r.law h.z).character,(r.law h.w).character,h.a.rules cert.1.1.1,
    h.b.rules cert.1.1.2,h.c.rules cert.1.2,h.d.rules cert.2⟩

/-- Specialize the unencoded hypotheses to the frames returned by the two
rotation computations. No hypotheses on binary matrix entries are used. -/
theorem field_c30 {D : Diagram} (trace : cFrame = some t)
    (h : r.RealizesField D t false) (cap : Reductions D cDims) :
    D.Ordinary cDims cRanks cHom ∧
    HasProfile (h.geometric (Interface.c30 trace)) cProfile :=
  ⟨c30_ordinary trace (h.geometric (Interface.c30 trace)) cap,
    c30_degrees trace (h.geometric (Interface.c30 trace)) cap⟩

theorem field_w4 {D : Diagram} {raw u : Frame} (trace : wFrames = some (raw,t,u))
    (targets : Reduced D.L1 168 ∧ Reduced D.K0 72 ∧ Reduced D.K1 84) :
    (Generated D.L0 raw → ∀ h : r.RealizesField D t false,
      D.Ordinary wSmall wRanks wHom ∧
      HasProfile (h.geometric (Interface.w4 trace).2.1) wProfile) ∧
    (Reduced D.L0 180 → ∀ h : r.RealizesField D u true,
      D.Ordinary wDims wGeneric acyclic ∧
      HasProfile (h.geometric (Interface.w4 trace).2.2) emptyProfile) := by
  obtain ⟨z,eq,_⟩ := w4_certificate
  obtain ⟨small,large⟩ := w4_degrees trace targets
  constructor
  · intro gen h
    let g := h.geometric (Interface.w4 trace).2.1
    exact ⟨w4_sample trace g targets eq (raw_pullback trace eq gen),small gen g⟩
  · intro cap h
    let g := h.geometric (Interface.w4 trace).2.2
    exact ⟨w4_enlarged trace g ⟨cap,targets.1,targets.2.1,targets.2.2⟩,large cap g⟩

end
end JFlat.Disk.Roots
