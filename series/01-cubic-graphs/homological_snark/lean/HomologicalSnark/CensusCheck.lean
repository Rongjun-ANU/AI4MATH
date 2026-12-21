import HomologicalSnark.BinarySubspaces
import HomologicalSnark.CensusData

/-! Verification of subspace witnesses and completeness under extension.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CensusCheck
open BinarySubspaces CensusData

abbrev Table := Array (Array Row)
def rows (T : Table) (d : Nat) : Array Row := T[d]?.getD #[]
def codes (T : Table) (d : Nat) := (rows T d).toList.map Prod.fst

private def independentB : List V → Bool
  | [] => true
  | a :: vs => !(sums vs).contains a && independentB vs

private theorem independentB_iff (vs : List V) : independentB vs = true ↔ Independent vs := by
  induction vs with
  | nil => simp [independentB, Independent]
  | cons a vs ih => simp [independentB, Independent, ih]

private def search (r : Array Row) (x : Code) : Nat → Nat → Nat → Nat
  | 0, _, _ => r.size
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      let v := (r[mid]?.getD (0,[])).1
      if x = v then mid else if x < v then search r x fuel lo mid else search r x fuel (mid+1) hi
    else r.size

private def found (r : Array Row) (x : Code) : Bool :=
  let i := search r x 12 0 r.size
  if h : i < r.size then r[i].1 == x else false

private theorem found_mem {r : Array Row} {x : Code} (h : found r x = true) :
    x ∈ r.toList.map Prod.fst := by
  unfold found at h
  dsimp only at h
  split at h
  next hi =>
    exact List.mem_map.mpr ⟨_, Array.mem_toList_iff.mpr (Array.getElem_mem hi), eq_of_beq h⟩
  next => contradiction

def checkRow (T : Table) (pool : Code) (d i : Nat) : Bool :=
  let (s,vs) := ((rows T d)[i]?).getD (0,[])
  vs.length == d && independentB vs && (sums vs).all (has pool) && mask (sums vs) == s &&
    (d == 6 || (children pool s).all (found (rows T (d+1))))

def Valid (T : Table) (pool : Code) : Prop :=
  ∀ d, d < 7 → ∀ i, i < (rows T d).size → checkRow T pool d i = true

private theorem row_spec {T : Table} {pool : Code} (good : Valid T pool) {d : Nat} (hd : d < 7)
    {s : Code} (h : s ∈ codes T d) : IsSubspaceOfDim pool s d ∧
    (d < 6 → ∀ t ∈ children pool s, t ∈ codes T (d+1)) := by
  obtain ⟨entry,he,eq⟩ := List.mem_map.mp h
  obtain ⟨i,hi,atI⟩ := List.getElem_of_mem he
  have bound : i < (rows T d).size := by simpa using hi
  have hit : (rows T d)[i]? = some entry := by
    rw [Array.getElem?_eq_getElem bound]
    simpa using atI
  have checked := good d hd i bound
  obtain ⟨v,vs⟩ := entry
  change v = s at eq
  subst v
  simp only [checkRow, hit, Option.getD_some, Bool.and_eq_true, beq_iff_eq, independentB_iff,
    List.all_eq_true, Bool.or_eq_true] at checked
  obtain ⟨⟨⟨⟨len,ind⟩,allowed⟩,bits⟩,next⟩ := checked
  refine ⟨⟨vs,len,ind,allowed,bits.symm⟩, ?_⟩
  intro small x hx
  have go := next.resolve_left (by omega)
  exact found_mem (go x hx)

theorem exact_codes {T : Table} {pool : Code} (good : Valid T pool)
    (initial : mask [0] ∈ codes T 0) (zero : has pool 0 = true) (d : Nat) (hd : d < 7) (s : Code) :
    s ∈ codes T d ↔ IsSubspaceOfDim pool s d := by
  refine ⟨fun h => (row_spec good hd h).1, ?_⟩
  rw [← mem_layer pool zero d s]
  induction d generalizing s with
  | zero => intro h; exact (List.mem_singleton.mp h) ▸ initial
  | succ d ih =>
    intro h
    obtain ⟨p,hp,hc⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp h)
    exact (row_spec good (by omega) (ih (by omega) p hp)).2 (by omega) s hc

def checkBlock (T : Table) (pool : Code) (d b : Nat) : Bool :=
  (List.range (min 16 ((rows T d).size - 16*b))).all fun j => checkRow T pool d (16*b+j)

def Blocks (T : Table) (pool : Code) (d bound : Nat) : Prop :=
  ∀ b, b < bound → checkBlock T pool d b = true

theorem noBlocks (T : Table) (pool : Code) (d : Nat) : Blocks T pool d 0 :=
  fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem moreBlocks (prev : Blocks T pool d bound) (h : checkBlock T pool d bound = true) :
    Blocks T pool d (bound+1) := by
  intro b hb
  by_cases eq : b = bound
  · exact eq ▸ h
  · exact prev b (by omega)

theorem checkedIndex {T : Table} {pool : Code} (checks : Blocks T pool d n)
    (size : (rows T d).size ≤ 16*n) (i : Nat) (hi : i < (rows T d).size) :
    checkRow T pool d i = true := by
  have part := checks (i/16) (by omega)
  have off : i%16 < min 16 ((rows T d).size - 16*(i/16)) := by omega
  have h := List.all_eq_true.mp part (i%16) (List.mem_range.mpr off)
  have eq : 16*(i/16)+i%16 = i := by omega
  simpa only [eq] using h

end HomologicalSnark.CensusCheck
