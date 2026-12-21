import SnarkRank.Census

/-! Correctness of the simple-cycle search in Table 1.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/

namespace SnarkRank.Census
open HomologicalSnark
variable {m : Nat}

/-- The vertex at position i is incident with the three listed edge indices. -/
def vertexEdges (G : Presentation m) := G.stars.map incident

def Adjacent (G : Presentation m) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ hi : i < (vertexEdges G).length, ∃ hj : j < (vertexEdges G).length,
    ∃ e ∈ (vertexEdges G)[i], e ∈ (vertexEdges G)[j]

private theorem Adjacent.bounds {G : Presentation m} {i j : Nat} (h : Adjacent G i j) :
    i < (vertexEdges G).length ∧ j < (vertexEdges G).length := by
  obtain ⟨_,hi,hj,_⟩ := h
  exact ⟨hi,hj⟩

/-- Traverse the intermediate vertices in order, then return to start. -/
def Closes (G : Presentation m) (start : Nat) : Nat → List Nat → Prop
  | v, [] => Adjacent G v start
  | v, w :: ws => Adjacent G v w ∧ Closes G start w ws

def SimpleCycle (G : Presentation m) (n : Nat) : Prop :=
  3 ≤ n ∧ ∃ i t, (i :: t).length = n ∧ (i :: t).Nodup ∧ Closes G i i t

def HasGirth (G : Presentation m) (g : Nat) : Prop :=
  SimpleCycle G g ∧ ∀ n, SimpleCycle G n → g ≤ n

private def row (ss : List (List Nat)) (s : List Nat) :=
  ss.zipIdx.filterMap fun p =>
    if p.1 != s && s.any p.1.contains then some p.2 else none

private def table (G : Presentation m) :=
  ((vertexEdges G).map (row (vertexEdges G))).toArray

private theorem tableSize (G : Presentation m) :
    (table G).size = (vertexEdges G).length := by simp [table]

private theorem entry (ss : List (List Nat)) (s : List Nat) (j : Nat) :
    j ∈ row ss s ↔ ∃ hj : j < ss.length, ss[j] ≠ s ∧ ∃ e ∈ s, e ∈ ss[j] := by
  rw [row,List.mem_filterMap]
  constructor
  · rintro ⟨p,hp,eq⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zipIdx,Nat.zero_add] at eq
    split at eq
    · rename_i h
      have e : k = j := Option.some.inj eq
      subst j
      exact ⟨by simpa using hk,by
        simpa only [Bool.and_eq_true,bne_iff_ne,List.any_eq_true,List.contains_iff_mem] using h⟩
    · contradiction
  · rintro ⟨hj,ne,e,hs,he⟩
    refine ⟨(ss[j],j),?_,?_⟩
    · exact List.mem_iff_getElem.mpr ⟨j,by simpa using hj,by simp⟩
    · simp only [Bool.and_eq_true,bne_iff_ne,List.any_eq_true,List.contains_iff_mem]
      rw [ite_eq_left ⟨ne,e,hs,he⟩]

private theorem tableEntry (G : Presentation m) {i : Nat} (hi : i < (vertexEdges G).length) :
    (table G)[i]! = row (vertexEdges G) (vertexEdges G)[i] := by
  have h : i < (table G).size := by rwa [tableSize]
  rw [getElem!_pos (table G) i h]
  simp [table]

private theorem countShared (ss : List (List Nat)) {s t : List Nat} {e : Nat}
    (ne : t ≠ s) (hs : e ∈ s) (ht : e ∈ t) :
    ss.count s + ss.count t ≤ ss.flatten.count e := by
  induction ss with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatten_cons,List.count_append]
    by_cases a : x = s
    · subst x
      rw [List.count_cons_self,List.count_cons_of_ne (Ne.symm ne)]
      have := List.count_pos_iff.mpr hs
      omega
    rw [List.count_cons_of_ne a]
    by_cases b : x = t
    · subst x
      rw [List.count_cons_self]
      have := List.count_pos_iff.mpr ht
      omega
    rw [List.count_cons_of_ne b]
    omega

/-- The executable excludes an equal incidence list. Such a list cannot
occur at two vertices. An edge shared with any neighbour would then have
at least three incidences, contradicting the degree check on edges. -/
private theorem distinctRows (G : Presentation m)
    (twice : ∀ e < m, (vertexEdges G).flatten.count e = 2)
    (degree : ∀ i < (vertexEdges G).length, (table G)[i]!.length = 3) :
    (vertexEdges G).Nodup := by
  apply List.nodup_iff_count.mpr
  intro s
  by_cases hs : s ∈ vertexEdges G
  · obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hs
    have deg := degree i hi
    rw [tableEntry G hi,eq] at deg
    obtain ⟨j,hj⟩ := List.length_pos_iff_exists_mem.mp (by omega :
      0 < (row (vertexEdges G) s).length)
    obtain ⟨lt,ne,e,es,et⟩ := (entry _ _ _).mp hj
    have em : e < m := by
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs
      simp [incident] at es
      rcases es with rfl|rfl|rfl <;> omega
    have bound := countShared (vertexEdges G) ne es et
    have pos := List.count_pos_iff.mpr (List.getElem_mem lt)
    rw [twice e em] at bound
    omega
  · rw [List.count_eq_zero.mpr hs]; decide

private theorem adjacent_iff (G : Presentation m) (nd : (vertexEdges G).Nodup)
    {i : Nat} (hi : i < (vertexEdges G).length) (j : Nat) :
    j ∈ (table G)[i]! ↔ Adjacent G i j := by
  rw [tableEntry G hi, entry]
  constructor
  · rintro ⟨hj,ne,e,he,hj'⟩
    exact ⟨fun h => ne (nd.getElem_inj.mpr h.symm),hi,hj,e,he,hj'⟩
  · rintro ⟨ne,_,hj,e,he,hj'⟩
    exact ⟨hj,fun h => ne (nd.getElem_inj.mp h).symm,e,he,hj'⟩

/-- A successful search supplies exactly the requested number of fresh
vertices. The last edge returns to the start without adding a vertex. -/
private theorem circuit_iff (G : Presentation m) (nd : (vertexEdges G).Nodup)
    (start n v : Nat) (used : List Nat) (hv : v < (vertexEdges G).length) :
    circuit (table G) start n v used = true ↔
      ∃ ws : List Nat, ws.length = n ∧ ws.Nodup ∧
        (∀ w ∈ ws, w ∉ used) ∧ Closes G start v ws := by
  induction n generalizing v used with
  | zero =>
    simp [circuit,adjacent_iff G nd hv,Closes]
  | succ n ih =>
    rw [circuit,List.any_eq_true]
    constructor
    · rintro ⟨w,edge,h⟩
      have adj := (adjacent_iff G nd hv w).mp edge
      obtain ⟨fresh,rest⟩ := (Bool.and_eq_true _ _).mp h
      have hw : w ∉ used := by simpa using fresh
      obtain ⟨ws,len,simple,avoid,path⟩ := (ih w (w::used) adj.bounds.2).mp rest
      refine ⟨w::ws,by simp [len],List.nodup_cons.mpr ⟨?_,simple⟩,?_,adj,path⟩
      · intro h
        exact avoid w h (by simp)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|h
        · exact hw
        · exact fun mem => avoid x h (List.mem_cons_of_mem _ mem)
    · rintro ⟨ws,len,simple,avoid,path⟩
      cases ws with
      | nil => simp at len
      | cons w ws =>
        obtain ⟨nw,simple⟩ := List.nodup_cons.mp simple
        have adj := path.1
        refine ⟨w,(adjacent_iff G nd hv w).mpr adj,(Bool.and_eq_true _ _).mpr ⟨?_,?_⟩⟩
        · simpa using avoid w (by simp)
        · apply (ih w (w::used) adj.bounds.2).mpr
          refine ⟨ws, by simpa using len, simple, ?_, path.2⟩
          intro x hx mem
          rcases List.mem_cons.mp mem with rfl|h
          · exact nw hx
          · exact avoid x (List.mem_cons_of_mem _ hx) h

private def found (G : Presentation m) (n : Nat) :=
  (List.range (table G).size).any fun i => circuit (table G) i (n-1) i [i]

private theorem found_iff (G : Presentation m) (nd : (vertexEdges G).Nodup)
    (n : Nat) (hn : 3 ≤ n) : found G n = true ↔ SimpleCycle G n := by
  rw [found,List.any_eq_true,tableSize]
  constructor
  · rintro ⟨i,hi,h⟩
    obtain ⟨ws,len,simple,avoid,path⟩ :=
      (circuit_iff G nd i _ i _ (List.mem_range.mp hi)).mp h
    refine ⟨hn,i,ws,?_,List.nodup_cons.mpr ⟨fun hi => avoid i hi (by simp),simple⟩,path⟩
    rw [List.length_cons]; omega
  · rintro ⟨_,i,ws,len,simple,path⟩
    have hi : i < (vertexEdges G).length := by
      cases ws with
      | nil => exact (Adjacent.bounds path).1
      | cons => exact (Adjacent.bounds path.1).1
    obtain ⟨fresh,simple⟩ := List.nodup_cons.mp simple
    refine ⟨i,List.mem_range.mpr hi,(circuit_iff G nd i _ i _ hi).mpr
      ⟨ws,?_,simple,?_,path⟩⟩
    · rw [List.length_cons] at len; omega
    · intro x hx h
      exact fresh ((List.mem_singleton.mp h) ▸ hx)

/-- The reported value is attained by a simple cycle and is a lower bound
on the length of every simple cycle in the input star presentation. -/
theorem girthCorrect (G : Presentation m) (g : Nat) (ok : simpleGirth G g = true) :
    HasGirth G g := by
  change ((((((vertexEdges G).all (fun s => decide s.Nodup) &&
    (List.range m).all (fun i => (vertexEdges G).flatten.count i == 2)) &&
    (table G).all (fun a => a.length == 3)) && 3 ≤ g) && found G g) &&
    !((List.range (g-3)).any fun j => found G (j+3))) = true at ok
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,List.all_eq_true,
    Array.all_eq_true,beq_iff_eq,List.mem_range,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨_,twice⟩,degree⟩,hg⟩,yes⟩,no⟩ := ok
  have nd := distinctRows G twice (by
    intro i hi
    have lt : i < (table G).size := by rwa [tableSize]
    rw [getElem!_pos (table G) i lt]
    exact degree i lt)
  refine ⟨(found_iff G nd g hg).mp yes, ?_⟩
  intro n hn
  have low := hn.1
  by_cases h : g ≤ n
  · exact h
  · apply False.elim
    apply no (n-3) (by omega)
    rw [Nat.sub_add_cancel low]
    exact (found_iff G nd n low).mpr hn

end SnarkRank.Census
