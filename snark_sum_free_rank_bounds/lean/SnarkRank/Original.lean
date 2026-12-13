import SnarkRank.Agreement
import SnarkRank.LegacyMarks
import SnarkRank.LegacyEncoding
/-! Agreement with the original enumeration on lists and dense arrays.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search.Legacy
open HomologicalSnark Presentation Census
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {i n d m r s t v : Nat} {ker rp w xs : List Nat} {cs : Code}
  {b : Array Bool} {a : Entry} {f : Frame m} {fs : List (BitVec m)} {G : Presentation m}

variable {cols : List Nat} {q : Nat}

def accum (z : Nat × Nat) (c : Nat) :=
  (z.1 >>> 1,if z.1.testBit 0 then z.2 ^^^ c else z.2)

def Aligned (cols : List Nat) (i : Nat) (cs : Code) :=
  ∀ x, cols.foldl accum (x,0) = (x >>> i,act cs x)

theorem next (h : Aligned cols i cs) (v) :
    Aligned (cols ++ [v]) (i+1) ((i,v)::cs) := by
  intro x
  rw [List.foldl_append,h,List.foldl_cons,List.foldl_nil]
  simp only [accum,Nat.shiftRight_add,Nat.testBit_shiftRight,Nat.add_zero,act]
  cases x.testBit i <;> simp [Nat.xor_comm]

theorem zipped (h : State b i s ker rp cs w) :
    rp.zipIdx = rp.map (fun t => (t,act cs t)) := by
  apply List.ext_getElem (by simp)
  intro j l r
  have e := List.getElem_of_eq h.order (i:=j) (by simpa using r)
  rw [List.getElem_map,List.getElem_range] at e
  simp only [List.getElem_zipIdx,Nat.zero_add,List.getElem_map,e]

theorem lastSize (h : Aligned cols i cs) :
    (xs.map (image cols)).eraseDups.length = (images xs (act cs)).length := by
  have e : image cols = act cs := funext fun x => congrArg Prod.snd (h x)
  rw [e]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (eraseND _) (uniqueND _)).mpr
  intro y
  rw [List.mem_eraseDups,List.mem_map]
  exact memImages.symm

theorem extendEq (l : List Nat) (z : Nat) : l ++ l.map (· ^^^ z) = extend l z := by
  unfold extend
  congr 1
  exact List.map_congr_left fun _ _ => Nat.xor_comm .. 

theorem leafStep (d : Nat) (sm : ∀ z ∈ xs, z < 2^d) (least : Minimum xs q)
    (h : State (Dense.marks d xs) i s ker rp cs w) (al : Aligned cols i cs)
    (le : s ≤ q) (n : Nat) (final : i+n = d) :
    let vs := sizes xs (visit (Dense.marks d xs) q n i s ker rp cs w)
    leaves xs (Dense.marks d xs) q n (2^i) s ker rp cols = vs ∧ (s+n < q → vs = []) := by
  induction n generalizing i s ker rp cs w cols with
  | zero =>
    rw [Nat.add_zero] at final
    subst i
    have eq := Nat.le_antisymm le (h.rank sm least)
    subst s
    simp only [visit,leaves,beq_self_eq_true,ite_true,sizes,List.map_cons,List.map_nil,label,
      lastSize al]
    simp
  | succ n ih =>
    let bad := Dense.marks d xs
    let free := if s < q then visit bad q n (i+1) (s+1) ker (extend rp (2^i)) ((i,2^s)::cs) w else []
    let tail := fun t => if ker.any (fun k => bad[2^i ^^^ t ^^^ k]!) then [] else
      visit bad q n (i+1) s (extend ker (2^i ^^^ t)) rp ((i,act cs t)::cs) ((2^i ^^^ t)::w)
    have fin : i+1+n = d := by omega
    have first : (if s < q then
        leaves xs bad q n (2^(i+1)) (s+1) ker (extend rp (2^i)) (cols ++ [2^s]) else []) =
        sizes xs free ∧ (s+(n+1) < q → sizes xs free = []) := by
      unfold free
      split
      · rename_i lt
        have e := ih h.extendFree (next al _) lt fin
        exact ⟨e.1,fun p => e.2 (by omega)⟩
      exact ⟨rfl,fun _ => rfl⟩
    let z := fun t => if ker.any (fun k => bad[2^i ^^^ t ^^^ k]!) then [] else
      leaves xs bad q n (2^(i+1)) s (extend ker (2^i ^^^ t)) rp (cols ++ [act cs t])
    have one (t) (ht : t ∈ rp) :
        z t = sizes xs (tail t) ∧ (s+n < q → sizes xs (tail t) = []) := by
      unfold z tail
      split
      · exact ⟨rfl,fun _ => rfl⟩
      rename_i ok
      exact ih (h.extendDep ht (Bool.eq_false_iff.mpr ok)) (next al _) le fin
    have branches : rp.flatMap z = sizes xs (rp.flatMap tail) := by
      unfold sizes
      rw [List.map_flatMap]
      rw [List.flatMap_def,List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left (fun t ht => (one _ ht).1))
    have empty (p : s+n < q) : sizes xs (rp.flatMap tail) = [] := by
      rw [← branches]
      exact List.flatMap_eq_nil_iff.mpr fun t ht => (one _ ht).1.trans ((one _ ht).2 p)
    have app : sizes xs (free ++ rp.flatMap tail) = sizes xs free ++ sizes xs (rp.flatMap tail) :=
      List.map_append
    rw [visit,leaves]
    dsimp only
    rw [show 2 * 2^i = 2^(i+1) by rw [Nat.pow_succ,Nat.mul_comm],extendEq,h.len,
      zipped h,List.flatMap_map]
    simp only [extendEq]
    change (if q > s+n then _ else _ ++ rp.flatMap z) = sizes xs (free ++ rp.flatMap tail) ∧
      (s+(n+1) < q → sizes xs (free ++ rp.flatMap tail) = [])
    rw [app,first.1,branches]
    constructor
    · split
      · rename_i p; rw [empty p,List.append_nil]
      rfl
    · intro p
      rw [first.2 p,empty (by omega),List.append_nil]

theorem leafRoot (sm : ∀ z ∈ xs, z < 2^d) (least : Minimum xs r)
    (zero : (Dense.marks d xs)[0]! = false) (le : q ≤ r) :
    leaves xs (Dense.marks d xs) q d 1 0 [0] [0] [] =
      sizes xs (run d q (Dense.marks d xs)) := by
  have l : Minimum xs q := fun _ _ lg bg ok => Nat.le_trans le (least _ _ lg bg ok)
  exact (leafStep d sm l (initial zero) (cols:=[]) (by intro x; simp [act]) (Nat.zero_le _) d
    (Nat.zero_add _)).1

variable {nf av cnt : Nat} {dist : Histogram}

theorem originalSearch (sm : ∀ z ∈ xs, z < 2^d) (p : Stats xs d av r cnt dist)
    (fuel q : Nat) (le : q ≤ r) (stop : r < q+fuel) :
    search xs (Dense.marks d xs) d fuel q = (r,cnt,dist) := by
  induction fuel generalizing q with
  | zero => omega
  | succ fuel ih =>
    rw [search]
    rw [leafRoot sm p.least p.zero le]
    by_cases e : q = r
    · subst q
      have someLeaf := (accepted p.success).someEntry
      have ne := List.isEmpty_eq_false_iff_exists_mem.mpr someLeaf
      have notNil : (sizes xs (run d r (Dense.marks d xs))).isEmpty = false := by
        simpa only [sizes,List.isEmpty_map] using ne
      rw [notNil,ite_eq_right (by decide)]
      change (_,_,hist _) = _
      rw [p.distribution]
      simp only [sizes,List.length_map,p.count]
    · have empty : run d q (Dense.marks d xs) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        have u : Final (Dense.marks d xs) d q a := by
          simpa only [Nat.zero_add] using
            (visitState (n:=d) (a:=a) (initial p.zero) (Nat.zero_le q) ha).1
        obtain ⟨s,limit,k,st⟩ := u.reached
        have low := st.rank sm p.least
        omega
      rw [empty]
      exact ih _ (by omega) (by omega)

/-- Literal equation for Census.census, including the original row
insertion order, Boolean arrays, early cutoff and histogram. -/
theorem originalCensus (encoding : Encoding G d f) (ok : factorsOK G)
    (result : ExactRow G d nf av r cnt dist) (rd : r ≤ d) :
    census G = (d,nf,av,r,cnt,dist) := by
  obtain ⟨nd,e⟩ := exactEnumeration G ok
  have p := stats encoding.fr e result
  have sm := encoding.fr.small
  have len : (enumerateFactors G.stars).length = nf := by
    obtain ⟨_,_,vs,nd',es,eq,_⟩ := result
    exact ((List.perm_ext_iff_of_nodup nd nd').mpr (fun x => (e x).trans (es x).symm)).length_eq.trans eq
  have marks := forbidden_eq_marks d _ sm
  have num := forbidden_count d _ sm p.zero
  rw [marks] at num
  have z := originalSearch sm p d 1 result.1.1 (by omega)
  unfold census
  dsimp only
  have coords := encoding.coords
  dsimp only at coords
  rw [encoding.len,coords,marks,p.zero,ite_eq_right (by decide),num,p.number,z,List.length_map,len]

end SnarkRank.Search.Legacy
