import SnarkRank.PackedRows
/-! Kernel evaluation of the binary census.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search.Packed
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {i j d s n x y z b t r : Nat}

open HomologicalSnark Presentation Census
variable {m nf av cnt : Nat} {f : Frame m} {G : Presentation m} {dist : Histogram}

/-- Check each bin against the complete multiset of image sizes.
Sortedness and both inclusions identify the exact ordered support. -/
theorem bins (xs ys : List Nat) (ord : ys.Pairwise (· ≤ ·))
    (nd : ys.Nodup) (h : xs.all ys.contains) (k : ys.all xs.contains) :
    xs.eraseDups.mergeSort = ys := by
  simp only [List.all_eq_true,List.contains_iff_mem] at h k
  have p := (List.perm_ext_iff_of_nodup (eraseND xs) nd).mpr
    (fun x => by rw [List.mem_eraseDups]; exact ⟨h x,k x⟩)
  let le := fun x y : Nat => decide (x ≤ y)
  have q : (xs.eraseDups.mergeSort le).Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort (le:=le) (by simp [le]; omega) (by simp [le]; omega) _
  exact List.Perm.eq_of_pairwise (fun a b _ _ => by simp [le]; omega) q
    (by simpa only [le,decide_eq_true_eq] using ord) ((List.mergeSort_perm _ le).trans p)

theorem finish (ys : List Nat) (vs : List (Nat × Nat)) (d n r b : Nat)
    (ord : ys.Pairwise (· ≤ ·)) (nd : ys.Nodup)
    (chk : (let ns := vs.map Prod.snd
            (!b.testBit 0 && !vs.isEmpty && vs.all (fun p => p.1 == r) &&
              ns.all ys.contains && ys.all ns.contains &&
              ((d,n,weight d (goodMask d b),r,vs.length,ys.map fun u => (u,ns.count u)) ==
                (d,nf,av,r,cnt,dist)))) = true) :
    summarize d n r b vs = (d,nf,av,r,cnt,dist) := by
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at chk
  obtain ⟨⟨⟨⟨⟨zero,ne⟩,all⟩,h⟩,k⟩,eq⟩ := chk
  simp only [summarize,zero,ne,all,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false,
    hist,bins _ _ ord nd h k]
  exact eq

/-- Rank-by-rank search. The stopping bound is the dimension of the
factor span. No target rank or multiplicity is supplied. -/
def scan (d n w : Nat) : Nat → Nat → Row
  | 0, _ => (d,n,0,0,0,[])
  | fuel+1, q =>
    let row := report d n q w
    if row.2.2.2.1 == 0 then scan d n w fuel (q+1) else row

def first (G : Presentation m) (f : Frame m) (d : Nat) : Row :=
  let fs := enumerateFactors G.stars
  scan d fs.length (scatter (fs.map (pack f))) d 1

theorem earlier (h : Receipt G f d nf av r cnt dist) (q : Nat) (pos : 0 < q) (lt : q < r) :
    entries d q ((enumerateFactors G.stars).map (pack f)) = [] := by
  let fs := enumerateFactors G.stars
  let w := scatter (fs.map (pack f))
  let b := triples d w
  have cf : FrameOK fs d f := frameOK h.cf
  have e : Factors G fs := (exactEnumeration _ h.valid).2
  have exactR := certified _ _ _ _ _ _ _ _ h
  have no : b.testBit 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro p
    apply exactR.2.1
    apply (cf.mark e (zeroSpan _)).mp
    rw [show pack f 0 = 0 by simp [pack,(linearAct _).zero],
      Dense.mark_iff d _ cf.small _ (Nat.two_pow_pos _)]
    exact (triplesBit _ cf.small (Nat.two_pow_pos d)).mp p
  have list : Listed q d 0 b w (solve q d 0 b w) := by
    simpa only [Nat.zero_add] using listed q d 0 b w (Nat.zero_le _) no
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a m
  have valid : Marked f d q fs a := list.sound a m
  let A : G.CycleMap q := ⟨fun x => proj f q a x.val,fun _ _ => projAdd valid _ _⟩
  apply Nat.not_le_of_lt lt
  apply exactR.1.2.2 q pos
  refine ⟨A,?_⟩
  intro x y z hx hy hz
  simp only [CycleMap.read,dite_eq_left hx.isCycle,dite_eq_left hy.isCycle,dite_eq_left hz.isCycle]
  exact projFree cf e valid _ _ _ hx hy hz

theorem firstCorrect (h : Receipt G f d nf av r cnt dist) (rd : r ≤ d) :
    first G f d = (d,nf,av,r,cnt,dist) := by
  let fs := enumerateFactors G.stars
  let w := scatter (fs.map (pack f))
  suffices ∀ fuel q, 0 < q → q ≤ r → r < q+fuel →
      scan d fs.length w fuel q = (d,nf,av,r,cnt,dist) from
    this d 1 (by decide) h.pos (by omega)
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro q pos le room
    rw [scan]
    by_cases eq : q = r
    · subst q
      have row : report d fs.length r w = _ := h.row
      simp only [row,beq_eq_false_iff_ne.mpr (Nat.ne_of_gt h.pos),Bool.false_eq_true,ite_false]
    · have early : solve q d 0 (triples d w) w = [] := earlier h q pos (by omega)
      have skip : (report d fs.length q w).2.2.2.1 = 0 := by
        simp [report,early,summarize]
      simp only [skip,beq_self_eq_true,ite_true]
      exact ih (q+1) (by omega) (by omega) (by omega)

end SnarkRank.Search.Packed
