import SnarkRank.Trace
/-! Agreement with the original enumeration on lists and dense arrays.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search.Legacy
open HomologicalSnark Presentation Census
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {i n d m r s t v : Nat} {ker rp w xs : List Nat} {cs : Code}
  {b : Array Bool} {a : Entry} {f : Frame m} {fs : List (BitVec m)} {G : Presentation m}

variable {gs : List (BitVec m)} {nf av cnt : Nat} {dist : Histogram}
  {L M : BitVec m → BitVec r} {ms ns : List (BitVec m → BitVec r)}

theorem countsEq {α} {P : α → Prop} {u v : Nat} (a : Counts P u) (c : Counts P v) :
    u = v := by
  obtain ⟨l,nd,rfl,eq⟩ := a
  obtain ⟨k,ne,rfl,ef⟩ := c
  exact ((List.perm_ext_iff_of_nodup nd ne).mpr (fun x => (eq x).trans (ef x).symm)).length_eq

theorem spanEq (e : Factors G fs) (t : Factors G gs) :
    (fun x => x ∈ span fs) = (fun x => x ∈ span gs) := by
  funext x
  apply propext
  constructor
  · exact extendSpan (P := fun y => y ∈ span gs) (zeroSpan _) (fun _ _ => closed _)
      (fun _ hx => t.inc _ ((e _).mp hx)) x
  · exact extendSpan (P := fun y => y ∈ span fs) (zeroSpan _) (fun _ _ => closed _)
      (fun _ hx => e.inc _ ((t _).mp hx)) x

def key (fs : List (BitVec m)) (L : BitVec m → BitVec r) :=
  ((fun x => x ∈ span fs ∧ L x = 0),imageSize fs L)

theorem keyed (cat : Catalogue G fs r ms) : (ms.map (key fs)).Nodup := by
  apply List.pairwise_map.mpr
  apply cat.distinct.imp
  intro L M ne eq
  apply ne
  intro x hx
  have e := congrFun (congrArg Prod.fst eq) x
  change (x ∈ span fs ∧ L x = 0) = (x ∈ span fs ∧ M x = 0) at e
  simpa [hx] using e

theorem keySub (e : Factors G fs) (t : Factors G gs)
    (u : Catalogue G fs r ms) (v : Catalogue G gs r ns) :
    ms.map (key fs) ⊆ ns.map (key gs) := by
  have eq : onSpan fs G.Factor = onSpan gs G.Factor := by unfold onSpan; rw [spanEq e t]
  intro z hz
  obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hz
  obtain ⟨l,q,_⟩ := u.sound _ hL
  rw [eq] at l q
  obtain ⟨M,hM,same⟩ := v.allMaps _ l q
  apply List.mem_map.mpr
  refine ⟨M,hM,Prod.ext ?_ ?_⟩
  · funext x
    apply propext
    have sx := congrFun (spanEq e t) x
    change (x ∈ span gs ∧ M x = 0) ↔ (x ∈ span fs ∧ L x = 0)
    rw [sx]
    exact and_congr_right (fun h => (same x h).symm)
  · exact (imageEq l (v.sound _ hM).1 same).symm.trans
      (countsEq (imageCounts t L) (imageCounts e L))

theorem matched (e : Factors G fs) (t : Factors G gs)
    (u : Catalogue G fs r ms) (v : Catalogue G gs r ns) :
    (ms.map (imageSize fs)).Perm (ns.map (imageSize gs)) := by
  have p := (List.perm_ext_iff_of_nodup (keyed u) (keyed v)).mpr
    fun _ => ⟨fun h => keySub e t u v h,fun h => keySub t e v u h⟩
  simpa only [List.map_map,Function.comp_def,key] using p.map Prod.snd

theorem histEq {xs ys : List Nat} (p : xs.Perm ys) : hist xs = hist ys := by
  have q := (List.perm_ext_iff_of_nodup (eraseND xs) (eraseND ys)).mpr (fun x => by
    simp only [List.mem_eraseDups,p.mem_iff])
  let le := fun x y : Nat => decide (x ≤ y)
  have ord (l : List Nat) : (l.mergeSort le).Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort (le:=le) (by simp [le]; omega) (by simp [le]; omega) l
  have z : xs.eraseDups.mergeSort = ys.eraseDups.mergeSort :=
    List.Perm.eq_of_pairwise (fun a b _ _ => by simp [le]; omega) (ord _) (ord _)
      ((List.mergeSort_perm _ _).trans (q.trans (List.mergeSort_perm _ _).symm))
  unfold hist
  rw [z]
  exact List.map_congr_left fun i _ => congrArg (Prod.mk i) (p.count_eq i)

theorem minimum (_h : FrameOK fs d f) (e : Factors G fs)
    (rank : (onSpan fs G.Factor).HasRank r) : Minimum (fs.map (pack f)) r := by
  intro q g lg bg free
  let p := fun x => BitVec.ofNat q (g (pack f x))
  have nat (x) : (p x).toNat = g (pack f x) := by
    unfold p; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bg _)]
  apply rank.2.2 q
  refine ⟨p,?_,?_⟩
  · intro x y _ _
    change p (x ^^^ y) = _
    unfold p
    rw [pack_add,lg,BitVec.ofNat_xor]
  · intro x y z hx hy hz eq
    have ep := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_xor,nat] at ep
    exact free _ (List.mem_map_of_mem (f:=pack f) ((e _).mpr hx))
      _ (List.mem_map_of_mem (f:=pack f) ((e _).mpr hy))
      _ (List.mem_map_of_mem (f:=pack f) ((e _).mpr hz)) ep

theorem certifyRun (h : FrameOK fs d f) (e : Factors G fs)
    (rank : (onSpan fs G.Factor).HasRank r) (zero : (Dense.marks d (fs.map (pack f)))[0]! = false) :
    test d r (fs.map (pack f)) (run d r (Dense.marks d (fs.map (pack f)))) := by
  let xs := fs.map (pack f)
  let b := Dense.marks d xs
  let es := run d r b
  have endState : ∀ a ∈ es, ∃ k, State b d r k a.reps a.code a.kills := by
    intro a ha
    have p : Final b d r a := by
      simpa only [Nat.zero_add] using (visitState (n:=d) (a:=a) (initial zero) (Nat.zero_le r) ha).1
    obtain ⟨s,le,k,st⟩ := p.reached
    have eq := Nat.le_antisymm le (st.rank h.small (minimum h e rank))
    subst s
    exact ⟨k,st⟩
  have nonempty : ∃ a, a ∈ es := by
    obtain ⟨L,l,u⟩ := rank.2.1
    obtain ⟨lg,bg,z⟩ := induced h e l u
    obtain ⟨a,ha,_⟩ := exhaustive h.small lg bg z
    exact ⟨a,ha⟩
  have distinct : es.Pairwise (fun a c => different d a c = true) := by
    have p : es.Pairwise (fun a c => ¬Same d (label a) (label c)) := by
      simpa only [es,run,b,xs,Nat.zero_add] using visitSep (initial zero) (Nat.zero_le r) d
    apply p.imp_of_mem
    intro a c ha hc ne
    exact witness (endState a ha).choose_spec (endState c hc).choose_spec ne
  have sep (as : List Entry) (p : as.Pairwise (fun a c => different d a c = true)) :
      separate d as := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      rw [List.pairwise_cons] at p
      exact (Bool.and_eq_true ..).mpr ⟨List.all_eq_true.mpr p.1,ih p.2⟩
  simp only [test,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true']
  refine ⟨⟨?_,fun a ha => (endState a ha).choose_spec.sound h.small⟩,sep es distinct⟩
  change es.isEmpty = false
  exact List.isEmpty_eq_false_iff_exists_mem.mpr nonempty

/-- Recover all original Boolean checks from a mathematical row, even
when the two computations use unrelated bases. -/
structure Stats (xs : List Nat) (d av r cnt : Nat) (dist : Histogram) : Prop where
  zero : (Dense.marks d xs)[0]! = false
  number : (available d (Dense.marks d xs)).length = av
  least : Minimum xs r
  success : test d r xs (run d r (Dense.marks d xs))
  count : (run d r (Dense.marks d xs)).length = cnt
  distribution : hist (sizes xs (run d r (Dense.marks d xs))) = dist

theorem stats (h : FrameOK fs d f) (e : Factors G fs)
    (exactR : ExactRow G d nf av r cnt dist) : Stats (fs.map (pack f)) d av r cnt dist := by
  obtain ⟨_,nz,gs,_,t,_,_,allowed,sp,_,ms,cat,num,histM⟩ := exactR
  have same := spanEq e t
  have rank : (onSpan fs G.Factor).HasRank r := by
    unfold onSpan; rw [same]; exact sp
  have zero : (Dense.marks d (fs.map (pack f)))[0]! = false := by
    have u := h.mark e (zeroSpan _)
    rw [show pack f 0 = 0 by simp [pack,(linearAct _).zero]] at u
    exact Bool.eq_false_iff.mpr (fun q => nz (u.mp q))
  have ok := certifyRun h e rank zero
  have acceptedRun := accepted ok
  have p := matched e t (catalogue h e rank acceptedRun) cat
  refine ⟨zero,?_,minimum h e rank,ok,?_,?_⟩
  · apply countsEq (h.allowed e)
    rw [← show (fun x => x ∈ span gs ∧ x ≠ 0 ∧ ¬G.Forbidden x) =
      (fun x => x ∈ span fs ∧ x ≠ 0 ∧ ¬G.Forbidden x) by
        funext x; rw [congrFun same x]]
    exact allowed
  · have q := p.length_eq
    simpa only [List.length_map,num] using q
  · rw [← histM,← histEq p,List.map_map]
    apply congrArg hist
    exact List.map_congr_left fun a ha => (projSize (acceptedRun.all _ ha).bounded f).symm

theorem originalCheck (exactR : ExactRow G d nf av r cnt dist) (fe : factorsOK G)
    (cf : checkFrame (enumerateFactors G.stars) d f) : check G f d nf av r cnt dist := by
  obtain ⟨nd,e⟩ := exactEnumeration G fe
  have t := stats (frameOK cf) e exactR
  have len : (enumerateFactors G.stars).length = nf := by
    obtain ⟨_,_,vs,nd',es,eq,_⟩ := exactR
    exact ((List.perm_ext_iff_of_nodup nd nd').mpr (fun x => (e x).trans (es x).symm)).length_eq.trans eq
  simp only [check,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨fe,len⟩,cf⟩,t.zero⟩,t.number⟩,exactR.1.1⟩,t.success⟩,t.count⟩,t.distribution⟩

end SnarkRank.Search.Legacy
