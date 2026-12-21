import SnarkRank.Quotients
/-! End-to-end census theorem. Every optimal avoiding subspace occurs
once on the factor span. No theorem about an external enumerator is used.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search
open HomologicalSnark Presentation Census
variable {m d r : Nat} {fs : List (BitVec m)} {f : Frame m} {G : Presentation m}
set_option maxHeartbeats 4000000

def kernel (L : BitVec m → BitVec r) (x : BitVec m) := L x = 0

def Avoids (G : Presentation m) (fs : List (BitVec m)) (K : BitVec m → Prop) (r : Nat) :=
  Domain.Subspace K ∧ (pivots K fs).length = r ∧ ∀ x, G.Forbidden x → ¬K x

/-- Count kernels on the factor span only, including subspaces originally
presented without any choice of quotient coordinates. -/
structure Catalogue (G : Presentation m) (fs : List (BitVec m)) (r : Nat)
    (maps : List (BitVec m → BitVec r)) : Prop where
  sound : ∀ L ∈ maps, (onSpan fs G.Factor).Linear L ∧ (onSpan fs G.Factor).Free L ∧
    Avoids G fs (kernel L) r
  distinct : maps.Pairwise (fun L M => ¬SameKernel fs L M)
  allMaps : ∀ L : BitVec m → BitVec r, (onSpan fs G.Factor).Linear L →
    (onSpan fs G.Factor).Free L → ∃ M ∈ maps, SameKernel fs L M
  allFlats : ∀ K, Avoids G fs K r → ∃ L ∈ maps, ∀ x ∈ span fs, K x ↔ L x = 0

/-- Each admissible subspace of the target codimension has exactly one
representative. Two representatives cannot even differ off the span. -/
theorem Catalogue.once {maps : List (BitVec m → BitVec r)}
    (c : Catalogue G fs r maps) {K} (ok : Avoids G fs K r) :
    ∃ L ∈ maps, (∀ x ∈ span fs, K x ↔ L x = 0) ∧
      ∀ M ∈ maps, (∀ x ∈ span fs, K x ↔ M x = 0) → L = M := by
  obtain ⟨L,hL,eL⟩ := c.allFlats _ ok
  refine ⟨L,hL,eL,?_⟩
  intro M hM eM
  have common : SameKernel fs L M := fun x hx => (eL _ hx).symm.trans (eM _ hx)
  have rev : SameKernel fs M L := fun x hx => (common x hx).symm
  have nd := c.distinct
  clear c
  induction maps with
  | nil => contradiction
  | cons a maps ih =>
    obtain ⟨front,rest⟩ := List.pairwise_cons.mp nd
    rcases List.mem_cons.mp hL with l|l <;> rcases List.mem_cons.mp hM with t|t
    · exact l.trans t.symm
    · subst a; exact (front M t common).elim
    · subst a; exact (front L l rev).elim
    · exact ih l t rest

def ExactRow (G : Presentation m) (d nf av r cnt : Nat) (dist : List (Nat × Nat)) : Prop :=
  G.HasRank r ∧ ¬G.Forbidden 0 ∧
  ∃ fs : List (BitVec m), fs.Nodup ∧ Factors G fs ∧ fs.length = nf ∧
    Counts (· ∈ span fs) (2^d) ∧
    Counts (fun x => x ∈ span fs ∧ x ≠ 0 ∧ ¬G.Forbidden x) av ∧
    (onSpan fs G.Factor).HasRank r ∧ CriticalNumber fs G.Factor r ∧
    ∃ maps : List (BitVec m → BitVec r), Catalogue G fs r maps ∧
      maps.length = cnt ∧ hist (maps.map (imageSize fs)) = dist

theorem Factors.inc (e : Factors G fs) : ∀ x, G.Factor x → x ∈ span fs :=
  fun x hx => gen ((e x).mpr hx)

theorem fromFlat (e : Factors G fs) {K : BitVec m → Prop} (ok : Avoids G fs K r) :
    ∃ L : BitVec m → BitVec r, (onSpan fs G.Factor).Linear L ∧
      (onSpan fs G.Factor).Free L ∧ ∀ x ∈ span fs, L x = 0 ↔ K x := by
  obtain ⟨sub,rfl,miss⟩ := ok
  obtain ⟨L,⟨lin,ker,_⟩,_⟩ := canonical sub fs
  refine ⟨L,lin,?_,ker⟩
  apply ((onSpan fs G.Factor).kernel_criterion (spaceRegular e.inc) lin).mpr
  intro x hx hz
  exact miss x hx ((ker _ (forbid_mem e.inc hx)).mp hz)

theorem toFlat (e : Factors G fs) (rank : (onSpan fs G.Factor).HasRank r)
    {L : BitVec m → BitVec r} (lin : ∀ x y, L (x ^^^ y) = L x ^^^ L y)
    (ok : (onSpan fs G.Factor).Free L) : Avoids G fs (kernel L) r := by
  have sub : Domain.Subspace (kernel L) := by
    constructor
    · simpa [kernel] using lin 0 0
    · intro x y hx hy
      unfold kernel at *
      rw [lin,hx,hy]; simp
  have l : (onSpan fs G.Factor).Linear L := fun _ _ _ _ => lin _ _
  have miss : ∀ x, G.Forbidden x → ¬kernel L x :=
    ((onSpan fs G.Factor).kernel_criterion (spaceRegular e.inc) l).mp ok
  obtain ⟨M,u,v,_⟩ := fromFlat (K:=kernel L) e ⟨sub,rfl,miss⟩
  exact ⟨sub,Nat.le_antisymm (labelBound sub L l (fun _ _ => Iff.rfl))
    (rank.2.2 _ ⟨M,u,v⟩),miss⟩

theorem censusRank (h : FrameOK fs d f) (e : Factors G fs) (pos : 0 < r)
    (ok : Accepted (fs.map (pack f)) d r (run d r (Dense.marks d (fs.map (pack f))))) :
    G.HasRank r ∧ (onSpan fs G.Factor).HasRank r := by
  obtain ⟨a,ha⟩ := ok.someEntry
  have free := projFree e (ok.all a ha)
  have lower (q) (yes : (onSpan fs G.Factor).Admits q) : r ≤ q := by
    obtain ⟨L,l,t⟩ := yes
    obtain ⟨lg,b,u⟩ := induced h e l t
    exact minimum h.small ok lg b u
  let A : G.CycleMap r := ⟨fun x => project f r a x.val,fun _ _ => projAdd _ _ _ _ _⟩
  refine ⟨⟨pos,⟨A,?_⟩,?_⟩,pos,⟨_,fun _ _ _ _ => projAdd f r a _ _,free⟩,lower⟩
  · intro x y z hx hy hz
    simp only [CycleMap.read,dite_eq_left hx.isCycle,dite_eq_left hy.isCycle,
      dite_eq_left hz.isCycle]
    exact free _ _ _ hx hy hz
  · rintro q _ ⟨L,u⟩
    exact lower q ⟨L.read,fun _ _ hx hy => L.read_xor (e.cycles _ hx) (e.cycles _ hy),u⟩

theorem catalogue (h : FrameOK fs d f) (e : Factors G fs)
    (rank : (onSpan fs G.Factor).HasRank r)
    (ok : Accepted (fs.map (pack f)) d r (run d r (Dense.marks d (fs.map (pack f))))) :
    Catalogue G fs r ((run d r (Dense.marks d (fs.map (pack f)))).map (project f r)) := by
  let es := run d r (Dense.marks d (fs.map (pack f)))
  have all (L : BitVec m → BitVec r) (lin : (onSpan fs G.Factor).Linear L)
      (free : (onSpan fs G.Factor).Free L) :
      ∃ M ∈ es.map (project f r), SameKernel fs L M := by
    obtain ⟨lg,b,u⟩ := induced h e lin free
    obtain ⟨a,ha,eq⟩ := exhaustive h.small lg b u
    refine ⟨_,List.mem_map_of_mem (f:=project f r) ha,?_⟩
    intro x hx
    have t := eq _ (h.bounded x)
    rw [induce,h.left x hx,← projNat (ok.all _ ha).bounded] at t
    exact ⟨fun z => BitVec.eq_of_toNat_eq (t.mp (by rw [z]; rfl)),
      fun z => BitVec.eq_of_toNat_eq (t.mpr (by rw [z]; rfl))⟩
  refine ⟨?_,?_,all,?_⟩
  · intro L hL
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hL
    have u := projFree e (ok.all a ha)
    exact ⟨fun _ _ _ _ => projAdd _ _ _ _ _,u,toFlat e rank (projAdd _ _ _) u⟩
  · apply List.pairwise_map.mpr
    apply ok.distinct.imp_of_mem
    intro a b ha hb ne eq
    apply ne
    intro z hz
    have t := eq _ (h.inside z)
    have v (u) (hu : u ∈ es) : (project f r u (unpack f z)).toNat = label u z := by
      rw [projNat (ok.all _ hu).bounded,h.right _ hz]
    rw [← v a ha,← v b hb]
    exact ⟨fun t1 => by rw [t.mp (BitVec.eq_of_toNat_eq t1)]; rfl,
      fun t2 => by rw [t.mpr (BitVec.eq_of_toNat_eq t2)]; rfl⟩
  · intro K hk
    obtain ⟨L,l,u,v⟩ := fromFlat e hk
    obtain ⟨M,hm,t⟩ := all L l u
    exact ⟨M,hm,fun x hx => (v _ hx).symm.trans (t _ hx)⟩

theorem certifiedRow (G : Presentation m) (f : Frame m) (d nf av r cnt : Nat)
    (dist : List (Nat × Nat)) (receipt : check G f d nf av r cnt dist) :
    ExactRow G d nf av r cnt dist := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq] at receipt
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨testFs,len⟩,cf⟩,zero⟩,avEq⟩,pos⟩,testEs⟩,num⟩,distEq⟩ := receipt
  let fs := enumerateFactors G.stars
  let es := run d r (Dense.marks d (fs.map (pack f)))
  have e : Factors G fs := (exactEnumeration G testFs).2
  have h := frameOK cf
  have ok := accepted testEs
  obtain ⟨rank,sp⟩ := censusRank h e pos ok
  have nz : ¬G.Forbidden 0 := by
    intro bad
    have b := (h.mark e (zeroSpan _)).mpr bad
    rw [show pack f 0 = 0 by simp [pack,(linearAct _).zero],zero] at b
    contradiction
  refine ⟨rank,nz,fs,(exactEnumeration G testFs).1,e,len,h.dimension,avEq ▸ h.allowed e,
    sp,((rank_critical e.inc nz).mp sp).2,es.map (project f r),catalogue h e sp ok,
    (List.length_map _).trans num,?_⟩
  rw [← distEq,List.map_map]
  apply congrArg hist
  exact List.map_congr_left (fun a ha => projSize (ok.all _ ha).bounded f)
end SnarkRank.Search
