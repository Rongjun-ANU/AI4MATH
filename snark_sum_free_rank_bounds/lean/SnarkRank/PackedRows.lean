import SnarkRank.Correctness
import SnarkRank.PackedSearch
import SnarkRank.FactorEnumeration
/-! Kernel evaluation of the binary census.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search.Packed
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {i j d s n x y z b t r : Nat}

open HomologicalSnark Presentation Census
variable {m : Nat} {fs : List (BitVec m)} {f : Frame m} {G : Presentation m}
  {a : Leaf} {xs : List Nat}

def goodMask (d b : Nat) := full d ^^^ (b ||| 1)

theorem availableSize (sm : ∀ z ∈ xs, z < 2^d) :
    (available d (Dense.marks d xs)).length =
      weight d (goodMask d (triples d (scatter xs))) := by
  rw [count]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (uniqueOnes ..)).mpr
  intro y
  simp only [List.mem_filter,List.mem_range,memOnes]
  by_cases hy : y < 2^d
  · have h : (Dense.marks d xs)[y]! = (triples d (scatter xs)).testBit y :=
      Bool.eq_iff_iff.mpr ((Dense.mark_iff d _ sm y hy).trans (triplesBit xs sm hy).symm)
    have one : (1 : Nat).testBit y = decide (y = 0) := by
      rw [show (1 : Nat) = 2^0 by rfl,Nat.testBit_two_pow]
      simp [eq_comm]
    rw [h]
    simp [goodMask,hy,one,and_comm]
  simp [hy]

def proj (f : Frame m) (r : Nat) (a : Leaf) (x : BitVec m) :=
  BitVec.ofNat r (a.f (pack f x))

def Marked (f : Frame m) (d r : Nat) (fs : List (BitVec m)) (a : Leaf) :=
  Sound r d 0 (triples d (scatter (fs.map (pack f)))) (scatter (fs.map (pack f))) a

theorem projNat (h : FrameOK fs d f) (k : Marked f d r fs a) (x : BitVec m) :
    (proj f r a x).toNat = a.f (pack f x) := by
  rw [proj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (k.bound _ (h.bounded x))]

theorem projAdd (k : Marked f d r fs a) (x y : BitVec m) :
    proj f r a (x ^^^ y) = proj f r a x ^^^ proj f r a y := by
  rw [proj,pack_add,k.lin,BitVec.ofNat_xor]
  rfl

theorem projFree (h : FrameOK fs d f) (e : Factors G fs) (k : Marked f d r fs a) :
    (onSpan fs G.Factor).Free (proj f r a) := by
  intro x y z hx hy hz eq
  have t := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_xor,projNat h k] at t
  rw [← k.lin,← k.lin] at t
  have l := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (h.bounded x) (h.bounded y)) (h.bounded z)
  exact k.safe _ l ((triplesBit _ h.small l).mpr
    ⟨_,List.mem_map_of_mem ((e _).mpr hx),_,List.mem_map_of_mem ((e _).mpr hy),
     _,List.mem_map_of_mem ((e _).mpr hz),rfl⟩) t

theorem projSize (h : FrameOK fs d f) (k : Marked f d r fs a) (rk : a.rank = r) :
    imageSize fs (proj f r a) = weight a.rank a.word := by
  let g := fun x => (proj f r a x).toNat
  have eq : imageSize fs (proj f r a) = (fs.map g).eraseDups.length :=
    Nat.le_antisymm (imageLe fs _ g fun _ _ _ _ e => BitVec.eq_of_toNat_eq e)
      (imageLe fs g _ fun _ _ _ _ e => congrArg BitVec.toNat e)
  rw [eq,count]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (eraseND _) (uniqueOnes ..)).mpr
  intro y
  rw [List.mem_eraseDups,List.mem_map,memOnes]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have lt : g x < 2^a.rank := by rw [rk]; exact BitVec.isLt _
    exact ⟨lt,(k.image _ lt).mpr ⟨_,h.bounded x,(scatterBit ..).mpr
      (List.mem_map_of_mem hx),(projNat h k x).symm⟩⟩
  · rintro ⟨hy,p⟩
    obtain ⟨z,_,mz,eq⟩ := (k.image _ hy).mp p
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((scatterBit ..).mp mz)
    exact ⟨x,hx,(projNat h k x).trans eq⟩

def entries (d r : Nat) (xs : List Nat) :=
  solve r d 0 (triples d (scatter xs)) (scatter xs)

theorem coversAll (sm : ∀ z ∈ xs, z < 2^d)
    {g : Nat → Nat} (l : Linear g) (b : Bounded g r) (ok : Free xs g) :
    ∃ a ∈ entries d r xs, Same d g a.f := by
  have safe : Safe d (triples d (scatter xs)) g := by
    intro z hz hit
    obtain ⟨u,hu,v,hv,w,hw,rfl⟩ := (triplesBit xs sm hz).mp hit
    rw [l,l]
    exact ok _ hu _ hv _ hw
  simpa only [Nat.zero_add,entries] using complete r d 0 _ (scatter xs) l b
    (by simpa only [Nat.zero_add] using safe) (fun y hy _ => by simp at hy; omega)

structure Verified (f : Frame m) (d r : Nat) (fs : List (BitVec m)) : Prop where
  ok : ∀ a ∈ entries d r (fs.map (pack f)), Marked f d r fs a
  someEntry : ∃ a, a ∈ entries d r (fs.map (pack f))
  different : (entries d r (fs.map (pack f))).Pairwise (Apart d)
  optimal : ∀ a ∈ entries d r (fs.map (pack f)), a.rank = r

theorem ranks (h : FrameOK fs d f) (e : Factors G fs) (pos : 0 < r)
    (ok : Verified f d r fs) : G.HasRank r ∧ (onSpan fs G.Factor).HasRank r := by
  obtain ⟨a,ha⟩ := ok.someEntry
  have free := projFree h e (ok.ok a ha)
  have lower (q) (yes : (onSpan fs G.Factor).Admits q) : r ≤ q := by
    obtain ⟨L,l,t⟩ := yes
    obtain ⟨lg,b,u⟩ := induced h e l t
    apply Classical.byContradiction
    intro ne
    have bg : Bounded (induce f L) r := fun z =>
      Nat.lt_of_lt_of_le (b _) (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨v,hv,eq⟩ := coversAll h.small lg bg u
    have le := rankBound (ok.ok v hv) lg b eq
    rw [ok.optimal v hv] at le
    exact ne le
  let A : G.CycleMap r := ⟨fun x => proj f r a x.val,fun _ _ => projAdd (ok.ok a ha) _ _⟩
  refine ⟨⟨pos,⟨A,?_⟩,?_⟩,pos,⟨_,fun _ _ _ _ => projAdd (ok.ok a ha) _ _,free⟩,lower⟩
  · intro x y z hx hy hz
    simp only [CycleMap.read,dite_eq_left hx.isCycle,dite_eq_left hy.isCycle,
      dite_eq_left hz.isCycle]
    exact free _ _ _ hx hy hz
  · rintro q _ ⟨L,u⟩
    exact lower q ⟨L.read,fun _ _ hx hy => L.read_xor (e.cycles _ hx) (e.cycles _ hy),u⟩

theorem catalogue (h : FrameOK fs d f) (e : Factors G fs)
    (rank : (onSpan fs G.Factor).HasRank r)
    (ok : Verified f d r fs) :
    Catalogue G fs r ((entries d r (fs.map (pack f))).map (proj f r)) := by
  let es := entries d r (fs.map (pack f))
  have all (L : BitVec m → BitVec r) (lin : (onSpan fs G.Factor).Linear L)
      (free : (onSpan fs G.Factor).Free L) :
      ∃ M ∈ es.map (proj f r), SameKernel fs L M := by
    obtain ⟨lg,b,u⟩ := induced h e lin free
    obtain ⟨a,ha,eq⟩ := coversAll h.small lg b u
    refine ⟨_,List.mem_map_of_mem (f:=proj f r) ha,?_⟩
    intro x hx
    have t := eq _ (h.bounded x)
    rw [induce,h.left x hx,← projNat h (ok.ok _ ha)] at t
    exact ⟨fun z => BitVec.eq_of_toNat_eq (t.mp (by rw [z]; rfl)),
      fun z => BitVec.eq_of_toNat_eq (t.mpr (by rw [z]; rfl))⟩
  refine ⟨?_,?_,all,?_⟩
  · intro L hL
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hL
    have u := projFree h e (ok.ok a ha)
    exact ⟨fun _ _ _ _ => projAdd (ok.ok a ha) _ _,u,toFlat e rank (projAdd (ok.ok a ha)) u⟩
  · apply List.pairwise_map.mpr
    apply ok.different.imp_of_mem
    intro a b ha hb ne eq
    apply ne
    intro z hz
    have t := eq _ (h.inside z)
    have v (u) (hu : u ∈ es) : (proj f r u (unpack f z)).toNat = u.f z := by
      rw [projNat h (ok.ok _ hu),h.right _ hz]
    rw [← v a ha,← v b hb]
    exact ⟨fun t1 => by rw [t.mp (BitVec.eq_of_toNat_eq t1)]; rfl,
      fun t2 => by rw [t.mpr (BitVec.eq_of_toNat_eq t2)]; rfl⟩
  · intro K hk
    obtain ⟨L,l,u,v⟩ := fromFlat e hk
    obtain ⟨M,hm,t⟩ := all L l u
    exact ⟨M,hm,fun x hx => (v _ hx).symm.trans (t _ hx)⟩

/-- A run succeeds only when every leaf has the target rank and at least
one leaf exists. Only the coordinate basis and the search bound are supplied. -/
def summarize (d nf r b : Nat) (vs : List (Nat × Nat)) : Row :=
  if b.testBit 0 || vs.isEmpty || !(vs.all (fun p => p.1 == r)) then
    (d,nf,0,0,0,[])
  else (d,nf,weight d (goodMask d b),r,vs.length,hist (vs.map Prod.snd))

def report (d nf r w : Nat) : Row :=
  let b := triples d w
  summarize d nf r b ((solve r d 0 b w).map Leaf.read)

def census (G : Presentation m) (f : Frame m) (d r : Nat) : Row :=
  let fs := enumerateFactors G.stars
  report d fs.length r (scatter (fs.map (pack f)))

structure Receipt (G : Presentation m) (f : Frame m) (d nf av r cnt : Nat)
    (dist : Histogram) : Prop where
  valid : factorsOK G
  cf : checkFrame (enumerateFactors G.stars) d f
  pos : 0 < r
  row : census G f d r = (d,nf,av,r,cnt,dist)

theorem certified (G : Presentation m) (f : Frame m) (d nf av r cnt : Nat)
    (dist : Histogram) (receipt : Receipt G f d nf av r cnt dist) :
    ExactRow G d nf av r cnt dist := by
  let fs := enumerateFactors G.stars
  let xs := fs.map (pack f)
  let w := scatter xs
  let b := triples d w
  let es := entries d r xs
  let vs := es.map Leaf.read
  obtain ⟨testFs,cf,pos,row⟩ := receipt
  change summarize d fs.length r b vs = _ at row
  unfold summarize at row
  split at row
  · simp at row; omega
  rename_i cond
  simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_false] at cond
  have zero : b.testBit 0 = false := by grind
  have existsLeaf : ∃ a, a ∈ es := by
    cases ee : es with
    | nil => simp [vs,ee] at cond
    | cons a l => exact ⟨a,List.mem_cons_self⟩
  have opt : ∀ a ∈ es, a.rank = r := by
    have h : vs.all (fun p => p.1 == r) = true := by grind
    exact fun a ha => beq_iff_eq.mp (List.all_eq_true.mp h _ (List.mem_map_of_mem ha))
  have good : Listed r d 0 b w es := by
    simpa only [Nat.zero_add,es,entries,b,w] using listed r d 0 b w (Nat.zero_le _) zero
  have ok : Verified f d r fs := ⟨good.sound,existsLeaf,good.apart,opt⟩
  have h : FrameOK fs d f := frameOK cf
  have e : Factors G fs := (exactEnumeration G testFs).2
  obtain ⟨rank,sp⟩ := ranks h e pos ok
  have nz : ¬G.Forbidden 0 := by
    intro bad
    have t := (h.mark e (zeroSpan _)).mpr bad
    have eq : pack f 0 = 0 := by simp [pack,(linearAct _).zero]
    rw [eq,Dense.mark_iff d _ h.small _ (Nat.two_pow_pos _)] at t
    exact Bool.noConfusion (zero.symm.trans ((triplesBit _ h.small (Nat.two_pow_pos d)).mpr t))
  simp only [Prod.mk.injEq,true_and] at row
  obtain ⟨len,avEq,num,distEq⟩ := row
  refine ⟨rank,nz,fs,(exactEnumeration G testFs).1,e,len,h.dimension,?_,sp,
    ((rank_critical e.inc nz).mp sp).2,es.map (proj f r),catalogue h e sp ok,?_,?_⟩
  · have t := h.allowed e
    rw [availableSize h.small] at t
    rw [← avEq]; exact t
  · simpa only [vs,List.length_map] using num
  · rw [← distEq]
    simp only [vs,List.map_map]
    apply congrArg hist
    exact List.map_congr_left (fun a ha => projSize h (ok.ok a ha) (opt a ha))

theorem convStep (d n x z : Nat) :
    conv d (n+1) x z =
    join d n (conv d n (x &&& full n) z) (conv d n (x >>> (2^n)) z) := by
  rw [conv]
  split
  · rename_i h
    have e : conv d n 0 z = 0 := by cases n <;> simp [conv]
    simp [beq_iff_eq.mp h,e,join]
  · rfl

end SnarkRank.Search.Packed
