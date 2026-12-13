import SnarkRank.Ledger
import SnarkRank.Binary
import SnarkRank.Critical
/-! The executable change of coordinates restricts to a linear bijection
on the factor span. Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search
open HomologicalSnark Presentation Census
variable {m d : Nat} {fs : List (BitVec m)} {f : Frame m}
set_option maxHeartbeats 2000000

theorem pack_add (f : Frame m) (x y : BitVec m) :
    pack f (x ^^^ y) = pack f x ^^^ pack f y := by
  unfold pack
  rw [BitVec.toNat_xor,linearAct]

theorem unpack_add (f : Frame m) (x y : Nat) :
    unpack f (x ^^^ y) = unpack f x ^^^ unpack f y := by
  unfold unpack
  rw [linearAct,BitVec.ofNat_xor]

theorem gen {x : BitVec m} (hx : x ∈ fs) : x ∈ span fs := by
  induction fs with
  | nil => simp at hx
  | cons v vs ih =>
    rw [inSpan]
    rcases List.mem_cons.mp hx with rfl|h
    · exact .inr ⟨0,zeroSpan _,by simp⟩
    · exact .inl (ih h)

theorem extendSpan {P : BitVec m → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x ^^^ y)) (base : ∀ x ∈ fs, P x) :
    ∀ x ∈ span fs, P x := by
  induction fs with
  | nil => simpa [span] using zero
  | cons v vs ih =>
    have tail := ih (fun x h => base x (List.mem_cons_of_mem _ h))
    intro x hx
    rcases (inSpan _ _ _).mp hx with h|⟨y,hy,rfl⟩
    · exact tail _ h
    exact add v y (base _ List.mem_cons_self) (tail _ hy)

private theorem inside (vs : List (BitVec m)) (sub : ∀ x ∈ vs, x ∈ fs) :
    sumBits vs ∈ span fs := by
  induction vs with
  | nil => exact zeroSpan _
  | cons v vs ih =>
    exact closed _ (gen (sub v List.mem_cons_self))
      (ih (fun x h => sub _ (List.mem_cons_of_mem _ h)))

private theorem backInside (ps : List (Nat × List (BitVec m)))
    (sub : ∀ p ∈ ps, ∀ x ∈ p.2, x ∈ fs) (z : Nat) :
    BitVec.ofNat m (act (ps.map (fun v => (v.1,(sumBits v.2).toNat))) z) ∈ span fs := by
  induction ps with
  | nil => exact zeroSpan _
  | cons p ps ih =>
    simp only [List.map_cons,act,BitVec.ofNat_xor]
    apply closed _ _ (ih (fun q h => sub q (List.mem_cons_of_mem _ h)))
    split
    · simpa using inside _ (sub p List.mem_cons_self)
    · exact zeroSpan _

structure FrameOK (fs : List (BitVec m)) (d : Nat) (f : Frame m) : Prop where
  bounded : ∀ x, pack f x < 2^d
  inside : ∀ z, unpack f z ∈ span fs
  left : ∀ x ∈ span fs, unpack f (pack f x) = x
  right : ∀ z, z < 2^d → pack f (unpack f z) = z

theorem frameOK (h : checkFrame fs d f) : FrameOK fs d f := by
  simp only [checkFrame,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.contains_iff_mem,beq_iff_eq,List.mem_range] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  refine ⟨fun _ => boundedAct h1 _,backInside _ h2,?_,?_⟩
  · apply extendSpan _ _ h3
    · simp [pack,unpack,(linearAct _).zero]
    · intro x y hx hy
      rw [pack_add,unpack_add,hx,hy]
  · exact onPowers (f:=fun z => pack f (unpack f z)) (g:=id)
      (by intro x y; simp only [unpack_add,pack_add]) (by intro x y; rfl) d h4

theorem FrameOK.small (h : FrameOK fs d f) : ∀ z ∈ fs.map (pack f), z < 2^d := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  exact h.bounded x

theorem FrameOK.noDups (h : FrameOK fs d f) {zs : List Nat} (nd : zs.Nodup)
    (small : ∀ z ∈ zs, z < 2^d) : (zs.map (unpack f)).Nodup := by
  apply List.pairwise_map.mpr
  apply nd.imp_of_mem
  intro x y hx hy ne eq
  exact ne (by rw [← h.right _ (small _ hx),← h.right _ (small _ hy),eq])

def Counts {α : Type} (P : α → Prop) (n : Nat) : Prop :=
  ∃ vs : List α, vs.Nodup ∧ vs.length = n ∧ ∀ v, v ∈ vs ↔ P v

theorem FrameOK.dimension (h : FrameOK fs d f) : Counts (· ∈ span fs) (2^d) := by
  refine ⟨(List.range (2^d)).map (unpack f),
    h.noDups List.nodup_range (fun _ hz => List.mem_range.mp hz),by simp,?_⟩
  intro x
  rw [List.mem_map]
  exact ⟨by rintro ⟨z,_,rfl⟩; exact h.inside z,
    fun hx => ⟨_,List.mem_range.mpr (h.bounded x),h.left _ hx⟩⟩

variable {G : Presentation m}
def Factors (G : Presentation m) (fs : List (BitVec m)) := ∀ x, x ∈ fs ↔ G.Factor x

theorem Factors.cycles (e : Factors G fs) : ∀ x ∈ span fs, G.IsCycle x :=
  extendSpan (by simp [IsCycle]) (fun _ _ hx hy => xor_isCycle hx hy)
    (fun x hx => ((e x).mp hx).isCycle)

theorem FrameOK.mark (h : FrameOK fs d f) (e : Factors G fs) {x} (hx : x ∈ span fs) :
    (Dense.marks d (fs.map (pack f)))[pack f x]! = true ↔ G.Forbidden x := by
  rw [Dense.mark_iff d _ h.small _ (h.bounded x)]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,eq⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
    refine ⟨u,v,w,(e _).mp hu,(e _).mp hv,(e _).mp hw,?_⟩
    have t := congrArg (unpack f) eq
    rwa [unpack_add,unpack_add,h.left _ (gen hu),h.left _ (gen hv),
      h.left _ (gen hw),h.left _ hx] at t
  · rintro ⟨a,b,c,ha,hb,hc,rfl⟩
    exact ⟨_,List.mem_map_of_mem (f:=pack f) ((e _).mpr ha),
      _,List.mem_map_of_mem (f:=pack f) ((e _).mpr hb),
      _,List.mem_map_of_mem (f:=pack f) ((e _).mpr hc),by rw [pack_add,pack_add]⟩

theorem FrameOK.allowed (h : FrameOK fs d f) (e : Factors G fs) :
    Counts (fun x => x ∈ span fs ∧ x ≠ 0 ∧ ¬G.Forbidden x)
      (available d (Dense.marks d (fs.map (pack f)))).length := by
  let zs := available d (Dense.marks d (fs.map (pack f)))
  have small : ∀ z ∈ zs, z < 2^d :=
    fun _ hz => List.mem_range.mp (List.mem_filter.mp hz).1
  refine ⟨zs.map (unpack f),h.noDups (List.nodup_range.filter _) small,List.length_map _,?_⟩
  intro x
  rw [List.mem_map]
  have zero : pack f 0 = 0 := by simp [pack,(linearAct _).zero]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have backEq := h.right z (small _ hz)
    have ok := (List.mem_filter.mp hz).2
    simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at ok
    refine ⟨h.inside z,fun eq => ok.1 (backEq.symm.trans (by rw [eq,zero])),?_⟩
    intro bad
    have mark := (h.mark e (h.inside z)).mpr bad
    rw [backEq,ok.2] at mark
    contradiction
  · rintro ⟨hx,nz,no⟩
    refine ⟨pack f x,List.mem_filter.mpr ⟨List.mem_range.mpr (h.bounded _),?_⟩,h.left _ hx⟩
    simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true']
    refine ⟨fun eq => nz (by rw [← h.left _ hx,eq]; simp [unpack,(linearAct _).zero]),?_⟩
    exact Bool.eq_false_iff.mpr (fun hit => no ((h.mark e hx).mp hit))

end SnarkRank.Search
