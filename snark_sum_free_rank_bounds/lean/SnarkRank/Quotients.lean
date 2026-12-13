import SnarkRank.Checked
import SnarkRank.Coordinates
/-! The kernel equivalence relation is on the **factor span**.
The distribution is independent of the representatives.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search
open HomologicalSnark Presentation Census
variable {m d r : Nat} {fs : List (BitVec m)} {f : Frame m} {G : Presentation m}
set_option maxHeartbeats 2000000

def SameKernel (fs : List (BitVec m)) (L M : BitVec m → BitVec r) :=
  ∀ x ∈ span fs, L x = 0 ↔ M x = 0

def imageSize (fs : List (BitVec m)) (L : BitVec m → BitVec r) :=
  (fs.map L).eraseDups.length

theorem imageCounts (e : Factors G fs) (L : BitVec m → BitVec r) :
    Counts (fun y => ∃ x, G.Factor x ∧ L x = y) (imageSize fs L) := by
  unfold Factors at e
  exact ⟨_,eraseND (fs.map L),rfl,fun y => by simp only [List.mem_eraseDups,List.mem_map,e]⟩

theorem imageLe {α β γ : Type} [Inhabited γ] [BEq β] [LawfulBEq β] [BEq γ] [LawfulBEq γ]
    (vs : List α) (g : α → β) (h : α → γ)
    (inc : ∀ x ∈ vs, ∀ y ∈ vs, h x = h y → g x = g y) :
    (vs.map g).eraseDups.length ≤ (vs.map h).eraseDups.length := by
  classical
  let ys := (vs.map g).eraseDups
  have ex (y : β) (hy : y ∈ ys) : ∃ x ∈ vs, g x = y :=
    List.mem_map.mp (List.mem_eraseDups.mp hy)
  let pick (y : β) := if hy : y ∈ ys then h (Classical.choose (ex y hy)) else default
  have good (y) (hy : y ∈ ys) : ∃ x ∈ vs, g x = y ∧ pick y = h x := by
    have p := Classical.choose_spec (ex _ hy)
    exact ⟨_,p.1,p.2,by simp [pick,hy]⟩
  have nd : (ys.map pick).Nodup := by
    apply List.pairwise_map.mpr
    apply (eraseND (vs.map g)).imp_of_mem
    intro u v hu hv ne eq
    obtain ⟨x,hx,rfl,px⟩ := good u hu
    obtain ⟨y,hy,rfl,py⟩ := good v hv
    exact ne (inc x hx y hy (px.symm.trans (eq.trans py)))
  have sub : ys.map pick ⊆ (vs.map h).eraseDups := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    obtain ⟨x,hx,_,eq⟩ := good y hy
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x,hx,eq.symm⟩)
  simpa only [ys,List.length_map] using nd.length_le_of_subset sub

theorem imageEq {L M : BitVec m → BitVec r}
    (l : (onSpan fs G.Factor).Linear L) (t : (onSpan fs G.Factor).Linear M)
    (eq : SameKernel fs L M) : imageSize fs L = imageSize fs M := by
  have e (x) (hx : x ∈ fs) (y) (hy : y ∈ fs) : L x = L y ↔ M x = M y := by
    have lx : L (x ^^^ y) = L x ^^^ L y := l _ _ (gen hx) (gen hy)
    have tx : M (x ^^^ y) = M x ^^^ M y := t _ _ (gen hx) (gen hy)
    have e := eq _ (closed _ (gen hx) (gen hy))
    rw [lx,tx] at e
    exact BitVec.xor_eq_zero_iff.symm.trans (e.trans BitVec.xor_eq_zero_iff)
  exact Nat.le_antisymm (imageLe fs L M fun x hx y hy => (e x hx y hy).mpr)
    (imageLe fs M L fun x hx y hy => (e x hx y hy).mp)

def project (f : Frame m) (r : Nat) (a : Entry) (x : BitVec m) :=
  BitVec.ofNat r (label a (pack f x))

theorem projAdd (f : Frame m) (r : Nat) (a : Entry) (x y : BitVec m) :
    project f r a (x ^^^ y) = project f r a x ^^^ project f r a y := by
  unfold project label
  rw [pack_add,linearAct,BitVec.ofNat_xor]

theorem projNat {a : Entry} (b : Bounded (label a) r) (f : Frame m) (x : BitVec m) :
    (project f r a x).toNat = label a (pack f x) := by
  rw [project,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (b _)]

theorem projSize {a : Entry} (b : Bounded (label a) r) (f : Frame m) :
    imageSize fs (project f r a) = (images (fs.map (pack f)) (label a)).length := by
  let vs := fs.map (fun x => (project f r a x).toNat)
  have e : (fs.map (pack f)).map (label a) = vs := by
    rw [List.map_map]
    exact List.map_congr_left (fun x _ => (projNat b f x).symm)
  unfold images imageSize
  rw [e]
  have sub : ∀ n, n ∈ vs.eraseDups ↔ n ∈ unique vs := by
    simp only [List.mem_eraseDups,unique,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,
      List.contains_iff_mem,implies_true]
  have len : vs.eraseDups.length = (unique vs).length :=
    Nat.le_antisymm ((eraseND vs).length_le_of_subset (fun _ hn => (sub _).mp hn))
      ((uniqueND vs).length_le_of_subset (fun _ hn => (sub _).mpr hn))
  rw [← len]
  exact Nat.le_antisymm (imageLe fs _ _ fun _ _ _ _ h => BitVec.eq_of_toNat_eq h)
    (imageLe fs _ _ fun _ _ _ _ h => congrArg BitVec.toNat h)

theorem projFree (e : Factors G fs) {a : Entry} (ok : Valid (fs.map (pack f)) d r a) :
    (onSpan fs G.Factor).Free (project f r a) := by
  intro x y z hx hy hz eq
  have t := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_xor,projNat ok.bounded] at t
  exact ok.free _ (List.mem_map_of_mem (f:=pack f) ((e x).mpr hx))
    _ (List.mem_map_of_mem (f:=pack f) ((e y).mpr hy))
    _ (List.mem_map_of_mem (f:=pack f) ((e z).mpr hz)) t

def induce (f : Frame m) (L : BitVec m → BitVec r) (z : Nat) := (L (unpack f z)).toNat

theorem induced (h : FrameOK fs d f) (e : Factors G fs) {L : BitVec m → BitVec r}
    (lin : (onSpan fs G.Factor).Linear L) (ok : (onSpan fs G.Factor).Free L) :
    Linear (induce f L) ∧ Bounded (induce f L) r ∧ Free (fs.map (pack f)) (induce f L) := by
  refine ⟨?_,fun _ => BitVec.isLt _,?_⟩
  · intro x y
    have eq : L (unpack f x ^^^ unpack f y) = L (unpack f x) ^^^ L (unpack f y) :=
      lin _ _ (h.inside x) (h.inside y)
    unfold induce
    rw [unpack_add,eq,BitVec.toNat_xor]
  · intro u hu v hv w hw eq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    apply ok x y z ((e _).mp hx) ((e _).mp hy) ((e _).mp hz)
    apply BitVec.eq_of_toNat_eq
    simp only [induce,h.left _ (gen hx),h.left _ (gen hy),h.left _ (gen hz),
      BitVec.toNat_xor] at eq ⊢
    exact eq

end SnarkRank.Search
