import ParityTunneling.SwitchConstruction
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Decompose a shared-matching move on a tube into physical single-component
switches. Each switch removes a nonempty set of disagreements.
-/
namespace ParityTunneling.MatchingPaths
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open PhysicalMoves WidthMoves RowColorings SwitchConstruction
private instance : Fintype Color := Fintype.ofList colors mem_colors
def Fixed (o : Color) (x y : EdgeColoring) := ∀ k, read x k=some o ↔ read y k=some o
abbrev Full (w L : Nat) := WidthRows.Proper w L Sector.all.accepts
def One {w L} (x y : Full w L) := SingleAt w L x.val y.val
private def keys (w L : Nat) : Finset Key :=
  ((List.range (L+2)).flatMap (fun r =>
    (List.range (2*w)).map (Key.cut r) ++ (List.range (2*w)).map (Key.ring r))).toFinset
private theorem mem_keys {w L k} (live : Live w L k) : k∈keys w L := by
  apply List.mem_toFinset.mpr
  cases k with
  | cut r j =>
    rcases live with ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (by omega),List.mem_append_left _
      (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)⟩
  | ring r j =>
    rcases live with ⟨a,b⟩
    have width : rowSize w L r≤2*w := by unfold rowSize; split <;> omega
    exact List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (by omega),List.mem_append_right _
      (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)⟩

private def choiceTest (o a b c d e f : Color) :=
  !(decide (a≠b ∧ b≠c ∧ c≠a) && decide (d≠e ∧ e≠f ∧ f≠d) && decide (a=o ↔ d=o) &&
    decide (b=o ↔ e=o) && decide (c=o ↔ f=o)) ||
    decide ((d=a ∧ e=b ∧ f=c) ∨ (d=flip o a ∧ e=flip o b ∧ f=flip o c))
private theorem local_choice (o a b c d e f : Color) : a≠b ∧ b≠c ∧ c≠a → d≠e ∧ e≠f ∧ f≠d →
    (a=o ↔ d=o) → (b=o ↔ e=o) → (c=o ↔ f=o) →
    (d=a ∧ e=b ∧ f=c) ∨ (d=flip o a ∧ e=flip o b ∧ f=flip o c) := by
  have all : colors.all (fun u => colors.all (fun v => colors.all (fun w => colors.all (fun x =>
      colors.all (fun y => colors.all (fun z => colors.all (choiceTest u v w x y z)))))))=true := by native_decide
  have one {p : Color → Bool} (h : colors.all p=true) (t : Color) := List.all_eq_true.mp h t (mem_colors t)
  have result := one (one (one (one (one (one (one all o) a) b) c) d) e) f
  intro h j ca cb cc
  simpa only [choiceTest,decide_eq_true h,decide_eq_true j,decide_eq_true ca,decide_eq_true cb,
    decide_eq_true cc,Bool.true_and,Bool.not_true,Bool.false_or,decide_eq_true_eq] using result
private theorem flip_active : ∀ (o c : Color), (flip o c=c ↔ c=o) := by decide

theorem fixed_constant_on_link {w} (width : w=5 ∨ w=6) {L o} (x y : Full w L) (fix : Fixed o x.val y.val)
    {a b} (e : Related w L x.val o a b) : (read x.val a=read y.val a ↔ read x.val b=read y.val b) := by
  obtain ⟨⟨r,i,ha,hb⟩,ca,cb⟩ := e
  have bounds : r≤L+1 ∧ i<rowSize w L r := by
    by_contra! no
    have empty : incidence w L r i=[] := by
      unfold incidence
      change (if r>L+1 ∨ i≥rowSize w L r then _ else _) = _
      exact if_pos (by omega)
    rw [empty] at ha; contradiction
  obtain ⟨f,hf⟩ := exists_build x.val x.property
  obtain ⟨g,hg⟩ := exists_build y.val y.property
  have fx := (build_iff width L f).mp (by rw [hf]; exact x.property)
  have gy := (build_iff width L g).mp (by rw [hg]; exact y.property)
  let S := spoke w L r i
  let A := Key.ring r ((i+rowSize w L r-1)%rowSize w L r)
  let B := Key.ring r i
  have eq : incidence w L r i=[S,A,B] := incidence_eq bounds.1 bounds.2
  have m : S∈incidence w L r i ∧ A∈incidence w L r i ∧ B∈incidence w L r i := by rw [eq]; simp
  have reads (k) (hk : k∈incidence w L r i) :
      read x.val k=some (f k) ∧ read y.val k=some (g k) := by
    have live := live_at width bounds.1 bounds.2 k hk
    simp only [← hf,← hg,read_build,if_pos live,and_self]
  have fixed (k) (hk : k∈incidence w L r i) : f k=o ↔ g k=o := by
    simpa [(reads k hk).1,(reads k hk).2] using fix k
  have atF : vertexProper (some (f S)) (some (f A)) (some (f B)) := fx r bounds.1 i bounds.2
  have atG : vertexProper (some (g S)) (some (g A)) (some (g B)) := gy r bounds.1 i bounds.2
  simp only [vertexProper,Option.some.injEq] at atF atG
  obtain ⟨_,_,_,rfl,rfl,rfl,atF⟩ := atF
  obtain ⟨_,_,_,rfl,rfl,rfl,atG⟩ := atG
  have action := local_choice o _ _ _ _ _ _ atF atG (fixed S m.1) (fixed A m.2.1) (fixed B m.2.2)
  have apply3 (P : Key → Prop) (h : P S ∧ P A ∧ P B) (k) (hk : k∈incidence w L r i) : P k := by
    rw [eq] at hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> simp_all
  rw [(reads a ha).1,(reads a ha).2,(reads b hb).1,(reads b hb).2]
  rcases action with same|swap
  · simp [apply3 (fun k => g k=f k) same a ha,apply3 (fun k => g k=f k) same b hb]
  · have na : f a≠o := by simpa [active,(reads a ha).1] using ca
    have nb : f b≠o := by simpa [active,(reads b hb).1] using cb
    have diff (k) (hk : k∈incidence w L r i) (ne : f k≠o) : f k≠g k :=
      fun h => ne ((flip_active o (f k)).mp ((apply3 (fun v => g v=flip o (f v)) swap k hk).symm.trans h.symm))
    simp [diff a ha na,diff b hb nb]

private theorem support {w L} (x : Full w L) (k : Key) :
    (read x.val k).isSome=true ↔ Live w L k := by
  obtain ⟨f,eq⟩ := exists_build x.val x.property
  rw [← eq,read_build]
  by_cases h : Live w L k <;> simp [h]
private def cost {w L} (x y : Full w L) : Nat :=
  ∑ k ∈ keys w L, if read x.val k=read y.val k then 0 else 1

theorem decompose {w} (width : w=5 ∨ w=6) {L} (x y : Full w L) (o : Color)
    (fix : Fixed o x.val y.val) : Path One x y := by
  classical
  generalize size : cost x y=n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases equal : x=y
    · subst y; exact .refl _
    have ex : ∃ k, read x.val k≠read y.val k := by
      by_contra! h
      exact equal (Subtype.ext (read_ext x.val y.val x.property.1 y.property.1 h))
    obtain ⟨r,ne⟩ := ex
    have inside : Live w L r := by
      by_contra h
      have no (v : Full w L) : read v.val r=none := by
        cases h' : read v.val r with
        | none => rfl
        | some c => exact False.elim (h ((support v r).mp (by simp [h'])))
      exact ne ((no x).trans (no y).symm)
    have root : active o (read x.val r)=true := by
      have non : read x.val r≠some o := fun h => ne (h.trans ((fix r).mp h).symm)
      simp [active,(support x r).mpr inside,non]
    obtain ⟨out,good,act⟩ := exists_switch width x.property o r
    let z : Full w L := ⟨out,good⟩
    have changed {a b} (p : Path (Related w L x.val o) a b) :
        read x.val a=read y.val a ↔ read x.val b=read y.val b := by
      induction p with
      | refl => rfl
      | edge e => exact fixed_constant_on_link width x y fix e
      | symm _ h => exact h.symm
      | trans _ _ p q => exact p.trans q
    have hit {k} (path : Path (Related w L x.val o) r k) : read z.val k=read y.val k := by
      have diff : read x.val k≠read y.val k := fun eq => ne ((changed path).mpr eq)
      have mask := fix k
      have domain := (support x k).trans (support y k).symm
      have colors : ∀ (o : Color) (a b : Option Color), (a.isSome=true ↔ b.isSome=true) →
          (a=some o ↔ b=some o) → a≠b → a.map (flip o)=b := by
        decide
      change read out k=_
      rw [act,switched,if_pos path]
      exact colors o _ _ domain mask diff
    have keep {k} (path : ¬Path (Related w L x.val o) r k) : read z.val k=read x.val k := by
      change read out k=_; rw [act,switched,if_neg path]
    have fixZ : Fixed o z.val y.val := by
      intro k
      by_cases p : Path (Related w L x.val o) r k
      · rw [hit p]
      · rw [keep p]; exact fix k
    have smaller : cost z y<cost x y := by
      apply Finset.sum_lt_sum
      · intro k _
        by_cases p : Path (Related w L x.val o) r k
        · simp [hit p]
        · rw [keep p]
      · have self : Path (Related w L x.val o) r r := .refl _
        exact ⟨r,mem_keys inside,by simp [hit self,ne]⟩
    exact .trans (.edge (show One x z from ⟨o,r,root,act⟩))
      (ih (cost z y) (smaller.trans_le size.le) z fixZ rfl)
end ParityTunneling.MatchingPaths
