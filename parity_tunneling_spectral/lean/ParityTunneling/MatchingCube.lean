import ParityTunneling.MonoNeighbors
import ParityTunneling.MixedFibers
import Mathlib.Data.Fintype.BigOperators

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The colorings with a given named matching independently choose a phase
on each complementary component. -/
namespace ParityTunneling.MatchingCube
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open SixOrbits PhysicalMoves WidthMoves RowColorings MatchingPaths SwitchConstruction
open MonoRings (State)
abbrev Fiber {L} (x : State L) (o : Color) := {y : State L // Fixed o x.val y.val}
abbrev Edge {L} (x : State L) (o : Color) := {k : Key // active o (read x.val k)=true}
private def relation {L} (x : State L) (o : Color) : Setoid (Edge x o) where
  r a b := Path (Related 6 L x.val o) a.val b.val
  iseqv := ⟨fun a => .refl a.val,fun h => .symm h,fun h g => .trans h g⟩
abbrev Component {L} (x : State L) (o : Color) := Quotient (relation x o)
def comp {L} {x : State L} {o} (k : Edge x o) : Component x o := Quotient.mk _ k
private def rowKeys (L : Nat) := ((List.range (L+2)).flatMap fun r =>
  (List.range 12).map (Key.cut r) ++ (List.range 12).map (Key.ring r)).toFinset
private theorem live_of_active {L} {x : State L} {o k} (h : active o (read x.val k)=true) : Live 6 L k :=
  (MonoRings.present x k).mp (Bool.and_eq_true_iff.mp h).1
private instance {L} (x : State L) (o : Color) : Finite (Edge x o) := by
  let f (a : Edge x o) : {k // k∈rowKeys L} := ⟨a.val,by
    have live := live_of_active a.property
    apply List.mem_toFinset.mpr
    cases e : a.val with
    | cut r j =>
      rw [e] at live
      exact List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (by have := live.1; omega),List.mem_append_left _
        (List.mem_map.mpr ⟨j,List.mem_range.mpr (by have := live.2; omega),rfl⟩)⟩
    | ring r j =>
      rw [e] at live
      have bound : rowSize 6 L r≤12 := by unfold rowSize; split <;> decide
      exact List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (by have := live.1; omega),List.mem_append_right _
        (List.mem_map.mpr ⟨j,List.mem_range.mpr (by have := live.2; omega),rfl⟩)⟩⟩
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (congrArg (fun z : {k // k∈rowKeys L} => z.val) e))
noncomputable instance {L} (x : State L) (o : Color) : Fintype (Component x o) := Fintype.ofFinite _
noncomputable def bit {L} {x : State L} {o} (y : Fiber x o) : Component x o → Bool := by
  classical
  apply Quotient.lift (fun k : Edge x o => decide (read x.val k.val≠read y.val.val k.val))
  intro a b h
  change Path (Related 6 L x.val o) a.val b.val at h
  have const {i j} (p : Path (Related 6 L x.val o) i j) :
      read x.val i=read y.val.val i ↔ read x.val j=read y.val.val j := by
    induction p with
    | refl => rfl
    | edge e => exact fixed_constant_on_link (Or.inr rfl) x y.val y.property e
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using not_congr (const h)
theorem bit_at {L} {x : State L} {o} (y : Fiber x o) (a : Edge x o) :
    bit y (comp a)=true ↔ read x.val a.val≠read y.val.val a.val := by
  classical
  change decide _=true ↔ _
  exact decide_eq_true_iff
private noncomputable def orig {L} (x : State L) : Paint := (exists_build x.val x.property).choose
private theorem built {L} (x : State L) : build 6 L (orig x)=x.val := (exists_build x.val x.property).choose_spec
private theorem orig_read {L} (x : State L) (k : Key) (h : Live 6 L k) : read x.val k=some (orig x k) := by
  conv_lhs => rw [← built x,read_build,if_pos h]
private noncomputable def selectKey {L} {x : State L} {o} (b : Component x o → Bool) (k : Key) : Color :=
  if h : active o (read x.val k)=true then
    if b (comp ⟨k,h⟩) then flip o (orig x k) else orig x k
  else orig x k
private theorem flip_self (o : Color) : flip o o=o := by cases o <;> rfl
private theorem select_proper {L} {x : State L} {o} (b : Component x o → Bool) : Proper 6 L (selectKey b) := by
  classical
  have src := (build_iff (Or.inr rfl) L (orig x)).mp ((built x) ▸ x.property)
  intro r hr i hi
  let star := incidence 6 L r i
  let S := spoke 6 L r i
  let A := Key.ring r ((i+rowSize 6 L r-1)%rowSize 6 L r)
  let B := Key.ring r i
  have m : S∈star ∧ A∈star ∧ B∈star := by change _∈incidence .. ∧ _; rw [incidence_eq hr hi]; simp [star,incidence_eq hr hi,S,A,B]
  have activeK (k) (hk : k∈star) : active o (read x.val k)=true ↔ orig x k≠o := by
    simp [orig_read x k (live_at (Or.inr rfl) hr hi k hk),active]
  have same : (∀ k∈star, selectKey b k=orig x k) ∨ (∀ k∈star, selectKey b k=flip o (orig x k)) := by
    by_cases hit : ∃ (a : Edge x o), a.val∈star ∧ b (comp a)=true
    · right
      obtain ⟨a,ha,on⟩ := hit
      intro k hk
      by_cases h : active o (read x.val k)=true
      · have eq : comp a=comp (⟨k,h⟩ : Edge x o) :=
          Quotient.sound (Path.edge ⟨⟨r,i,ha,hk⟩,a.property,h⟩)
        simp [selectKey,h,← eq,on]
      · have eq : orig x k=o := Classical.byContradiction (fun ne => h ((activeK k hk).mpr ne))
        simp [selectKey,h,eq,flip_self]
    · left
      intro k hk
      by_cases h : active o (read x.val k)=true
      · have no : ¬b (comp ⟨k,h⟩)=true := fun on => hit ⟨⟨k,h⟩,hk,on⟩
        simp [selectKey,h,no]
      · simp [selectKey,h]
  have proper : vertexProper (some (orig x S)) (some (orig x A)) (some (orig x B)) := src r hr i hi
  change vertexProper (some (selectKey b S)) (some (selectKey b A)) (some (selectKey b B))
  rcases same with keep|swapped
  · rwa [keep S m.1,keep A m.2.1,keep B m.2.2]
  · rw [swapped S m.1,swapped A m.2.1,swapped B m.2.2]
    obtain ⟨a,d,f,ha,hd,hf,ad,df,fa⟩ := proper
    have inj : ∀ (a b : Color), flip o a=flip o b ↔ a=b := by cases o <;> decide
    exact ⟨_,_,_,rfl,rfl,rfl,fun h => ad ((Option.some.inj ha).symm.trans ((inj ..).mp h |>.trans (Option.some.inj hd))),
      fun h => df ((Option.some.inj hd).symm.trans ((inj ..).mp h |>.trans (Option.some.inj hf))),
      fun h => fa ((Option.some.inj hf).symm.trans ((inj ..).mp h |>.trans (Option.some.inj ha)))⟩
noncomputable def realize {L} {x : State L} {o} (b : Component x o → Bool) : Fiber x o := by
  classical
  let y : State L := ⟨build 6 L (selectKey b),(build_iff (Or.inr rfl) L _).mpr (select_proper b)⟩
  refine ⟨y,fun k => ?_⟩
  change read x.val k=some o ↔ read (build 6 L (selectKey b)) k=some o
  rw [read_build]
  by_cases live : Live 6 L k
  · rw [if_pos live,orig_read x k live]
    simp only [Option.some.injEq,selectKey]
    split
    · split
      · exact (by decide : ∀ (o a : Color), a=o ↔ flip o a=o) o _
      · rfl
    · rfl
  · simp [live,MonoRings.absent x live]
theorem realize_bit {L} {x : State L} {o} (b : Component x o → Bool) : bit (realize b)=b := by
  funext v
  induction v using Quotient.inductionOn with | _ a =>
    apply Bool.eq_iff_iff.mpr
    change bit (realize b) (comp a)=true ↔ _
    rw [bit_at]
    have live := live_of_active a.property
    change read x.val a.val≠read (build 6 L (selectKey b)) a.val ↔ _
    rw [orig_read x _ live,read_build,if_pos live]
    have ne : orig x a.val≠o := by simpa [active,orig_read x _ live] using a.property
    have diff := (by decide : ∀ (o c : Color), c≠o → c≠flip o c) o _ ne
    cases e : b (comp a) <;> simp [selectKey,a.property,e,diff,comp] at *

theorem at_most_three {L} {x : State L} {o} (few : Nat.card (Fiber x o)<16) :
    Fintype.card (Component x o)≤3 := by
  classical
  have emb := Nat.card_le_card_of_injective (realize (x:=x) (o:=o)) (fun a b e =>
    (realize_bit a).symm.trans ((congrArg bit e).trans (realize_bit b)))
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool] at emb
  by_contra! hn
  have many := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤Fintype.card (Component x o) by omega)
  omega

def swapName (o : Color) : Names where
  toFun := flip o
  invFun := flip o
  left_inv := (by decide : ∀ (o a : Color), flip o (flip o a)=a) o
  right_inv := (by decide : ∀ (o a : Color), flip o (flip o a)=a) o
private theorem coe_swap (o : Color) : (⇑(swapName o))=flip o := rfl
private def opposite {L} {x : State L} {o} (y : Fiber x o) : Fiber x o :=
  ⟨swapName o • y.val,fun k => (y.property k).trans (by
    rw [read_names,coe_swap]
    exact (by decide : ∀ (o : Color) (a : Option Color), a=some o ↔ a.map (flip o)=some o) o _)⟩
private theorem read_on {L} {x : State L} {o} (y : Fiber x o) (a : Edge x o) (on : bit y (comp a)=true) :
    read y.val.val a.val=(read x.val a.val).map (flip o) := by
  have live := live_of_active a.property
  have support := (MonoRings.present y.val a.val).mpr live
  exact (by decide : ∀ (o : Color) (u v : Option Color), active o u=true → v.isSome=true →
    (u=some o ↔ v=some o) → u≠v → v=u.map (flip o)) o _ _ a.property support (y.property _) ((bit_at y a).mp on)
private theorem read_off {L} {x : State L} {o} (y : Fiber x o) {k : Key}
    (off : ¬active o (read x.val k)=true) : read x.val k=read y.val.val k := by
  have eq : ((read x.val k).isSome=true ↔ (read y.val.val k).isSome=true) :=
    (MonoRings.present x k).trans (MonoRings.present y.val k).symm
  exact (by decide : ∀ (o : Color) (u v : Option Color), ¬active o u=true →
    (u.isSome=true ↔ v.isSome=true) → (u=some o ↔ v=some o) → u=v) o _ _ off eq (y.property k)
private theorem opp_bit {L} {x : State L} {o} (y : Fiber x o) (v : Component x o) :
    bit (opposite y) v= !(bit y v) := by
  induction v using Quotient.inductionOn with | _ a =>
    change bit (opposite y) (comp a)= !(bit y (comp a))
    apply Bool.eq_iff_iff.mpr
    rw [bit_at]
    change (read x.val a.val≠read (swapName o • y.val).val a.val) ↔ _
    rw [read_names,coe_swap]
    cases e : bit y (comp a) with
    | false =>
      have same : read x.val a.val=read y.val.val a.val := Classical.byContradiction
        (fun ne => (Bool.eq_false_iff.mp e) ((bit_at y a).mpr ne))
      have moved := (by decide : ∀ (o : Color) (u : Option Color), active o u=true → u≠u.map (flip o)) o _ a.property
      simpa only [← same,Bool.not_false,iff_true] using moved
    | true =>
      rw [read_on y a e]
      have twice := (by decide : ∀ (o : Color) (u : Option Color), (u.map (flip o)).map (flip o)=u) o (read x.val a.val)
      simpa only [Bool.not_true,Bool.false_eq_true,iff_false,not_not] using twice.symm
private noncomputable def support {L} {x : State L} {o} (y : Fiber x o) : Finset (Component x o) :=
  Finset.univ.filter fun v => bit y v=true
private theorem same_orbit_opp {L} {x : State L} {o} (y : Fiber x o) :
    (Quotient.mk _ (opposite y).val : Orbits L .all)=Quotient.mk _ y.val := Quotient.sound ⟨swapName o,rfl⟩
private theorem active_path {L} {x : State L} {o} {a b : Key}
    (p : Path (Related 6 L x.val o) a b) : (active o (read x.val a)=true ↔ active o (read x.val b)=true) := by
  induction p with
  | refl => rfl
  | edge e => exact iff_of_true e.2.1 e.2.2
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
private theorem small_move {L} {x : State L} {o} (y : Fiber x o) (small : (support y).card≤1)
    (distinct : (Quotient.mk _ x : Orbits L .all)≠Quotient.mk _ y.val) : Single L x.val y.val.val := by
  classical
  have changed : ∃ k, read x.val k≠read y.val.val k := Classical.byContradiction (fun no =>
    distinct (congrArg (Quotient.mk _) (read_injective _ _ (fun k => Classical.byContradiction (fun ne => no ⟨k,ne⟩)))))
  obtain ⟨root,diff⟩ := changed
  have activeR : active o (read x.val root)=true := Classical.byContradiction (fun off => diff (read_off y off))
  let a : Edge x o := ⟨root,activeR⟩
  have ar : comp a∈support y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(bit_at y a).mpr diff⟩
  have eq (b : Edge x o) : bit y (comp b)=true ↔ Path (Related 6 L x.val o) root b.val := by
    have one : (support y).card=1 := by have := Finset.card_pos.mpr ⟨_,ar⟩; omega
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp one
    have va : comp a=v := Finset.mem_singleton.mp (hv ▸ ar)
    have mem : bit y (comp b)=true ↔ comp b=v := calc
      _ ↔ comp b∈support y := by simp [support]
      _ ↔ _ := by rw [hv,Finset.mem_singleton]
    rw [mem,← va]
    exact ⟨fun e => Quotient.exact e.symm,fun p => (Quotient.sound p).symm⟩
  refine ⟨o,root,activeR,fun k => ?_⟩
  change read y.val.val k=switched 6 L x.val o root k
  by_cases path : Path (Related 6 L x.val o) root k
  · let b : Edge x o := ⟨k,(active_path path).mp activeR⟩
    rw [switched,if_pos path]; exact read_on y b ((eq b).mpr path)
  · rw [switched,if_neg path]
    by_cases hk : active o (read x.val k)=true
    · let b : Edge x o := ⟨k,hk⟩
      exact (Classical.byContradiction (fun ne => path ((eq b).mp ((bit_at y b).mpr ne)))).symm
    · exact (read_off y hk).symm

/-- When at most three complementary components are present, every
different orbit sharing this matching is reached by one physical switch. -/
theorem adjacent_of_small {L} {x : State L} {o} (y : Fiber x o) (few : Nat.card (Fiber x o)<16)
    (distinct : (Quotient.mk _ x : Orbits L .all)≠Quotient.mk _ y.val) :
    (graph L .all).Adj (Quotient.mk _ x) (Quotient.mk _ y.val) := by
  classical
  have rank := at_most_three few
  have compl : support (opposite y)=(support y)ᶜ := by ext v; simp [support,opp_bit]
  by_cases small : (support y).card≤1
  · exact ⟨distinct,x,y.val,rfl,rfl,small_move y small distinct⟩
  · have sizes := Finset.card_add_card_compl (support y)
    have oppositeSmall : (support (opposite y)).card≤1 := by rw [compl]; omega
    have rep := same_orbit_opp y
    exact ⟨distinct,x,(opposite y).val,rfl,rep,small_move _ oppositeSmall (fun e => distinct (e.trans rep))⟩
end ParityTunneling.MatchingCube
