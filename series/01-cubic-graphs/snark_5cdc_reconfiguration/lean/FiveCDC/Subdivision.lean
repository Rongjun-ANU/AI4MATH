-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Moves
namespace FiveCDC.P
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def point (x : Index) : State petersen := state ⟨rep x,good x⟩

theorem point_bijective : Function.Bijective point := by
  constructor
  · exact fun _ _ h => sep (state_eq.mp h)
  intro y
  obtain ⟨x,h⟩ := exhaustive y.out.val y.out.property
  exact ⟨x,((state_eq (A := ⟨rep x,good x⟩) (B := y.out)).mpr h).trans y.out_eq⟩

theorem sound {x y : Index} (ne : ¬Same (rep x) (rep y)) (s : Step petersen (rep x) (rep y)) :
    AdjP x y := by
  rcases s with h | ⟨i,j,c,m,h⟩
  · contradiction
  let t := diffM x i j
  have td : bits t = diff (rep x) i j := bits_xor _ _
  have he : petersen.even (bits t) := td.symm ▸
    (show petersen.even (diff (rep x) i j) from petersen.plus ((good x).1 i) ((good x).1 j))
  obtain ⟨r,hr⟩ := encode _ he
  obtain ⟨l,hl⟩ := encode _ m.1.1
  let w := row (c 0) (c 1) l
  have proper : Proper t w := by
    refine ⟨fun z => m.1.2.1 (hl.trans ((congrArg bits z).trans bits_zero)),fun z => ?_,?_⟩
    · exact ne ((m.trivial_iff.mpr (hl.trans ((congrArg bits z).trans td))).trans h)
    · apply (sub_iff _ _).mp
      rw [td, show bits w = c from hl.symm]
      exact m.2
  have opt : left t ≠ 0 ∧ (w = left t ∨ w = right t) := by
    have rt := bits_inj hr
    exact rt.symm ▸ options (bits t 0) (bits t 1) r (c 0) (c 1) l (rt ▸ proper)
  obtain ⟨n,hn,hlf,hrt⟩ := sound_test x.1 x.2 i j opt.1
  have same : Same (flip (rep x) i j c) (rep (x.1,n)) := by
    rw [hl]
    apply jumps_same
    · exact hl ▸ m
    · change Jumps x i j w (x.1,n)
      rcases opt.2 with a | a
      · rw [a]; exact hlf
      · rw [a]; exact hrt
  have eq : y = (x.1,n) := sep (h.symm.trans same)
  rw [eq]; exact ⟨rfl,hn⟩

theorem complete {x y : Index} (h : AdjP x y) :
    ¬Same (rep x) (rep y) ∧ Step petersen (rep x) (rep y) := by
  constructor
  · intro hs
    have k := h.2
    rw [sep hs] at k
    exact (show ∀ u : Fin 25, incidenceB u u ≠ true by decide +kernel) _ k
  · obtain ⟨i,j,_,sub,a,q⟩ := complete_test x.1 x.2 y.2 h.2
    let t := diffM x i j
    have m : Move petersen (rep x) i j (bits (left t)) := by
      refine ⟨circuit_of_atom a,?_⟩
      rw [show diff (rep x) i j = bits t from (bits_xor _ _).symm]
      exact (sub_iff _ _).mpr sub
    have eq : (x.1,y.2) = y := Prod.ext h.1 rfl
    exact .inr ⟨i,j,_,m,jumps_same m (eq ▸ q)⟩

/-- All 2,500 possible ordered adjacencies are characterized without an oracle. -/
theorem subdivision (x y : Index) : Adj (point x) (point y) ↔ AdjP x y := by
  unfold point
  rw [adj_state]
  exact ⟨fun ⟨n,k⟩ => sound n k,complete⟩

def parent (u : Fin 25) : Fin 25 :=
  match u.val with
  | 0 => 0
  | 1 => 15
  | 2 => 18
  | 3 => 21
  | 4 => 22
  | 5 => 23
  | 6 => 24
  | 7 => 10
  | 8 => 11
  | 9 => 12
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 5
  | 14 => 6
  | 15 => 9
  | 16 => 2
  | 17 => 6
  | 18 => 8
  | 19 => 3
  | 20 => 3
  | 21 => 7
  | 22 => 9
  | 23 => 8
  | _ => 7
theorem parent_path (b : Bool) (u : Fin 25) :
    Path petersen (rep (b,u)) (rep (b,parent u)) := by
  have check : ∀ v : Fin 25, v = parent v ∨ incidenceB v (parent v) = true := by decide +kernel
  apply Path.one
  rcases check u with h | h
  · rw [← h]; exact .inl (Same.refl _)
  exact (complete (x := (b,u)) (y := (b,parent u)) ⟨rfl,h⟩).2

theorem to_root (b : Bool) (u : Fin 25) :
    Path petersen (rep (b,u)) (rep (b,0)) := by
  have k : ∀ v : Fin 25, parent (parent (parent (parent (parent v)))) = 0 := by decide +kernel
  have r := (((((parent_path b u).concat (parent_path b _)).concat
    (parent_path b _)).concat (parent_path b _)).concat (parent_path b _))
  rw [k] at r
  exact r

theorem invariant {A B : Lab E} (h : Path petersen A B) :
    ∀ x y, Same (rep x) A → Same (rep y) B → x.1 = y.1 := by
  induction h with
  | one h =>
    intro x y a b
    by_cases eq : Same (rep x) (rep y)
    · rw [sep eq]
    exact (sound eq ((h.before a).after b.symm)).1
  | concat a _ i j =>
    intro x y u w
    obtain ⟨z,hz⟩ := exhaustive _ (a.valid (u.valid (good x)))
    exact (i x z u hz).trans (j z y hz w)

theorem two_components (x y : Index) :
    Path petersen (rep x) (rep y) ↔ x.1 = y.1 := by
  refine ⟨fun h => invariant h x y (.refl _) (.refl _),fun h => ?_⟩
  have e := to_root x.1 x.2
  have q := to_root y.1 y.2
  have z : rep (x.1,0) = rep (y.1,0) := by rw [h]
  rw [z] at e
  exact e.concat q.symm

def basin (b : Bool) : Cluster petersen := part (point (b,0))
theorem basin_eq (x : Index) : part (point x) = basin x.1 := by
  unfold basin point
  rw [part_state,part_state]
  exact cluster_eq.mpr (to_root _ _)
theorem basin_bijective : Function.Bijective basin := by
  constructor
  · intro b d h
    unfold basin point at h
    rw [part_state,part_state] at h
    exact (two_components (b,0) (d,0)).mp (cluster_eq.mp h)
  · intro k
    obtain ⟨x,h⟩ := point_bijective.2 (state k.out)
    exact ⟨x.1,(basin_eq x).symm.trans (by rw [h,part_state]; exact k.out_eq)⟩

theorem basin_size (b : Bool) : size (basin b) = 25 := by
  unfold size
  rw [← Equiv.sum_comp (Equiv.ofBijective _ point_bijective),Fintype.sum_prod_type,Fintype.sum_bool]
  have q (c : Bool) (u : Fin 25) :
      part (point (c,u)) = basin b ↔ c = b := by
    rw [basin_eq, basin_bijective.1.eq_iff]
  cases b <;> simp [q]

theorem initial : Counts petersen 0 := by
  constructor
  · unfold total
    rw [← Fintype.card_congr (Equiv.ofBijective _ point_bijective),Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin]
    rfl
  · unfold kappa
    rw [← Fintype.card_congr (Equiv.ofBijective _ basin_bijective),Fintype.card_bool]
    rfl
  · intro r
    unfold frequency
    rw [← Equiv.sum_comp (Equiv.ofBijective _ basin_bijective), Fintype.sum_bool]
    change (if size (basin true) = _ then 1 else 0) + (if size (basin false) = _ then 1 else 0) = _
    rw [basin_size,basin_size]
    cases r with
    | zero => simp
    | succ r =>
      have ne : 25 ≠ 25 * 2^(r+1) := by rw [Nat.pow_succ,← Nat.mul_assoc]; omega
      simp [ne]
  · intro k
    obtain ⟨b,rfl⟩ := basin_bijective.2 k
    exact ⟨0,le_rfl,by simp [basin_size]⟩

theorem corollary42 {D : Type} [Fintype D] {G : Code D} {t : ℕ} (h : Expansions petersen G t) :
    NoFour G ∧ Counts G t := (iterated covered noFour initial h).2
end
end FiveCDC.P
