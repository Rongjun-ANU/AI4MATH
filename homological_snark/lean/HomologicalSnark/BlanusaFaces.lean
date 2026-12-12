import HomologicalSnark.SevenFaces
import HomologicalSnark.FlowerFaces
import HomologicalSnark.TightCuts

/-! Cellular face incidences of Blanusa 1 on either orientation type.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.BlanusaFaces
open Presentation SevenFaces
open FlowerCells.Cellular (Side cut Triangle)

/-- Adjacency paths in the dual. Both directions across an edge are available. -/
inductive DualPath (side : Fin m → Side F) : F → F → Prop
  | refl (a) : DualPath side a a
  | step (e : Fin m) : DualPath side (side e).1 (side e).2
  | symm {a b} : DualPath side a b → DualPath side b a
  | trans {a b c} : DualPath side a b → DualPath side b c → DualPath side a c

structure FaceMap (G : Presentation m) (F : Type) where
  side : Fin m → Side F
  corner : ∀ s ∈ G.stars, Triangle (side s.1) (side s.2.1) (side s.2.2)
  connected : ∀ a b, DualPath side a b

def FaceMap.boundary {G : Presentation m} (M : FaceMap G F) (u : F → Bool) : BitVec m :=
  (BitVec.ofBoolListLE (List.ofFn fun i => cut u (M.side i))).cast (by simp)

theorem boundary_bit {G : Presentation m} (M : FaceMap G F) (u : F → Bool) (i : Fin m) :
    (M.boundary u).getLsbD i.val = cut u (M.side i) := by
  simp only [FaceMap.boundary,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

private theorem zero_bit (j : Nat) : (0 : BitVec m).getLsbD j = false := by simp

theorem boundary_add {G : Presentation m} (M : FaceMap G F) (u v : F → Bool) :
    M.boundary (fun i => u i ^^ v i) = M.boundary u ^^^ M.boundary v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin m := ⟨j,hj⟩
  simp only [show j = i.val from rfl,BitVec.getLsbD_xor,boundary_bit,cut]
  cases u (M.side i).1 <;> cases u (M.side i).2 <;> cases v (M.side i).1 <;> cases v (M.side i).2 <;> rfl

theorem boundary_zero_iff {G : Presentation m} (M : FaceMap G F) (u : F → Bool) :
    M.boundary u = 0 ↔ ∀ a b, u a = u b := by
  have xx : ∀ x y : Bool, (x ^^ y) = false ↔ x = y := by decide
  constructor
  · intro h a b
    have along {a b} (p : DualPath M.side a b) : u a = u b := by
      induction p with
      | refl => rfl
      | step e =>
        apply (xx _ _).mp
        change cut u (M.side e) = false
        rw [← boundary_bit,h]; simp
      | symm _ ih => exact ih.symm
      | trans _ _ ih jh => exact ih.trans jh
    exact along (M.connected a b)
  · intro c
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let i : Fin m := ⟨j,hj⟩
    simp only [show j = i.val from rfl,boundary_bit,zero_bit,cut,c (M.side i).1 (M.side i).2]
    cases u (M.side i).2 <;> rfl

private theorem even_local {s : Star m} {x : BitVec m}
    (par : (x.getLsbD s.1.val ^^ x.getLsbD s.2.1.val ^^ x.getLsbD s.2.2.val) = false)
    (dist : s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2) :
    x &&& s.mask ∈ 0::s.pairs := by
  let a := s.1
  let b := s.2.1
  let c := s.2.2
  by_cases zero : x.getLsbD a.val = false ∧ x.getLsbD b.val = false ∧ x.getLsbD c.val = false
  · apply List.mem_cons.mpr; left
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let i : Fin m := ⟨j,hj⟩
    have bit (e : Fin m) : (Star.bit e).getLsbD j = decide (e = i) :=
      (bitAt e i).trans (decide_eq_decide.mpr ⟨Fin.ext, congrArg Fin.val⟩)
    simp only [Star.mask,BitVec.getLsbD_and,BitVec.getLsbD_or,bit,zero_bit]
    change (x.getLsbD i.val && ((decide (a=i) || decide (b=i)) || decide (c=i))) = false
    by_cases ha : a=i <;> by_cases hb : b=i <;> by_cases hc : c=i <;> simp_all
  · apply List.mem_cons_of_mem
    have rule : ∀ a b c : Bool, (a ^^ b ^^ c) = false → ¬ (a=false ∧ b=false ∧ c=false) →
        (!a).toNat + (!b).toNat + (!c).toNat = 1 := by decide
    have h : degreeAt s (~~~x) = 1 := by
      simpa only [degreeAt,BitVec.getLsbD_not,Fin.isLt,decide_true,Bool.true_and] using rule _ _ _ par zero
    simpa only [BitVec.not_not] using factor_complement_of_degree_one s (~~~x) dist h

theorem boundary_cycle_of_distinct {G : Presentation m} (M : FaceMap G F)
    (dist : ∀ s ∈ G.stars, s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2) (u : F → Bool) :
    G.IsCycle (M.boundary u) := by
  intro s hs
  apply even_local _ (dist _ hs)
  simp only [boundary_bit]
  exact FlowerCells.Cellular.triangle_parity u (M.corner s hs)

theorem boundary_cycle (M : FaceMap blanusaOne F) (u : F → Bool) : blanusaOne.IsCycle (M.boundary u) :=
  boundary_cycle_of_distinct M (by decide) u

def indicator (i j : Fin 7) := decide (j = i)
def facial (M : FaceMap blanusaOne (Fin 7)) (i : Fin 7) := M.boundary (indicator i)

private theorem distinct (M : FaceMap blanusaOne (Fin 7)) {i j : Fin 7} (eq : facial M i = facial M j) : i = j := by
  apply Classical.byContradiction
  intro ne
  have zero : M.boundary (fun f => indicator i f ^^ indicator j f) = 0 := by
    rw [boundary_add]; change facial M i ^^^ facial M j = 0
    rw [eq,BitVec.xor_self]; rfl
  have third : ∀ i j : Fin 7, ∃ k : Fin 7, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k,ki,kj⟩ := third i j
  have e := (boundary_zero_iff M _).mp zero i k
  simp [indicator,ne,ki,kj] at e

private theorem weight_count (t : Mask) : weight t =
    ((List.finRange 27).map (fun i => (t.getLsbD i.val).toNat)).sum := by
  have count {α : Type} (f : α → Bool) (l : List α) : (l.filter f).length = (l.map (fun i => (f i).toNat)).sum := by
    induction l with
    | nil => rfl
    | cons i is ih => cases h : f i <;> simp [h,ih,Nat.add_comm]
  exact count _ _

private theorem double_sum (as : List α) (bs : List β) (f : α → β → Nat) :
    (as.map (fun a => (bs.map (f a)).sum)).sum = (bs.map (fun b => (as.map (fun a => f a b)).sum)).sum := by
  have add (x y : β → Nat) (l : List β) :
      (l.map x).sum + (l.map y).sum = (l.map (fun i => x i + y i)).sum := by
    induction l with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons,List.sum_cons]; omega
  induction as with
  | nil =>
    change 0 = (bs.map (fun _ => 0)).sum
    induction bs with | nil => rfl | cons b bs ih => simpa only [List.map_cons,List.sum_cons,Nat.zero_add] using ih
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    exact add _ _ bs

private theorem budget (M : FaceMap blanusaOne (Fin 7)) :
    (((List.finRange 7).map (facial M)).map weight).sum ≤ 54 := by
  simp only [List.map_map,Function.comp_def,weight_count,facial,boundary_bit]
  rw [double_sum]
  have cap : ∀ a b : Fin 7, ((List.finRange 7).map (fun i => (cut (indicator i) (a,b)).toNat)).sum ≤ 2 := by decide
  have bound (es : List (Fin 27)) :
      (es.map (fun e => ((List.finRange 7).map (fun i => (cut (indicator i) (M.side e)).toNat)).sum)).sum ≤ 2*es.length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      have h : ((List.finRange 7).map (fun i => (cut (indicator i) (M.side e)).toNat)).sum ≤ 2 :=
        cap (M.side e).1 (M.side e).2
      simp only [List.map_cons,List.sum_cons,List.length_cons]; omega
  simpa using bound (List.finRange 27)

/-- For the seven actual face boundaries, a nonempty forbidden vector is a boundary.
The connected dual and the two sides of each edge force all packing hypotheses. -/
theorem seven_face_obstruction (M : FaceMap blanusaOne (Fin 7)) :
    ∃ u : Fin 7 → Bool, blanusaOne.Forbidden (M.boundary u) := by
  let xs := (List.finRange 7).map (facial M)
  have nd : xs.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 7).imp fun ne eq => ne (distinct M eq))
  have both (a) (ha : a ∈ xs) : blanusaOne.IsCycle a ∧ a ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    refine ⟨boundary_cycle M _,fun zero => ?_⟩
    have diff : ∀ i : Fin 7, ∃ j : Fin 7, j ≠ i := by decide
    obtain ⟨j,ne⟩ := diff i
    have e := (boundary_zero_iff M _).mp zero i j
    simp [indicator,ne] at e
  have cap (a) (ha : a ∈ xs) (b) (hb : b ∈ xs) (c) (hc : c ∈ xs) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      a &&& b &&& c = 0 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
    have ij : i ≠ j := fun eq => ab (congrArg (facial M) eq)
    have ik : i ≠ k := fun eq => ac (congrArg (facial M) eq)
    have jk : j ≠ k := fun eq => bc (congrArg (facial M) eq)
    have rule : ∀ i j k a b : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        (cut (indicator i) (a,b) && cut (indicator j) (a,b) && cut (indicator k) (a,b)) = false := by
      intro i j k a b ij ik jk
      simp only [cut,indicator]
      grind
    apply BitVec.eq_of_getLsbD_eq
    intro n hn
    let e : Fin 27 := ⟨n,hn⟩
    simp only [show n = e.val from rfl,BitVec.getLsbD_and,facial,boundary_bit,zero_bit]
    exact rule i j k (M.side e).1 (M.side e).2 ij ik jk
  rcases first_seven_faces xs (by simp [xs]) nd both (budget M) cap with ⟨a,ha,bad⟩|⟨a,ha,b,hb,_,bad⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact ⟨indicator i,bad⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨_,(boundary_add M (indicator i) (indicator j)).symm ▸ bad⟩

/-- Cellular degree-one homology, represented on graph cycles. -/
def faceSetoid {G : Presentation m} (M : FaceMap G F) : Setoid G.Cycle where
  r a b := ∃ u : F → Bool, a.val ^^^ b.val = M.boundary u
  iseqv := ⟨by
    intro a
    refine ⟨fun _ => false,?_⟩
    rw [BitVec.xor_self,(boundary_zero_iff M _).mpr (fun _ _ => rfl)]
    exact BitVec.eq_of_toNat_eq (by simp),
    by rintro a b ⟨u,h⟩; exact ⟨u,(BitVec.xor_comm _ _).trans h⟩,
    by
      rintro a b c ⟨u,hu⟩ ⟨v,hv⟩
      refine ⟨fun f => u f ^^ v f,?_⟩
      rw [boundary_add,← hu,← hv]
      calc _ = (a.val ^^^ c.val) ^^^ (b.val ^^^ b.val) := by simp
           _ = _ := by ac_rfl⟩

def faceClass {G : Presentation m} (M : FaceMap G F) (a : G.Cycle) : Quotient (faceSetoid M) :=
  Quotient.mk _ a

def SumFree {G : Presentation m} (M : FaceMap G F) := ∀ a b c : G.Cycle,
  G.Factor a.val → G.Factor b.val → G.Factor c.val → faceClass M (cycleSum a b) ≠ faceClass M c

theorem boundary_obstructs {G : Presentation m} (M : FaceMap G F) {u}
    (bad : G.Forbidden (M.boundary u)) : ¬ SumFree M := by
  obtain ⟨a,b,c,ha,hb,hc,eq⟩ := bad
  intro sf
  exact sf ⟨a,ha.isCycle⟩ ⟨b,hb.isCycle⟩ ⟨c,hc.isCycle⟩ ha hb hc
    (Quotient.sound (s := faceSetoid M) ⟨u,eq⟩)

theorem first_seven_faces_not_sum_free (M : FaceMap blanusaOne (Fin 7)) : ¬ SumFree M := by
  obtain ⟨_,bad⟩ := seven_face_obstruction M
  exact boundary_obstructs M bad

/-- Coordinates for cellular Betti number r. Addition is recorded on cycle representatives
and injectivity is on quotient classes. -/
structure HomologyBasis {G : Presentation m} (M : FaceMap G F) (r : Nat) where
  coordinates : Quotient (faceSetoid M) → BitVec r
  injective : ∀ a b, coordinates a = coordinates b → a = b
  add : ∀ a b, coordinates (faceClass M (cycleSum a b)) =
    coordinates (faceClass M a) ^^^ coordinates (faceClass M b)

theorem second_betti_four_not_sum_free (M : FaceMap blanusaTwo F) (basis : HomologyBasis M 4) :
    ¬ SumFree M := by
  let L : blanusaTwo.CycleMap 4 := ⟨fun a => basis.coordinates (faceClass M a),basis.add⟩
  intro sf
  apply blanusaTwo_no_rank_four_map L
  intro a b c ha hb hc zero
  let x : blanusaTwo.Cycle := ⟨a,ha.isCycle⟩
  let y : blanusaTwo.Cycle := ⟨b,hb.isCycle⟩
  let z : blanusaTwo.Cycle := ⟨c,hc.isCycle⟩
  apply sf x y z ha hb hc
  apply basis.injective
  rw [basis.add]
  apply BitVec.xor_eq_zero_iff.mp
  rw [show (0#4) = (0 : BitVec 4) by decide]
  simpa only [L,CycleMap.read,dite_eq_left ha.isCycle,dite_eq_left hb.isCycle,
    dite_eq_left hc.isCycle,x,y,z] using zero

end HomologicalSnark.BlanusaFaces
