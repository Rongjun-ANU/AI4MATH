import HomologicalSnark.CellularBetti
import HomologicalSnark.BipartiteCovers
import HomologicalSnark.AlternatingSpace
import HomologicalSnark.TaitColouring

/-! The cycle and even-cycle dimensions and the upper bound following Definition 1.1.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

noncomputable section
namespace HomologicalSnark.RankBound
open Presentation BridgelessMatching CutDecomposition CellularBetti Module Matrix
open scoped Matrix

variable {G : Presentation m} (I : EdgeIncidence G)

/-- A two-colouring of the vertices yields a three-edge-colouring by
splitting the edges into three disjoint perfect matchings. -/
theorem tait_of_bipartite (colour : Fin G.stars.length → Bool)
    (bi : ∀ e, colour (I.ends e 0) ≠ colour (I.ends e 1)) : TaitColorable G := by
  classical
  let p (v : Fin G.stars.length) := colour v = true
  let L := {v // p v}
  let R := {v // ¬ p v}
  let left (e : Fin m) : L := if h : p (I.ends e 0) then ⟨I.ends e 0,h⟩
    else ⟨I.ends e 1,by
      unfold p at h ⊢
      exact (show ∀ a b : Bool, a ≠ b → a ≠ true → b = true by decide) _ _ (bi e) h⟩
  let right (e : Fin m) : R := if h : p (I.ends e 0) then ⟨I.ends e 1,fun h' => bi e (h.trans h'.symm)⟩
    else ⟨I.ends e 0,h⟩
  let a := Fintype.equivFin L
  let b := Fintype.equivFin R
  let vertices := (Equiv.sumCompl p).symm.trans (Equiv.sumCongr a b)
  have both (v : Fin G.stars.length) (e : Fin m) :
      e ∈ starList G.stars[v.val] ↔ v = (left e).val ∨ v = (right e).val := by
    rw [incident_ends I v e]
    by_cases h : p (I.ends e 0) <;> simp [left,right,h,or_comm]
  let P : BipartiteCovers.Bipartition G (Fintype.card L) (Fintype.card R) := {
    active := Finset.univ
    vertex := vertices
    src := fun e => a (left e)
    dst := fun e => b (right e)
    distinct := fun s hs => by simpa [starList,and_assoc] using I.distinct s hs
    incident := fun v e => by
      rw [both]
      by_cases hv : p v
      · have diff : v ≠ (right e).val := fun eq => (right e).property (eq ▸ hv)
        simp [vertices,Equiv.sumCompl_symm_apply_of_pos hv,diff,Subtype.ext_iff,eq_comm]
      · have diff : v ≠ (left e).val := fun eq => hv (eq ▸ (left e).property)
        simp [vertices,Equiv.sumCompl_symm_apply_of_neg hv,diff,Subtype.ext_iff,eq_comm] }
  obtain ⟨x,y,z,hx,hy,hz,once⟩ := BipartiteCovers.three_matchings P
  apply (tait_colourable_iff_zero_forbidden _ I.distinct).mpr
  refine ⟨~~~x,~~~y,~~~z,hx,hy,hz,?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have one := once ⟨i,hi⟩
  simp only [multiplicity,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at one
  simp only [BitVec.getLsbD_xor,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  rw [show (0 : BitVec m).getLsbD i = false by simp]
  exact (show ∀ i j k : Bool, i.toNat + (j.toNat + k.toNat) = 1 →
    ((!i) ^^ (!j) ^^ (!k)) = false by decide) _ _ _ one

private theorem connected (conn : (supportGraph (edgeList I)).Connected) :
    ConnectedEnds (fun e => I.ends e 0) (fun e => I.ends e 1) := by
  intro u h a b
  have adjacent {v w} (adj : (supportGraph (edgeList I)).Adj v w) : u v = u w := by
    obtain ⟨p,hp,orient⟩ := List.mem_flatMap.mp adj.2
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
    simp only [Prod.swap_prod_mk,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at orient
    rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h e
    · exact (h e).symm
  obtain ⟨p⟩ := conn.preconnected a b
  induction p with
  | nil => rfl
  | cons h _ ih => exact (adjacent h).trans ih

abbrev B := incidence (fun e => I.ends e 0) (fun e => I.ends e 1)

/-- The extra column records total edge parity. -/
def augmented : Matrix (Fin m) (Option (Fin G.stars.length)) K :=
  fun e v => v.elim 1 (B I e)

private theorem eval_augmented (x : Option (Fin G.stars.length) → K) (e : Fin m) :
    (augmented I).mulVecLin x e =
      x none + (x (some (I.ends e 0)) + x (some (I.ends e 1))) := by
  change (∑ v, augmented I e v * x v) = _
  rw [Fintype.sum_option]
  change 1 * x none + (∑ v, ((if I.ends e 0 = v then 1 else 0) +
    (if I.ends e 1 = v then 1 else 0)) * x (some v)) = _
  simp [add_mul,Finset.sum_add_distrib,ite_mul]

private theorem augmented_rank (conn : (supportGraph (edgeList I)).Connected)
    (nc : ¬ TaitColorable G) : (augmented I).rank = G.stars.length := by
  let d := (augmented I).mulVecLin
  let v := Classical.choice conn.nonempty
  have eq (x : LinearMap.ker d) (e : Fin m) :
      x.val none + (x.val (some (I.ends e 0)) + x.val (some (I.ends e 1))) = 0 :=
    (eval_augmented I x.val e).symm.trans (congrFun (show d x.val = 0 from x.property) e)
  have zero (x : LinearMap.ker d) : x.val none = 0 := by
    by_contra h
    apply nc
    apply tait_of_bipartite I (fun a => decide (x.val (some a) = 1))
    intro e
    exact (show ∀ i j k : K, i ≠ 0 → i + (j+k) = 0 →
      decide (j=1) ≠ decide (k=1) by decide) _ _ _ h (eq x e)
  have equal (x : LinearMap.ker d) (a b) : x.val (some a) = x.val (some b) := by
    apply connected I conn (fun v => x.val (some v)) _ a b
    intro e
    have q := eq x e
    rw [zero,zero_add] at q
    exact (show ∀ p q : K, p + q = 0 → p = q by decide) _ _ q
  let ev : LinearMap.ker d ≃ₗ[K] K :=
    { toFun := fun x => x.val (some v)
      invFun := fun k => ⟨fun a => a.elim 0 (fun _ => k),by
        apply LinearMap.mem_ker.mpr
        funext e
        rw [show d = _ from rfl,eval_augmented]
        exact (show ∀ z : K, 0 + (z+z) = 0 by decide) k⟩
      left_inv := fun x => Subtype.ext (funext fun a => by
        cases a with
        | none => exact (zero x).symm
        | some b => exact equal x v b)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have dim := LinearMap.finrank_range_add_finrank_ker d
  rw [ev.finrank_eq,finrank_self,finrank_pi,Fintype.card_option,Fintype.card_fin] at dim
  exact Nat.succ.inj dim

def vec (x : BitVec m) : Fin m → K := fun i => if x.getLsbD i.val then 1 else 0

theorem vec_add (x y : BitVec m) : vec (x ^^^ y) = vec x + vec y := by
  funext e
  simp only [vec,BitVec.getLsbD_xor,Pi.add_apply]
  exact (show ∀ a b : Bool, (if a ^^ b then (1:K) else 0) =
    (if a then 1 else 0) + (if b then 1 else 0) by decide) _ _

private theorem vec_inj : Function.Injective (vec (m := m)) := by
  intro x y h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h' := congrFun h ⟨i,hi⟩
  exact (show ∀ a b : Bool, (if a then (1:K) else 0) = (if b then 1 else 0) →
    a = b by decide) _ _ h'

private def pack (u : Fin m → K) : BitVec m :=
  BipartiteCovers.bits (Finset.univ.filter fun i => u i = 1)

private theorem unpack (u : Fin m → K) : vec (pack u) = u := by
  funext i
  simp only [vec,pack,BipartiteCovers.bits_at,decide_eq_true_eq,Finset.mem_filter,
    Finset.mem_univ,true_and]
  exact (show ∀ a : K, (if a = 1 then 1 else 0) = a by decide) _

private theorem star_parity (x : BitVec m) (s : Star m)
    (hd : s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2) :
    x &&& s.mask ∈ 0 :: s.pairs ↔ vec x s.1 + (vec x s.2.1 + vec x s.2.2) = 0 := by
  have zero : x &&& s.mask = 0 ↔ x.getLsbD s.1.val = false ∧
      x.getLsbD s.2.1.val = false ∧ x.getLsbD s.2.2.val = false := by
    constructor
    · intro h
      have bit (i : Fin m) := congrArg (fun z : BitVec m => z.getLsbD i.val) h
      have A := bit s.1
      have B := bit s.2.1
      have C := bit s.2.2
      simp only [Star.mask,BitVec.getLsbD_and,BitVec.getLsbD_or,bitAt,
        decide_true,Bool.true_or,Bool.or_true,Bool.and_true] at A B C
      exact ⟨A.trans (by simp),B.trans (by simp),C.trans (by simp)⟩
    · rintro ⟨ha,hb,hc⟩
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have atBit (a : Fin m) : (Star.bit a).getLsbD j = decide (a.val = j) := bitAt a ⟨j,hj⟩
      simp only [Star.mask,BitVec.getLsbD_and,BitVec.getLsbD_or,atBit,
        show (0 : BitVec m).getLsbD j = false by simp]
      by_cases h : s.1.val = j
      · subst j; rw [ha]; rfl
      by_cases k : s.2.1.val = j
      · subst j; rw [hb]; rfl
      by_cases l : s.2.2.val = j
      · subst j; rw [hc]; rfl
      simp [h,k,l]
  have pair : x &&& s.mask ∈ s.pairs ↔ degreeAt s (~~~x) = 1 := by
    simpa only [BitVec.not_not] using matching_at_star_iff (x := ~~~x) hd
  rw [List.mem_cons,zero,pair]
  simp only [degreeAt,BitVec.getLsbD_not,Fin.isLt,decide_true,Bool.true_and,vec]
  exact (show ∀ a b c : Bool, ((a = false ∧ b = false ∧ c = false) ∨
    (!a).toNat + (!b).toNat + (!c).toNat = 1) ↔ (if a then (1:K) else 0) +
      ((if b then 1 else 0) + (if c then 1 else 0)) = 0 by decide) _ _ _

/-- Binary cycle space, as the kernel of the vertex boundary. -/
abbrev cycles := LinearMap.ker (B I)ᵀ.mulVecLin

/-- The extra row imposes the zero parity condition. -/
abbrev evenCycles := LinearMap.ker (augmented I)ᵀ.mulVecLin

private theorem row (u : Fin m → K) (v : Fin G.stars.length) :
    (B I)ᵀ.mulVecLin u v =
      u G.stars[v.val].1 + (u G.stars[v.val].2.1 + u G.stars[v.val].2.2) := by
  let s := G.stars[v.val]
  have eq (e : Fin m) : B I e v * u e = if e ∈ starList s then u e else 0 := by
    simp only [s,incident_ends I v e]
    change ((if I.ends e 0 = v then (1:K) else 0) + (if I.ends e 1 = v then 1 else 0)) * u e = _
    have ne := Edmonds.loopless I e
    by_cases a : v = I.ends e 0
    · subst v; simp [ne,Ne.symm ne]
    by_cases b : v = I.ends e 1
    · subst v; simp [ne,Ne.symm ne]
    simp [a,b,Ne.symm a,Ne.symm b]
  have nd : (starList s).Nodup := by
    simpa [starList,and_assoc,s] using I.distinct s (List.getElem_mem ..)
  change (∑ e : Fin m, B I e v * u e) = _
  simp_rw [eq]
  rw [← Finset.sum_filter,show (Finset.univ.filter fun e => e ∈ starList s) =
    (starList s).toFinset by ext; simp,List.sum_toFinset _ nd]
  simp [s,starList]

theorem cycle_iff (x : BitVec m) : G.IsCycle x ↔ vec x ∈ cycles I := by
  rw [cycles,LinearMap.mem_ker,funext_iff]
  constructor
  · intro h v
    rw [row]
    exact (star_parity x _ (I.distinct _ (List.getElem_mem ..))).mp (h _ (List.getElem_mem ..))
  · intro h s hs
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
    apply (star_parity x _ (I.distinct _ hs)).mpr
    specialize h ⟨j,hj⟩
    rw [row] at h
    exact h

theorem even_cycle_iff (x : BitVec m) : EvenCycle G x ↔ vec x ∈ evenCycles I := by
  have all (e : Fin m) : e ∈ G.stars.flatMap starList :=
    List.mem_flatMap.mpr ⟨_,List.getElem_mem ..,(incident_ends I _ _).mpr (.inl rfl)⟩
  have count : (augmented I)ᵀ.mulVecLin (vec x) none = (activeSize G x : K) := by
    change (∑ e, (1:K) * vec x e) = _
    simp only [activeSize,all,ite_true,Nat.cast_sum,one_mul]
    apply Finset.sum_congr rfl
    intro e _
    unfold vec
    cases x.getLsbD e.val <;> simp
  rw [EvenCycle,cycle_iff I,evenCycles,cycles,LinearMap.mem_ker,LinearMap.mem_ker,
    even_iff_two_dvd,← ZMod.natCast_eq_zero_iff,← count]
  constructor
  · rintro ⟨h,k⟩
    funext v
    cases v with
    | none => exact k
    | some a => exact congrFun h a
  · intro h
    exact ⟨funext fun a => congrFun h (some a),congrFun h none⟩

/-- Equivalence between the manuscript's mask representation of cycles
and the kernel of the binary incidence map. Addition is given by `vec_add`. -/
def cycle_equiv : G.Cycle ≃ cycles I where
  toFun x := ⟨vec x.val,(cycle_iff I _).mp x.property⟩
  invFun y := ⟨pack y.val,(cycle_iff I _).mpr (by rw [unpack]; exact y.property)⟩
  left_inv x := Subtype.ext (vec_inj (unpack _))
  right_inv y := Subtype.ext (unpack _)

/-- The same equivalence restricted to masks of even total edge cardinality. -/
def even_cycle_equiv : {x // EvenCycle G x} ≃ evenCycles I where
  toFun x := ⟨vec x.val,(even_cycle_iff I _).mp x.property⟩
  invFun y := ⟨pack y.val,(even_cycle_iff I _).mpr (by rw [unpack]; exact y.property)⟩
  left_inv x := Subtype.ext (vec_inj (unpack _))
  right_inv y := Subtype.ext (unpack _)

include I in
theorem handshaking : 2 * m = 3 * G.stars.length := by
  have flat {α β} (xs : List α) (f : α → List β) (k : Nat) (h : ∀ a, (f a).length = k) :
      (xs.flatMap f).length = k * xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [h,ih,Nat.mul_add,add_comm]
  have size := I.flags.length_eq
  rw [flat _ _ 2 (fun _ => rfl),flat _ _ 3 (fun _ => rfl),List.length_finRange,
    List.length_finRange] at size
  exact size

theorem cycle_dimension (conn : (supportGraph (edgeList I)).Connected) :
    finrank K (cycles I) = m - G.stars.length + 1 := by
  let _ := conn.nonempty
  have p : (B I).rank + 1 = G.stars.length := by
    simpa using incidence_rank _ _ (connected I conn)
  have dim := LinearMap.finrank_range_add_finrank_ker (B I)ᵀ.mulVecLin
  change (B I)ᵀ.rank + finrank K (cycles I) = _ at dim
  rw [rank_transpose,finrank_pi,Fintype.card_fin] at dim
  have hs := handshaking I
  omega

theorem even_cycle_dimension (conn : (supportGraph (edgeList I)).Connected)
    (nc : ¬ TaitColorable G) :
    finrank K (evenCycles I) + 1 = finrank K (cycles I) ∧
    finrank K (evenCycles I) = G.stars.length / 2 := by
  have dim := LinearMap.finrank_range_add_finrank_ker (augmented I)ᵀ.mulVecLin
  change (augmented I)ᵀ.rank + finrank K (evenCycles I) = _ at dim
  rw [rank_transpose,augmented_rank I conn nc,finrank_pi,Fintype.card_fin] at dim
  rw [cycle_dimension I conn]
  have hs := handshaking I
  omega

/-- Project edge vectors onto the even-cycle space and read coordinates in a basis.
The projection fixes all factors and their sums. -/
theorem even_coordinates (nc : ¬ TaitColorable G) :
    ∃ L : G.CycleMap (finrank K (evenCycles I)), L.SumFreeImage ∧
      ∀ x y, EvenCycle G x → EvenCycle G y → L.read x = L.read y → x = y := by
  let W := evenCycles I
  obtain ⟨p,hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let b := (finBasis K W).equivFun
  let L : G.CycleMap (finrank K W) :=
    { eval := fun x => pack (b (p (vec x.val)))
      add := by
        intro x y
        apply vec_inj
        change vec (pack (b (p (vec (x.val ^^^ y.val))))) =
          vec (pack (b (p (vec x.val))) ^^^ pack (b (p (vec y.val))))
        rw [unpack,vec_add,vec_add,map_add,map_add,unpack,unpack] }
  have read (x) (hx : EvenCycle G x) :
      vec (L.read x) = b ⟨vec x,(even_cycle_iff I x).mp hx⟩ := by
    have eq : p (vec x) = ⟨vec x,(even_cycle_iff I x).mp hx⟩ :=
      LinearMap.congr_fun hp ⟨vec x,(even_cycle_iff I x).mp hx⟩
    simp only [L,CycleMap.read,dite_eq_left hx.1,unpack,eq]
  have inj (x y) (hx : EvenCycle G x) (hy : EvenCycle G y) (eq : L.read x = L.read y) : x = y := by
    have same := congrArg vec eq
    rw [read _ hx,read _ hy] at same
    exact vec_inj (congrArg Subtype.val (b.injective same))
  refine ⟨L,?_,inj⟩
  intro x y z hx hy hz zero
  have ev {a} (h : G.Factor a) := factor_evenCycle I.distinct (two_ends I) h
  have add {a b} (ha : EvenCycle G a) (hb : EvenCycle G b) : EvenCycle G (a ^^^ b) :=
    (even_cycle_iff I _).mpr (by
      rw [vec_add]
      exact W.add_mem ((even_cycle_iff I _).mp ha) ((even_cycle_iff I _).mp hb))
  have h := add (add (ev hx) (ev hy)) (ev hz)
  have eq := inj (x ^^^ y ^^^ z) 0 h ⟨G.zero_isCycle,by simp [activeSize]⟩ (by
    rw [L.read_xor (xor_isCycle hx.isCycle hy.isCycle) hz.isCycle,L.read_xor hx.isCycle hy.isCycle,
      L.read_zero,zero])
  exact nc ((tait_colourable_iff_zero_forbidden _ I.distinct).mpr ⟨x,y,z,hx,hy,hz,eq⟩)

/-- Definition 1.1 and its two dimension bounds, including parallel edges.
The bridgelessness assumption of the manuscript is unnecessary here. -/
theorem rank_bound (conn : (supportGraph (edgeList I)).Connected) (nc : ¬ TaitColorable G) :
    ∃ r, G.HasRank r ∧ 1 ≤ r ∧ r ≤ finrank K (evenCycles I) ∧
      finrank K (evenCycles I) + 1 = finrank K (cycles I) ∧
      finrank K (cycles I) = m - G.stars.length + 1 ∧
      finrank K (evenCycles I) = G.stars.length / 2 ∧ r ≤ G.stars.length / 2 := by
  have hs := handshaking I
  obtain ⟨v⟩ := conn.nonempty
  have vpos := v.isLt
  obtain ⟨h₁,h₂⟩ := even_cycle_dimension I conn nc
  obtain ⟨r,hr,_⟩ := rank_exists_of_noncolourable _ I.distinct (by omega) nc
  obtain ⟨L,sf,_⟩ := even_coordinates I nc
  have le := hr.2.2 _ (by show 0 < finrank K (evenCycles I); omega) ⟨L,sf⟩
  exact ⟨r,hr,hr.1,le,h₁,cycle_dimension I conn,h₂,by omega⟩

end HomologicalSnark.RankBound
end
