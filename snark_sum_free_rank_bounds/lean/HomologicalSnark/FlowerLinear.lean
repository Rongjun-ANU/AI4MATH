import HomologicalSnark.FlowerWords

/-! The rank of the forbidden set in the cellular edge coordinates of a Flower graph.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerCells

def cellXor (s t : Cell) : Cell := ⟨s.link ^^^ t.link, s.spoke ^^^ t.spoke⟩
abbrev edgeXor := List.zipWith cellXor

private theorem local_xor : ∀ p q a b c d : Link, cycleAt p ⟨a,b⟩ → cycleAt q ⟨c,d⟩ →
    cycleAt (p ^^^ q) (cellXor ⟨a,b⟩ ⟨c,d⟩) := by
  intro p q a b c d h j
  obtain ⟨rfl,pa⟩ := (cycle_rule _ _ _).mp h
  obtain ⟨rfl,pb⟩ := (cycle_rule _ _ _).mp j
  have par : ∀ a b : Link, parity (a ^^^ b) = (parity a ^^ parity b) := by decide
  apply (cycle_rule _ _ _).mpr
  change (p ^^^ a) ^^^ (q ^^^ c) = (p ^^^ q) ^^^ (a ^^^ c) ∧ parity (p ^^^ q) = parity (a ^^^ c)
  exact ⟨by ac_rfl, by rw [par,par,pa,pb]⟩

private theorem trail_xor {x y : List Cell} (len : x.length = y.length) {p q a b : Link}
    (tx : Trail cycleAt p x a) (ty : Trail cycleAt q y b) :
    Trail cycleAt (p ^^^ q) (edgeXor x y) (a ^^^ b) := by
  induction x generalizing y p q with
  | nil => cases y <;> simp_all [Trail,edgeXor]
  | cons s x ih => cases y with
    | nil => simp at len
    | cons t y =>
      exact ⟨local_xor p q s.link s.spoke t.link t.spoke tx.1 ty.1,
          ih (by simpa using len) tx.2 ty.2⟩

def Space (k : Nat) := {x : List Cell // x.length = k ∧ Cycle x}

def addCycles (x y : Space k) : Space k :=
  ⟨edgeXor x.val y.val, by simp [edgeXor,x.property.1,y.property.1], by
    obtain ⟨p,px⟩ := x.property.2
    obtain ⟨q,py⟩ := y.property.2
    exact ⟨p ^^^ q, seam_xor p q ▸ trail_xor (x.property.1.trans y.property.1.symm) px py⟩⟩

theorem factor_cycle {ss : List Cell} (hf : Factor ss) : Cycle ss := by
  obtain ⟨p,t⟩ := hf
  refine ⟨p, ?_⟩
  have lift {a b : Link} {x : List Cell} (h : Trail factorAt a x b) : Trail cycleAt a x b := by
    induction x generalizing a with
    | nil => exact h
    | cons s x ih =>
      have loc : ∀ p q l : Link, factorAt p ⟨q,l⟩ → cycleAt p ⟨q,l⟩ := by unfold factorAt cycleAt; decide
      exact ⟨loc _ _ _ h.1,ih h.2⟩
  exact lift t

structure LinearMap (k r : Nat) where
  eval : Space k → BitVec r
  add : ∀ x y, eval (addCycles x y) = eval x ^^^ eval y

def SumFree (L : LinearMap k r) := ∀ x y z : Space k, Factor x.val → Factor y.val → Factor z.val →
    L.eval x ^^^ L.eval y ^^^ L.eval z ≠ 0

theorem add_three {x y z w : List Cell} (h : Sum3 cellSum x y z w) :
    edgeXor (edgeXor x y) z = w := by
  induction h with
  | nil => rfl
  | cons _ ih => exact congrArg (_ :: ·) ih

theorem three_add {x y z : List Cell} (lenY : x.length = y.length) (lenZ : x.length = z.length) :
    Sum3 cellSum x y z (edgeXor (edgeXor x y) z) := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all; exact .nil
  | cons s x ih =>
    cases y with | nil => simp at lenY | cons t y =>
      cases z with | nil => simp at lenZ | cons u z =>
        exact .cons (ih (by simpa using lenY) (by simpa using lenZ))

theorem kernel_criterion (L : LinearMap k r) : SumFree L ↔ ∀ s : Space k, Forbidden s.val → L.eval s ≠ 0 := by
  constructor
  · intro sf s h
    obtain ⟨x,y,z,hx,hy,hz,hs⟩ := h
    obtain ⟨lx,ly,lz⟩ := sum3_lengths hs
    let a : Space k := ⟨x,lx.trans s.property.1,factor_cycle hx⟩
    let b : Space k := ⟨y,ly.trans s.property.1,factor_cycle hy⟩
    let c : Space k := ⟨z,lz.trans s.property.1,factor_cycle hz⟩
    have eq : addCycles (addCycles a b) c = s := Subtype.ext (add_three hs)
    rw [← eq,L.add,L.add]
    exact sf a b c hx hy hz
  · intro good a b c ha hb hc
    have h := good (addCycles (addCycles a b) c) ⟨a.val,b.val,c.val,ha,hb,hc,
      three_add (a.property.1.trans b.property.1.symm) (a.property.1.trans c.property.1.symm)⟩
    rwa [L.add,L.add] at h

def HasRank (k r : Nat) := 0 < r ∧ (∃ L : LinearMap k r, SumFree L) ∧
  ∀ d, 0 < d → (∃ L : LinearMap k d, SumFree L) → r ≤ d

theorem total_xor {x y : List Cell} (len : x.length = y.length) :
    totalParity (edgeXor x y) = (totalParity x ^^ totalParity y) := by
  have par : ∀ a b : Link, parity (a ^^^ b) = (parity a ^^ parity b) := by decide
  induction x generalizing y with
  | nil => cases y <;> simp_all [totalParity,edgeXor]
  | cons s x ih => cases y with
    | nil => simp at len
    | cons t y =>
      simp only [edgeXor,List.zipWith_cons_cons,totalParity,cellXor,par]
      rw [ih (by simpa using len : x.length = y.length)]
      cases parity s.link <;> cases parity t.link <;> cases parity s.spoke <;>
        cases parity t.spoke <;> cases totalParity x <;> cases totalParity y <;> rfl

private theorem equal_of_xor_zero {x y : List Cell} (len : x.length = y.length) (h : ¬ Nonzero (edgeXor x y)) :
    x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons s x ih => cases y with
    | nil => simp at len
    | cons t y =>
      have hd : cellXor s t ∈ edgeXor (s::x) (t::y) := by simp [edgeXor]
      have link : s.link = t.link := BitVec.xor_eq_zero_iff.mp (Classical.byContradiction
        fun hn => h ⟨_,hd,Or.inl hn⟩)
      have spoke : s.spoke = t.spoke := BitVec.xor_eq_zero_iff.mp (Classical.byContradiction
        fun hn => h ⟨_,hd,Or.inr hn⟩)
      have tail := ih (by simpa using len : x.length = y.length) (by
        rintro ⟨a,ha,hz⟩; exact h ⟨a,List.mem_cons_of_mem _ ha,hz⟩)
      cases s; cases t; simp_all

private def ofBits (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

private theorem bit_ofBits (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (ofBits f).getLsbD i = f ⟨i,hi⟩ := by
  simp only [ofBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hi, Option.getD_some]

private def letters (v : BitVec (2*k)) : List Letter :=
  List.ofFn fun i : Fin k => ofBits (fun b : Fin 2 => v.getLsbD (2*i.val+b.val))

/- On even links this two-bit projection inverts encode. It is linear on all links. -/
private def project (p : Link) : Letter := (p >>> 1).setWidth 2
private theorem project_encode : ∀ u, project (encode u) = u := by decide
private theorem project_xor : ∀ p q, project (p ^^^ q) = project p ^^^ project q := by decide

private def packWords (w : List Letter) (hw : w.length = k) : BitVec (2*k) :=
  ofBits fun j => (w[j.val/2]'(by have := j.isLt; omega)).getLsbD (j.val%2)

private theorem pack_bit (w : List Letter) (hw : w.length = k) (j : Nat) (hj : j < 2*k) :
    (packWords w hw).getLsbD j = (w[j/2]'(by omega)).getLsbD (j%2) := bit_ofBits _ j hj

private theorem letters_pack (w : List Letter) (hw : w.length = k) : letters (packWords w hw) = w := by
  apply List.ext_getElem (by simp [letters,hw])
  intro i hi hw'
  simp only [letters,List.getElem_ofFn]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [bit_ofBits _ b hb,pack_bit _ hw _ (by omega)]
  simp only
  congr 2 <;> omega

private theorem pack_letters (v : BitVec (2*k)) :
    packWords (letters v) (by simp [letters]) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [pack_bit _ _ j hj]
  simp only [letters,List.getElem_ofFn]
  rw [bit_ofBits _ _ (by omega)]
  simp only
  congr 1
  omega

private def linkCoords (ss : List Cell) := ss.map fun s => project s.link
private theorem coords_realize (w : List Letter) (p : Link) : linkCoords (realize p w) = w := by
  induction w generalizing p with
  | nil => rfl
  | cons u w ih =>
    change project (encode u) :: linkCoords (realize (encode u) w) = u :: w
    rw [project_encode,ih]

private def projection (k : Nat) : LinearMap k (2*k) where
  eval s := packWords (linkCoords s.val) (by simp [linkCoords,s.property.1])
  add x y := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_xor,pack_bit _ _ _ hj,linkCoords,List.getElem_map,addCycles,edgeXor,
      List.getElem_zipWith,cellXor,project_xor]

private def evenVector (v : BitVec (2*k)) : Space k :=
  ⟨fromWord (letters v),by
    have len := congrArg List.length (realize_word (letters v) (seam (lastWord 0 (letters v))))
    simpa only [fromWord,linkWord,List.length_map,letters,List.length_ofFn] using len,
    (fromWord_cycle_even _).1⟩

private theorem projection_evenVector (v : BitVec (2*k)) : (projection k).eval (evenVector v) = v := by
  simp only [projection,evenVector,fromWord,coords_realize,pack_letters]

private theorem projection_separates_zero (s : Space k) (odd : k%2 = 1) (ev : totalParity s.val = false)
    (nz : Nonzero s.val) : (projection k).eval s ≠ 0 := by
  intro eq
  have rebuild := even_coordinates s.property.2 (by rwa [s.property.1]) ev
  have z : packWords (k := k) (linkWord s.val) (by simp [linkWord,s.property.1]) = 0 := by
    have coords : linkCoords s.val = linkWord s.val := by
      calc linkCoords s.val = linkCoords (fromWord (linkWord s.val)) := congrArg linkCoords rebuild.symm
           _ = _ := coords_realize _ _
    simpa only [projection,coords] using eq
  obtain ⟨u,hu,nn⟩ := (word_nonzero_iff (linkWord s.val)).mp (by rwa [rebuild])
  have allzero := letters_pack (k := k) (linkWord s.val) (by simp [linkWord,s.property.1])
  rw [z] at allzero
  rw [← allzero] at hu
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hu
  apply nn
  rw [← hi]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [bit_ofBits _ b hb]
  simp

private theorem b_loop_trail (k : Nat) : Trail cycleAt 4 (List.replicate k ⟨4,0⟩) 4 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; exact ⟨by unfold cycleAt; decide, ih⟩

private def bLoop (k : Nat) : Space k :=
  ⟨List.replicate k ⟨4,0⟩,by simp,⟨4,b_loop_trail k⟩⟩

def cycleCoordinates (s : Space k) := ((projection k).eval s,totalParity s.val)

/-- A linear bijection onto 2k link bits and one parity bit. This also identifies the even
subspace with the slice whose final coordinate vanishes. -/
theorem cycle_coordinates_exact {k : Nat} (odd : k%2 = 1) :
    (∀ x y : Space k, cycleCoordinates (addCycles x y) =
      ((cycleCoordinates x).1 ^^^ (cycleCoordinates y).1,(cycleCoordinates x).2 ^^ (cycleCoordinates y).2)) ∧
    (∀ x y : Space k, cycleCoordinates x = cycleCoordinates y → x = y) ∧
    ∀ v : BitVec (2*k), ∀ p : Bool, ∃ s : Space k, cycleCoordinates s = (v,p) := by
  have add (x y : Space k) : cycleCoordinates (addCycles x y) =
      ((projection k).eval x ^^^ (projection k).eval y,totalParity x.val ^^ totalParity y.val) :=
    Prod.ext ((projection k).add x y) (total_xor (x.property.1.trans y.property.1.symm))
  refine ⟨add,?_,?_⟩
  · intro x y eq
    have fst := congrArg Prod.fst eq
    have snd := congrArg Prod.snd eq
    change (projection k).eval x = (projection k).eval y at fst
    change totalParity x.val = totalParity y.val at snd
    let s := addCycles x y
    have zero : (projection k).eval s = 0 := by
      rw [show s = addCycles x y from rfl,(projection k).add,fst,BitVec.xor_self]
      exact BitVec.eq_of_toNat_eq (by simp)
    have even : totalParity s.val = false := by
      rw [show s.val = edgeXor x.val y.val from rfl,total_xor (x.property.1.trans y.property.1.symm),snd]
      simp
    exact Subtype.ext (equal_of_xor_zero (x.property.1.trans y.property.1.symm)
      (fun nz => projection_separates_zero s odd even nz zero))
  · intro v p
    have even (v : BitVec (2*k)) : cycleCoordinates (evenVector v) = (v,false) :=
      Prod.ext (projection_evenVector v) (fromWord_cycle_even _).2
    cases p with
    | false => exact ⟨_,even v⟩
    | true =>
      let b := bLoop k
      have bo : totalParity b.val = true := by
        have e := cycle_parity (b_loop_trail k)
        change totalParity (List.replicate k ⟨4,0⟩) = true
        simpa only [List.length_replicate,odd,decide_true,Bool.true_and,show parity 4 = true from rfl] using e
      let u := v ^^^ (projection k).eval b
      refine ⟨addCycles (evenVector u) b,?_⟩
      rw [add,projection_evenVector,(show totalParity (evenVector u).val = false from (fromWord_cycle_even _).2),bo]
      simp [u,BitVec.xor_assoc]

theorem rank_of_saturation {k : Nat} (hk : 0 < k) (odd : k%2 = 1)
    (sat : ∀ s : Space k, Forbidden s.val ↔ Cycle s.val ∧ Nonzero s.val ∧ totalParity s.val = false) :
    HasRank k (2*k) := by
  refine ⟨by omega, ⟨projection k,(kernel_criterion _).mpr ?_⟩,?_⟩
  · intro s hs
    obtain ⟨_,nz,ev⟩ := (sat s).mp hs
    exact projection_separates_zero s odd ev nz
  · rintro d _ ⟨L,good⟩
    have inj {u v : BitVec (2*k)} (eq : L.eval (evenVector u) = L.eval (evenVector v)) : u = v := by
      let x := evenVector u
      let y := evenVector v
      let s := addCycles x y
      have len := x.property.1.trans y.property.1.symm
      have zero : L.eval s = 0 := by
        change L.eval (addCycles _ _) = 0
        rw [L.add,eq,BitVec.xor_self]
        exact BitVec.eq_of_toNat_eq (by simp)
      have ev : totalParity s.val = false := by
        rw [show s.val = edgeXor x.val y.val from rfl,total_xor len]
        change (totalParity (fromWord (letters u)) ^^ totalParity (fromWord (letters v))) = false
        rw [(fromWord_cycle_even _).2,(fromWord_cycle_even _).2]; rfl
      have xn : ¬ Nonzero s.val := fun nz => (kernel_criterion L).mp good s ((sat s).mpr ⟨s.property.2,nz,ev⟩) zero
      have same : x = y := Subtype.ext (equal_of_xor_zero len xn)
      exact (projection_evenVector u).symm.trans ((congrArg (projection k).eval same).trans (projection_evenVector v))
    let values := (List.range (2^(2*k))).map fun i => L.eval (evenVector (BitVec.ofNat (2*k) i))
    have nd : values.Nodup := by
      apply List.pairwise_map.mpr
      apply List.nodup_range.imp_of_mem
      intro i j hi hj ne eq
      apply ne
      have same := congrArg BitVec.toNat (inj eq)
      simpa [Nat.mod_eq_of_lt (List.mem_range.mp hi), Nat.mod_eq_of_lt (List.mem_range.mp hj)] using same
    let targets := List.ofFn (fun i : Fin (2^d) => BitVec.ofFin i)
    have inc : values ⊆ targets := fun v _ => List.mem_ofFn.mpr ⟨v.toFin,rfl⟩
    have bound : 2^(2*k) ≤ 2^d := by simpa [values,targets] using nd.length_le_of_subset inc
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

end HomologicalSnark.FlowerCells
