import Toroidal.Geometry
import Toroidal.Singleton

namespace Toroidal.Disk

def cycleColor : Dir → Dir | .flat => .left | .left => .up | .up => .flat

def stripColor : Sector → Dir → Dir
  | .base, .flat => .up | .base, .left => .left | .base, .up => .flat
  | .rot, .flat => .flat | .rot, .left => .up | .rot, .up => .left
  | .rot2, .flat => .left | .rot2, .left => .flat | .rot2, .up => .up

def ink (s : Sector) (b : ℤ) (z : Cell) (d : Dir) : Dir :=
  if z.2 < b then cycleColor d else stripColor s d

theorem ink_bijective (s : Sector) (b : ℤ) (z : Cell) : Function.Bijective (ink s b z) := by
  unfold ink; split_ifs
  · decide
  · cases s <;> decide

def across (side : Bool) (z : Cell) (d : Dir) :=
  if side then z-offset d else z+offset d

/-- Target sector and period translation at a boundary or in the interior. -/
private def candidates : Bool → Sector → Dir → List (Sector × ℤ × ℤ)
  | false, .base, .flat => [(.base,0,0)]
  | false, .base, .left => [(.rot,0,0), (.base,0,0)]
  | false, .base, .up => [(.base,0,0), (.rot2,0,1)]
  | false, .rot, .flat => [(.rot2,0,0), (.rot,0,0)]
  | false, .rot, .left => [(.rot,0,0), (.base,-1,-1)]
  | false, .rot, .up => [(.rot,0,0)]
  | false, .rot2, .flat => [(.rot2,0,0), (.rot,1,0)]
  | false, .rot2, .left => [(.rot2,0,0)]
  | false, .rot2, .up => [(.base,0,0), (.rot2,0,0)]
  | true, .base, .flat => [(.base,0,0)]
  | true, .base, .left => [(.rot,1,1), (.base,0,0)]
  | true, .base, .up => [(.rot2,0,0), (.base,0,0)]
  | true, .rot, .flat => [(.rot2,-1,0), (.rot,0,0)]
  | true, .rot, .left => [(.base,0,0), (.rot,0,0)]
  | true, .rot, .up => [(.rot,0,0)]
  | true, .rot2, .flat => [(.rot,0,0), (.rot2,0,0)]
  | true, .rot2, .left => [(.rot2,0,0)]
  | true, .rot2, .up => [(.base,0,-1), (.rot2,0,0)]

private def target (a b : ℤ) (side : Bool) (v : Cell) (k : Sector × ℤ × ℤ) : Cell :=
  unchart (!side) k.1 (v-periodMap a b k.2)

/-- Every changed port meets a port of the same new color. Every comparison
here is an integer inequality, including both seams of each strip. -/
theorem port_pairing {a b : ℤ} (ab : b < a) (b0 : 0 < b) (side : Bool) (s : Sector)
    (u : Cell) (hu : Valid a b u) (d : Dir) (change : ink s b u d ≠ d) :
    ∃ t v, Valid a b v ∧ ink t b v d = ink s b u d ∧
      project a b (chart (!side) t v) = project a b (across side (chart side s u) d) := by
  let w := across side (chart side s u) d
  have good : ∃ k ∈ candidates side s d,
      Valid a b (target a b side w k) ∧ ink k.1 b (target a b side w k) d = ink s b u d := by
    cases side <;> cases s <;> cases d <;>
      simp [w,candidates,target,chart,unchart,across,periodMap,offset,Valid,ink,cycleColor,stripColor] at * <;>
      (try split_ifs at *) <;> simp_all [cycleColor,stripColor] <;> omega
  obtain ⟨k,_,valid,color⟩ := good
  refine ⟨k.1,_,valid,color,?_⟩
  unfold target
  rw [chart_unchart, map_sub]
  have hp : project a b (periodMap a b k.2) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 ⟨k.2,rfl⟩
  rw [hp,sub_zero]

noncomputable def labels (a b : ℕ) (side : Bool) (x : TorusCell a b) (d : Dir) : Dir := by
  classical
  exact if h : ∃ u : Slot a b, atCell a b side u=x then
    let u := h.choose
    ink u.1 b ((u.2.1.val:ℤ),(u.2.2.val:ℤ)) d
  else d

theorem labels_at {a b : ℕ} (ab : b < a) (b0 : 0 < b) (side : Bool) (u : Slot a b) (d : Dir) :
    labels a b side (atCell a b side u) d = ink u.1 b (u.2.1.val,u.2.2.val) d := by
  classical
  unfold labels
  split
  next h => rw [slot_injective ab b0 side h.choose_spec]
  next h => exact False.elim (h ⟨u,rfl⟩)

theorem labels_bijective (a b : ℕ) (side : Bool) (x : TorusCell a b) :
    Function.Bijective (labels a b side x) := by
  classical
  unfold labels
  split
  · exact ink_bijective ..
  · exact Function.bijective_id

private theorem changed_port {a b : ℕ} (ab : b < a) (b0 : 0 < b)
    (side : Bool) (x : TorusCell a b) (d : Dir) (hc : labels a b side x d ≠ d) :
    labels a b (!side) (if side then x-project a b (offset d) else x+project a b (offset d)) d =
      labels a b side x d := by
  classical
  obtain ⟨u,rfl⟩ : ∃ u, atCell a b side u=x := by
    by_contra hn
    exact hc (by simp [labels,hn])
  rw [labels_at ab b0] at hc ⊢
  let z : Cell := (u.2.1.val,u.2.2.val)
  have zv : Valid a b z := by simp [Valid,z]
  obtain ⟨t,v,hv,hi,he⟩ := port_pairing (by exact_mod_cast ab) (by exact_mod_cast b0) side u.1 z zv d hc
  obtain ⟨i,hi0⟩ := Int.eq_ofNat_of_zero_le hv.1
  obtain ⟨j,hj0⟩ := Int.eq_ofNat_of_zero_le hv.2.2.1
  let u' : Slot a b := (t,⟨i,by have := hv.2.1; omega⟩,⟨j,by have := hv.2.2.2; omega⟩)
  have vv : (((u'.2.1.val:ℤ),(u'.2.2.val:ℤ)):Cell) = v := by ext <;> simp [u'] <;> omega
  have pos : atCell a b (!side) u' = (if side then atCell a b side u-project a b (offset d)
      else atCell a b side u+project a b (offset d)) := by
    unfold atCell; rw [vv]; change project a b (chart (!side) t v) = _
    rw [he]; cases side <;> simp [across,z]
  rw [← pos,labels_at ab b0, vv]
  exact hi

theorem agree {a b : ℕ} (ab : b < a) (b0 : 0 < b) (x : TorusCell a b) (d : Dir) :
    labels a b false x d = labels a b true (x+project a b (offset d)) d := by
  by_cases h : labels a b false x d = d
  · by_contra n
    have ht : labels a b true (x+project a b (offset d)) d ≠ d := by rw [h] at n; exact Ne.symm n
    have H := changed_port ab b0 true _ d ht
    exact n (by simpa using H)
  · exact (changed_port ab b0 false x d h).symm

def Branch (a b : ℕ) (v : Vertex (TorusCell a b)) := ∀ d, labels a b v.1 v.2 d ≠ d

/-- Parameterization of all disk branches by a sublattice, a sector, and a b by b square. -/
theorem branch_count {a b : ℕ} (ab : b < a) (b0 : 0 < b) :
    Nat.card {v // Branch a b v} = 6*b^2 := by
  classical
  let f : Bool × Sector × Fin b × Fin b → Vertex (TorusCell a b) :=
    fun ⟨side,s,i,j⟩ => (side,atCell a b side (s,i,j.castLE ab.le))
  have inj : Function.Injective f := by
    rintro ⟨s,t,i,j⟩ ⟨s',t',i',j'⟩ eq
    obtain rfl : s=s' := congrArg Prod.fst eq
    obtain hs := slot_injective ab b0 s (congrArg Prod.snd eq)
    simpa [Prod.mk.injEq,Fin.ext_iff] using hs
  have mem (v) : Branch a b v ↔ v ∈ Set.range f := by
    obtain ⟨side,x⟩ := v
    constructor
    · intro h
      obtain ⟨⟨s,i,j⟩,rfl⟩ : ∃ u, atCell a b side u=x := by
        by_contra hn
        exact h .flat (by simp [labels,hn])
      have jb : j.val < b := by
        by_contra! bad
        have h' : ∀ d, stripColor s d ≠ d := by
          intro d; have hh := h d
          simpa [labels_at ab b0,ink,show ¬ (j.val:ℤ)<b by omega] using hh
        cases s <;> first | exact h' .flat rfl | exact h' .left rfl | exact h' .up rfl
      exact ⟨(side,s,i,⟨j.val,jb⟩),rfl⟩
    · rintro ⟨⟨side',s,i,j⟩,he⟩
      change (side',atCell a b side' _) = (side,x) at he
      have sides : side'=side := congrArg Prod.fst he
      subst side'
      obtain rfl : atCell a b side _=x := congrArg Prod.snd he
      intro d
      rw [labels_at ab b0]
      have hj : (j.val:ℤ)<b := by exact_mod_cast j.isLt
      cases d <;> simp [ink,cycleColor,hj]
  have eq : {v | Branch a b v} = Set.range f := Set.ext mem
  change Nat.card (↑{v | Branch a b v}) = _
  rw [eq, ← Nat.card_congr (Equiv.ofInjective f inj), Nat.card_eq_fintype_card]
  have cs : Fintype.card Sector = 3 := by decide
  simp [cs,pow_two]; ring

/-- The exhibited edge coloring is proper at both sublattices, escapes the
canonical Kempe class, and has exactly the paper's number of branches. -/
theorem disk_escape {a b : ℕ} (ab : b < a) (b0 : 0 < b) (cop : IsCoprime (a:ℤ) (b:ℤ)) :
    (∀ x, Function.Bijective (labels a b false x)) ∧
    (∀ y, Function.Bijective (fun d => labels a b false (y-project a b (offset d)) d)) ∧
    ¬ Relation.ReflTransGen Kempe (global 1) (labels a b false) ∧
    Nat.card {v // Branch a b v} = 6*b^2 := by
  refine ⟨fun x => labels_bijective a b false x,?_,?_,branch_count ab b0⟩
  · intro y
    have eq : (fun d => labels a b false (y-project a b (offset d)) d) = labels a b true y := by
      funext d; rw [agree ab b0,sub_add_cancel]
    rw [eq]; exact labels_bijective ..
  · intro k
    obtain ⟨π,h⟩ := (singleton_class cop _).1 k
    let i : Fin b := ⟨0,b0⟩
    let j : Fin a := ⟨0,b0.trans ab⟩
    let l : Fin a := ⟨b,ab⟩
    have eq : labels a b false (atCell a b false (.base,i,j)) .left =
        labels a b false (atCell a b false (.base,i,l)) .left := by rw [h]; rfl
    rw [labels_at ab b0,labels_at ab b0] at eq
    simp [ink,i,j,l,b0,cycleColor,stripColor] at eq

def outward : Sector → Dir | .base => .up | .rot => .left | .rot2 => .flat

theorem neighbor_in_disk {a b : ℕ} (ab : b<a) (b0 : 0<b) (s : Sector) (i j : Fin b) (d : Dir) :
    let x := atCell a b false (s,i,j.castLE ab.le);
    Branch a b (true,x+project a b (offset d)) ↔ ¬(j.val+1=b ∧ d=outward s) := by
  let u : Cell := (i.val,j.val)
  let w := chart false s u+offset d
  have hi := i.isLt; have hj := j.isLt
  have hx : (0:ℤ)≤u.1 ∧ u.1<b ∧ 0≤u.2 ∧ u.2<b := by dsimp [u]; omega
  have ex : ∃ k ∈ candidates false s d,
      Valid a b (target a b false w k) ∧
      ((target a b false w k).2<b ↔ ¬(j.val+1=b ∧ d=outward s)) := by
    cases s <;> cases d <;>
      simp only [candidates,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false] <;>
      simp [target,w,u,outward,unchart,chart,offset,periodMap,Valid] at * <;> omega
  obtain ⟨k,_,h,e⟩ := ex
  let z := target a b false w k
  obtain ⟨l,hl⟩ := Int.eq_ofNat_of_zero_le h.1
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le h.2.2.1
  let v : Slot a b := (k.1,⟨l,by have := h.2.1; omega⟩,⟨n,by have := h.2.2.2; omega⟩)
  have zv : (((v.2.1.val:ℤ),(v.2.2.val:ℤ)):Cell)=z := by ext <;> dsimp [v,z] <;> omega
  have loc : atCell a b true v=atCell a b false (s,i,j.castLE ab.le)+project a b (offset d) := by
    unfold atCell; rw [zv]
    change project a b (chart true k.1 (unchart true k.1 _))=_
    rw [chart_unchart,map_sub]
    have hp : project a b (periodMap a b k.2)=0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨_,rfl⟩
    rw [hp,sub_zero]; exact map_add _ _ _
  dsimp only; rw [← loc]
  have branches : (∀ d, ink v.1 b z d≠d) ↔ z.2<b := by
    by_cases zz : z.2<b
    · simp only [ink,zz,ite_true,iff_true]; decide
    · simp only [ink,zz,ite_false,iff_false]; cases v.1 <;> decide
  unfold Branch; simp only [labels_at ab b0,zv]
  exact branches.trans e

/-- Count internal edges once, at their A incidence. The missing incidences
are parameterized by a sector and a boundary column. -/
theorem internal_edges {a b : ℕ} (ab : b<a) (b0 : 0<b) :
    Nat.card {u : Sector × Fin b × Fin b × Dir //
      Branch a b (true,atCell a b false (u.1,u.2.1,u.2.2.1.castLE ab.le)+project a b (offset u.2.2.2))} =
      9*b^2-3*b := by
  classical
  let Outside := fun u : Sector × Fin b × Fin b × Dir => u.2.2.1.val+1=b ∧ u.2.2.2=outward u.1
  let j : Fin b := ⟨b-1,by omega⟩
  let f : Sector × Fin b → {u // Outside u} :=
    fun ⟨s,i⟩ => ⟨(s,i,j,outward s),⟨by dsimp [j]; omega,rfl⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨s,i⟩ ⟨t,k⟩ eq
    exact Prod.ext (congrArg (fun x => x.val.1) eq) (congrArg (fun x => x.val.2.1) eq)
  have sur : Function.Surjective f := by
    rintro ⟨⟨s,i,k,d⟩,hk,hd⟩
    change k.val+1=b at hk
    change d=outward s at hd
    have eq : k=j := Fin.ext (by dsimp [j]; omega)
    subst k; subst d; exact ⟨(s,i),rfl⟩
  let equiv := Equiv.ofBijective f ⟨inj,sur⟩
  have cs : Fintype.card Sector=3 := by decide
  have cd : Fintype.card Dir=3 := by decide
  have mem (u : Sector × Fin b × Fin b × Dir) :
      Branch a b (true,atCell a b false (u.1,u.2.1,u.2.2.1.castLE ab.le)+project a b (offset u.2.2.2)) ↔
      ¬Outside u := neighbor_in_disk ab b0 u.1 u.2.1 u.2.2.1 u.2.2.2
  rw [Nat.card_congr (Equiv.subtypeEquivRight mem)]
  change Nat.card {u // ¬Outside u}=_
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,← Fintype.card_congr equiv]
  simp [cs,cd,pow_two]; ring_nf

end Toroidal.Disk
