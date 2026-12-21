import Toroidal.Threshold
import Toroidal.Classification

namespace Toroidal.TwoBranch
open Dir

inductive Kind | center | horiz | vert | diag deriving DecidableEq
def coord (b : ℤ) (side : Bool) : Kind → ℤ → Cell
  | .center, _ => (0,if side then -b else 0)
  | .horiz, i => (-i-1,0)
  | .vert, i => (0,-i-(if side then 0 else 1))
  | .diag, i => (i+(if side then 0 else 1),i+1)

def valid (b : ℤ) (k : Kind) (i : ℤ) := if k=.center then i=0 else 0 ≤ i ∧ i<b
def ink : Kind → Dir → Dir
  | .center,.flat => .up | .center,.left => .flat | .center,.up => .left
  | .horiz,.flat => .left | .horiz,.left => .flat | .horiz,.up => .up
  | .vert,d => Disk.stripColor .base d
  | .diag,d => Disk.stripColor .rot d

private theorem extent {b i : ℤ} (hb : 0<b) (side : Bool) (k : Kind) (h : valid b k i) :
    let z := coord b side k i;
    -b ≤ z.1 ∧ z.1 ≤ b ∧ -b ≤ z.2 ∧ z.2 ≤ b ∧ -b ≤ z.1-z.2 ∧ z.1-z.2 ≤ b := by
  cases side <;> cases k <;> simp_all [coord,valid] <;> omega

set_option maxHeartbeats 2000000 in
theorem unique {b i j : ℤ} (hb : 0<b) (side : Bool) (s t : Kind)
    (hs : valid b s i) (ht : valid b t j)
    (eq : project (b+1) b (coord b side s i) = project (b+1) b (coord b side t j)) :
    s=t ∧ i=j := by
  obtain ⟨⟨p,q⟩,h⟩ := QuotientAddGroup.eq_iff_sub_mem.mp eq
  let x := (coord b side s i).1-(coord b side t j).1
  let y := (coord b side s i).2-(coord b side t j).2
  have hx : x=p*(b+1)+q*b := (congrArg Prod.fst h).symm
  have hy : y= -p*b+q*(b+1+b) := (congrArg Prod.snd h).symm
  have h1 := extent hb side s hs; have h2 := extent hb side t ht
  have bounds := Disk.short_period (show b<b+1 by omega) hb x y hx hy
    (by dsimp [x]; rw [abs_lt]; omega) (by dsimp [y]; rw [abs_lt]; omega)
    (by dsimp [x,y]; rw [abs_lt]; omega)
  obtain ⟨_,_,_,_,_,_⟩ := bounds
  clear h1 h2 h eq
  have hp : p= -1 ∨ p=0 ∨ p=1 := by omega
  have hq : q= -1 ∨ q=0 ∨ q=1 := by omega
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
    cases side <;> cases s <;> cases t <;> simp [x,y,coord,valid] at hs ht hx hy ⊢ <;> omega

private def candidates : Bool → Kind → Dir → List (Kind × ℤ × ℤ)
  | false, .center, .flat => [(.vert,0,0)]
  | false, .center, .left => [(.horiz,0,0)]
  | false, .center, .up => [(.diag,0,0)]
  | false, .horiz, .flat => [(.horiz,0,0)]
  | false, .horiz, .left => [(.center,-1,0), (.horiz,0,0)]
  | false, .horiz, .up => []
  | false, .vert, .flat => [(.center,0,0), (.vert,0,0)]
  | false, .vert, .left => []
  | false, .vert, .up => [(.vert,0,0)]
  | false, .diag, .flat => []
  | false, .diag, .left => [(.diag,0,0)]
  | false, .diag, .up => [(.center,0,1), (.diag,0,0)]
  | true, .center, .flat => [(.vert,0,0)]
  | true, .center, .left => [(.horiz,1,0)]
  | true, .center, .up => [(.diag,0,-1)]
  | true, .horiz, .flat => [(.horiz,0,0)]
  | true, .horiz, .left => [(.center,0,0), (.horiz,0,0)]
  | true, .horiz, .up => []
  | true, .vert, .flat => [(.center,0,0), (.vert,0,0)]
  | true, .vert, .left => []
  | true, .vert, .up => [(.vert,0,0)]
  | true, .diag, .flat => []
  | true, .diag, .left => [(.diag,0,0)]
  | true, .diag, .up => [(.center,0,0), (.diag,0,0)]

private def index (side : Bool) (w : Cell) : Kind → ℤ
  | .center => 0
  | .horiz => -w.1-1
  | .vert => -w.2-(if side then 0 else 1)
  | .diag => w.1-(if side then 0 else 1)

set_option maxHeartbeats 1200000 in
theorem pair_ports {b i : ℤ} (hb : 0<b) (side : Bool) (k : Kind) (hi : valid b k i)
    (d : Dir) (changed : ink k d ≠ d) :
    ∃ t j, valid b t j ∧ ink t d=ink k d ∧
      project (b+1) b (coord b (!side) t j)=project (b+1) b (Disk.across side (coord b side k i) d) := by
  let z := Disk.across side (coord b side k i) d
  let w := fun (c : Kind × ℤ × ℤ) => z - periodMap (b+1) b c.2
  have ex : ∃ c ∈ candidates side k d, let j := index (!side) (w c) c.1;
      valid b c.1 j ∧ ink c.1 d=ink k d ∧ coord b (!side) c.1 j=w c := by
    cases side <;> cases k <;> cases d <;>
      simp only [candidates,List.exists_mem_cons_iff,List.not_mem_nil, false_and, exists_false,or_false] <;>
      simp [w,z,index,Disk.across,periodMap,coord,offset,valid,ink,
        Disk.stripColor,Prod.ext_iff] at hi changed ⊢ <;> omega
  obtain ⟨c,_,ok,color,pos⟩ := ex
  refine ⟨c.1,_,ok,color,?_⟩
  rw [pos]; unfold w
  have zero : project (b+1) b (periodMap (b+1) b c.2)=0 :=
    (QuotientAddGroup.eq_zero_iff _).2 ⟨c.2,rfl⟩
  rw [map_sub,zero,sub_zero]

private def Located (b : ℤ) (side : Bool) (x : TorusCell (b+1) b) (k : Kind) :=
  ∃ i, valid b k i ∧ project (b+1) b (coord b side k i)=x

noncomputable def labels (b : ℤ) (side : Bool) (x : TorusCell (b+1) b) : Dir → Dir := by
  classical
  exact if h : ∃ k, Located b side x k then ink h.choose else id

theorem at_site {b i : ℤ} (hb : 0<b) (side : Bool) (k : Kind) (hi : valid b k i) :
    labels b side (project (b+1) b (coord b side k i))=ink k := by
  classical
  unfold labels; split
  next h =>
    obtain ⟨j,hj,eq⟩ := h.choose_spec
    rw [(unique hb side _ _ hj hi eq).1]
  next h => exact False.elim (h ⟨k,i,hi,rfl⟩)

private theorem follow {b : ℤ} (hb : 0<b) (side : Bool) (x : TorusCell (b+1) b) (d : Dir)
    (h : labels b side x d ≠ d) : labels b (!side)
      (if side then x-project (b+1) b (offset d) else x+project (b+1) b (offset d)) d=labels b side x d := by
  classical
  by_cases e : ∃ k, Located b side x k
  · obtain ⟨k,i,hi,rfl⟩ := e
    rw [at_site hb side k hi] at h ⊢
    obtain ⟨t,j,hj,c,eq⟩ := pair_ports hb side k hi d h
    have p : project (b+1) b (coord b (!side) t j) =
        (if side then project (b+1) b (coord b side k i)-project (b+1) b (offset d)
         else project (b+1) b (coord b side k i)+project (b+1) b (offset d)) := by
      rw [eq]; cases side <;> simp [Disk.across]
    rw [← p,at_site hb _ _ hj]; exact c
  · exact False.elim (h (by simp [labels,e]))

private theorem agree {b : ℤ} (hb : 0<b) (x : TorusCell (b+1) b) (d : Dir) :
    labels b false x d = labels b true (x+project (b+1) b (offset d)) d := by
  by_contra h
  by_cases changed : labels b false x d ≠ d
  · exact h (follow hb false x d changed).symm
  · have B : labels b true (x+project (b+1) b (offset d)) d ≠ d := by push_neg at changed; grind
    exact h (by simpa using follow hb true _ d B)

theorem construction {b : ℤ} (hb : 0<b) (cop : IsCoprime (b+1) b) :
    ∃ c : Labels (b+1) b, Escapes c ∧ cost c (global 1)=2 := by
  classical
  let c := labels b false
  have frame (v : Vertex (TorusCell (b+1) b)) (d) : frameAt c v d=labels b v.1 v.2 d := by
    obtain ⟨s,x⟩ := v; cases s
    · rfl
    · change labels b false (x-project (b+1) b (offset d)) d=_
      rw [agree hb,sub_add_cancel]
  have bij (side) (x) : Function.Bijective (labels b side x) := by
    unfold labels; split
    next h => cases h.choose <;> decide
    next => exact Function.bijective_id
  refine ⟨c,⟨⟨bij false,?_⟩,?_⟩,?_⟩
  · intro y
    have e : atB c y=labels b true y := funext (frame (true,y))
    rw [e]; exact bij true y
  · intro e
    obtain ⟨π,h⟩ := (singleton_class cop _).1 e
    have C := congrFun (congrFun h (project (b+1) b (coord b false .center 0))) .flat
    have H := congrFun (congrFun h (project (b+1) b (coord b false .horiz 0))) .flat
    dsimp only [c] at C H
    rw [at_site hb false .center (by simp [valid])] at C
    rw [at_site hb false .horiz (by simp [valid,hb])] at H
    change Dir.up=π .flat at C; change Dir.left=π .flat at H
    exact Dir.noConfusion (C.trans H.symm)
  · let g := fun s : Bool => (s,project (b+1) b (coord b s .center 0))
    have inj : Function.Injective g := fun _ _ e => congrArg Prod.fst e
    have seteq : {v : Vertex (TorusCell (b+1) b) | ∀ d, frameAt c v d ≠ frameAt (global 1) v d}=Set.range g := by
      ext ⟨s,x⟩
      have base (d) : frameAt (global 1 : Labels (b+1) b) (s,x) d=d := by cases s <;> rfl
      simp only [Set.mem_setOf_eq, frame, base]
      constructor
      · intro h
        by_cases loc : ∃ k, Located b s x k
        · obtain ⟨k,i,ok,rfl⟩ := loc
          rw [at_site hb s k ok] at h
          cases k
          · simp only [valid,if_true] at ok; subst i; exact ⟨s,rfl⟩
          · exact False.elim (h .up rfl)
          · exact False.elim (h .left rfl)
          · exact False.elim (h .flat rfl)
        · exact False.elim (h .flat (by simp [labels,loc]))
      · rintro ⟨s',hh⟩
        obtain eq : s'=s := congrArg Prod.fst hh
        subst s'
        obtain rfl : project (b+1) b (coord b s .center 0)=x := congrArg Prod.snd hh
        intro d; rw [at_site hb s .center (by simp [valid])]; cases d <;> decide
    unfold cost
    change Nat.card (↑{v : Vertex (TorusCell (b+1) b) | ∀ d, frameAt c v d ≠ frameAt (global 1) v d})=2
    rw [seteq,← Nat.card_congr (Equiv.ofInjective g inj),Nat.card_eq_fintype_card]; decide

theorem classification {a b : ℕ} (ab : b<a) (hb : 0<b) (cop : IsCoprime (a:ℤ) (b:ℤ)) :
    canonicalBeta a b=2 ↔ a=b+1 := by
  obtain ⟨w,esc,_⟩ := disk_budget ab hb cop
  obtain ⟨c,hc,costc⟩ := exists_minimizer esc
  letI := finiteCells (by exact_mod_cast ab) (by exact_mod_cast hb) cop
  have nc := cost_eq_count c
  rw [costc] at nc
  constructor
  · intro eq
    have diff := two_necessary (by exact_mod_cast ab) (by exact_mod_cast hb) cop c hc.1 (by omega)
    omega
  · intro eq
    have elev : (a:ℤ)=(b:ℤ)+1 := by omega
    obtain ⟨s,hs,ss⟩ := construction (by exact_mod_cast hb) (elev ▸ cop)
    have upper := beta_le hs; rw [ss,← elev] at upper
    obtain ⟨m,pos,n,_⟩ := escape_period (by exact_mod_cast ab) (by exact_mod_cast hb) cop c hc.1 hc.2
    omega

theorem off_diagonal_four {a b : ℕ} (apart : b+2≤a) (hb : 0<b) (cop : IsCoprime (a:ℤ) (b:ℤ)) :
    4≤canonicalBeta a b ∧ canonicalBeta a b≤graphBeta a b := by
  have ab : b<a := by omega
  obtain ⟨w,esc,_⟩ := disk_budget ab hb cop
  obtain ⟨c,hc,costc⟩ := exists_minimizer esc
  letI := finiteCells (by exact_mod_cast ab) (by exact_mod_cast hb) cop
  obtain ⟨m,pos,n,_⟩ := escape_period (by exact_mod_cast ab) (by exact_mod_cast hb) cop c hc.1 hc.2
  have notTwo : canonicalBeta a b≠2 := fun h => (by have := (classification ab hb cop).1 h; omega)
  have nn := cost_eq_count c
  rw [costc] at nn
  exact ⟨by omega,beta_le_graph ab hb cop⟩

end Toroidal.TwoBranch
