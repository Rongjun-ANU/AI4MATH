import Tait.NanotubeAlignment
import Tait.NanotubeNonbalanced

namespace Tait.Nanotube.Connectivity
open Tait.Nanotube

def FixedTiles (shape : Shape) (u v u' v' : Word) (fixed : Color) : Prop :=
  ∃ p∈shape.tiles v, ∃ q∈shape.tiles v', p.upper=u ∧ q.upper=u' ∧
    p.marks.atColor fixed=q.marks.atColor fixed

private def fixedTest (shape : Shape) (u v u' v' : Word) (a b fixed : Color) : Bool :=
  (shape.tiles v).any fun p => (shape.tiles v').any fun q =>
    decide (p.upper=u) && decide (q.upper=u') && decide (p.seed=a) && decide (q.seed=b) &&
    (p.marks.atColor fixed == q.marks.atColor fixed)

private theorem checked {s : Shape} {u v u' v' : Word} (a b fixed : Color)
    (h : fixedTest s u v u' v' a b fixed=true) : FixedTiles s u v u' v' fixed := by
  simp only [fixedTest,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨p,hp,q,hq,H⟩ := h
  exact ⟨p,hp,q,hq,H.1.1.1.1,H.1.1.1.2,H.2⟩

def SharedCap (L : Nat) (v v' : Word) (fixed : Color) : Prop :=
  ∃ x∈codes L v, ∃ y∈codes L v', agree fixed x y=true

private theorem extend {L : Nat} {u v u' v' : Word} {c : Color} (base : SharedCap L u u' c)
    (belt : FixedTiles (.belt (L%2==0)) u v u' v' c) : SharedCap (L+1) v v' c := by
  obtain ⟨x,hx,y,hy,hm⟩ := base
  obtain ⟨p,hp,q,hq,pu,qu,shared⟩ := belt
  exact ⟨p::x,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨x,pu ▸ hx,rfl⟩⟩,
    q::y,List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨y,qu ▸ hy,rfl⟩⟩,
    by simp [agree,shared,hm]⟩

open Color in
private def northA : Word := [red,red,green,blue,blue,green]
open Color in
private def northB : Word := [red,red,red,blue,blue,red]
open Color in
private def cutA : Word := [red,red,green,green,blue,blue]
open Color in
private def cutM : Word := [red,green,green,red,blue,blue]
open Color in
private def cutB : Word := [red,red,red,red,blue,blue]

private theorem north : FixedTiles (.pole true) northA northA northB northB .blue :=
  checked .blue .blue .blue (by decide +kernel)
private theorem first : FixedTiles (.belt true) northA cutA northB cutB .blue :=
  checked .green .green .blue (by decide +kernel)
private theorem reverse : FixedTiles (.belt false) cutA cutM cutB cutB .blue :=
  checked .blue .blue .blue (by decide +kernel)
private theorem forward : FixedTiles (.belt true) cutM cutA cutB cutB .blue :=
  checked .blue .blue .blue (by decide +kernel)
private theorem south : FixedTiles (.pole false) cutM cutM cutB cutB .blue :=
  checked .green .green .blue (by decide +kernel)

private theorem shared (n : Nat) : SharedCap (2+2*n) cutM cutB .blue := by
  induction n with
  | zero =>
    obtain ⟨p,hp,q,hq,_,_,hm⟩ := north
    have pole : SharedCap 0 northA northB .blue :=
      ⟨[p],List.mem_map.mpr ⟨p,hp,rfl⟩,[q],List.mem_map.mpr ⟨q,hq,rfl⟩,by simp [agree,hm]⟩
    exact extend (extend pole first) reverse
  | succ n ih =>
    have one : FixedTiles (.belt ((2+2*n)%2==0)) cutM cutA cutB cutB .blue := by
      rw [show (2+2*n)%2=0 by omega]; exact forward
    have two : FixedTiles (.belt ((2+2*n+1)%2==0)) cutA cutM cutB cutB .blue := by
      rw [show (2+2*n+1)%2=1 by omega]; exact reverse
    rw [show 2+2*(n+1)=2+2*n+1+1 by omega]
    exact extend (extend ih one) two

/-- The odd sixfold bridge fixes the blue matching on every edge, for the
same local seeds used in the paired branching witness. -/
theorem sixfold_odd_shared_matching (k : Nat) (hk : 3≤k) (odd : k%2=1) :
    ∃ x∈closedCodes 6 (k-1) Sector.balanced.accepts,
      ∃ y∈closedCodes 6 (k-1) nonbalanced, agree .blue x y=true := by
  let n := (k-3)/2
  rw [show k-1=2+2*n by dsimp [n]; omega]
  obtain ⟨xs,hx,ys,hy,hm⟩ := shared n
  obtain ⟨p,hp,q,hq,pu,qu,hs⟩ := south
  have pEnd : p∈ends 6 Sector.balanced.accepts := List.mem_flatMap.mpr
    ⟨cutM,List.mem_filter.mpr ⟨(mem_words _ _).mpr rfl,by decide +kernel⟩,hp⟩
  have qEnd : q∈ends 6 nonbalanced := List.mem_flatMap.mpr
    ⟨cutB,List.mem_filter.mpr ⟨(mem_words _ _).mpr rfl,by decide +kernel⟩,hq⟩
  exact ⟨p::xs,List.mem_flatMap.mpr ⟨p,pEnd,List.mem_map.mpr ⟨xs,pu ▸ hx,rfl⟩⟩,
    q::ys,List.mem_flatMap.mpr ⟨q,qEnd,List.mem_map.mpr ⟨ys,qu ▸ hy,rfl⟩⟩,
    by simp [agree,hs,hm]⟩

end Tait.Nanotube.Connectivity
