import ParityTunneling.Gluing

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Witnesses on both sides of the polar cuts, at every length. Four-belt
returns preserve the end word, residue, and orientation of continuation. -/
namespace ParityTunneling.CapEvents
open Tait.Nanotube Tait.Nanotube.Connectivity

private def route (accept : Word → Residue → Bool) : Nat → Bool → Word → Residue → Bool
  | 0,_,v,r => accept v r
  | n+1,f,v,r => (beltTiles f v).any (fun p => route accept n (!f) p.upper (r-p.offset))
private def first (L : Nat) := L%2 == 1
private def north (event : Tile → Bool) (v : Word) (r : Residue) :=
  (poleTiles true v).any fun p => event p && decide (p.offset=r)
private def closedTest (w L : Nat) (allowed : Word → Bool) (event : Tile → Bool) (r : Residue) :=
  (ends w allowed).any (fun p => route (north event) L (first L) p.upper (r-p.offset))

private theorem subtract : ∀ a b c : Residue, a=b-c → a+c=b := by decide
private theorem first_succ (n : Nat) : first (n+1) = (n%2==0) ∧ (!(first (n+1)))=first n := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [first,Nat.add_mod,h]

private theorem route_witness (event : Tile → Bool) (L : Nat) (v : Word) (r : Residue)
    (h : route (north event) L (first L) v r=true) :
    ∃ xs ∈ codes L v, xs.getLast?.any event=true ∧ residue xs=r := by
  induction L generalizing v r with
  | zero =>
    obtain ⟨p,hp,ok⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨[p],List.mem_map.mpr ⟨p,hp,rfl⟩,ok.1,by simpa [residue] using ok.2⟩
  | succ L ih =>
    obtain ⟨p,hp,tail⟩ := List.any_eq_true.mp h
    rw [(first_succ L).2] at tail
    obtain ⟨xs,hxs,cap,rr⟩ := ih _ _ tail
    have ne : xs≠[] := by intro e; simp [e] at cap
    exact ⟨p::xs,List.mem_flatMap.mpr ⟨p,(first_succ L).1 ▸ hp,List.mem_map.mpr ⟨xs,hxs,rfl⟩⟩,
      by simpa [List.getLast?_cons_of_ne_nil ne] using cap,subtract _ _ _ rr⟩

private theorem witness {w L acc event r} (h : closedTest w L acc event r=true) :
    ∃ xs ∈ closedCodes w L acc, xs.getLast?.any event=true ∧ residue xs=r := by
  obtain ⟨p,hp,routeOk⟩ := List.any_eq_true.mp h
  obtain ⟨xs,hxs,cap,rr⟩ := route_witness _ _ _ _ routeOk
  have ne : xs≠[] := by intro e; simp [e] at cap
  exact ⟨p::xs,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨xs,hxs,rfl⟩⟩,
    by simpa [List.getLast?_cons_of_ne_nil ne] using cap,subtract _ _ _ rr⟩

private theorem mono {a b : Word → Residue → Bool} (h : ∀ v r, a v r=true → b v r=true)
    (n : Nat) (f : Bool) (v : Word) (r : Residue) :
    route a n f v r=true → route b n f v r=true := by
  induction n generalizing f v r with
  | zero => exact h v r
  | succ n ih =>
    intro ok
    obtain ⟨p,hp,tail⟩ := List.any_eq_true.mp ok
    exact List.any_eq_true.mpr ⟨p,hp,ih _ _ _ tail⟩

private def returns (w : Nat) (acc : Word → Bool) :=
  (ends w acc).all (fun p => [false,true].all fun f => (List.finRange 4).all fun r =>
    route (fun v s => decide (v=p.upper ∧ s=r)) 4 f p.upper r)

private theorem four_returns :
    returns 5 FiveFold.majorityRed=true ∧ returns 6 Sector.balanced.accepts=true := by native_decide

private theorem extend {w L allowed event r} (loops : returns w allowed=true)
    (h : closedTest w L allowed event r=true) : closedTest w (L+4) allowed event r=true := by
  obtain ⟨p,hp,ok⟩ := List.any_eq_true.mp h
  let f := first L
  let a := r-p.offset
  have hf : f∈[false,true] := by cases f <;> simp
  have ret := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp loops p hp) f hf) a (List.mem_finRange a)
  have step := mono (b:=fun v s => route (north event) L f v s) (fun v s eq => by
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true eq
    exact ok) 4 f p.upper a ret
  refine List.any_eq_true.mpr ⟨p,hp,?_⟩
  have same : first (L+4)=f := by simp [first,f,Nat.add_mod]
  simpa only [same,route,Bool.not_not] using step

/-- With the order (spoke, next, previous) at the north reference
vertex, the first stored north ring edge is its second port. Fixing the
majority name to red therefore tests the paper's sector S₂. -/
def fiveEvent (p : Tile) := decide (p.edgeColors[p.upper.length]?=some Color.red)
def sixEvent (p : Tile) := decide (p.upper[0]?=p.upper[3]?)
private def side (event : Tile → Bool) (b : Bool) (p : Tile) := event p == b

def fiveResidue (L : Nat) (high : Bool) : Residue := ⟨(L+1)%2 + 2*high.toNat,by
  cases high <;> simp <;> omega⟩

private theorem five_base : ∀ (i : Fin 4) (b high : Bool),
    closedTest 5 (4+i.val) FiveFold.majorityRed (side fiveEvent b) (fiveResidue (4+i.val) high)=true := by
  native_decide

theorem five_sides (L : Nat) (hL : 4≤L) (b high : Bool) :
    ∃ x ∈ closedCodes 5 L FiveFold.majorityRed,
      x.getLast?.any (fun p => fiveEvent p == b)=true ∧ residue x=fiveResidue L high := by
  apply witness
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    by_cases h : L<8
    · let i : Fin 4 := ⟨L-4,by omega⟩
      have eq : 4+i.val=L := by dsimp [i]; omega
      exact eq ▸ five_base i b high
    · have k := ih (L-4) (by omega) (by omega)
      have e : L-4+4=L := by omega
      have r : fiveResidue (L-4) high=fiveResidue L high := by
        apply Fin.ext
        dsimp [fiveResidue]
        omega
      rw [r] at k
      have grown := extend four_returns.1 k
      simpa only [e] using grown

private theorem six_base : ∀ (i : Fin 2) (b : Bool),
    closedTest 6 (3+2*i.val) Sector.balanced.accepts (side sixEvent b) 0=true := by native_decide

/-- Both polar events occur at every even k=L+1 at least four.
The proof extends actual witnesses by four-belt returns. -/
theorem six_sides (t : Nat) (b : Bool) :
    ∃ x ∈ closedCodes 6 (3+2*t) Sector.balanced.accepts,
      x.getLast?.any (fun p => sixEvent p == b)=true := by
  suffices h : closedTest 6 (3+2*t) Sector.balanced.accepts (side sixEvent b) 0=true by
    obtain ⟨x,hx,hit,_⟩ := witness h
    exact ⟨x,hx,hit⟩
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t<2
    · exact six_base ⟨t,h⟩ b
    · have k := extend four_returns.2 (ih (t-2) (by omega))
      simpa only [show 3+2*(t-2)+4=3+2*t by omega] using k
end ParityTunneling.CapEvents
