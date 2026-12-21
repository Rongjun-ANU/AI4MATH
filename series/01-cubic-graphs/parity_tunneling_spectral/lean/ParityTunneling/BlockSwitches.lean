import ParityTunneling.InteriorSwitch
import ParityTunneling.Gluing

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Lift a marked interior cycle at any admissible position to a closed
proper coloring of the same sector. Disjoint marked pairs give distinct
replacements, with both cap tiles fixed. -/
namespace ParityTunneling.BlockSwitches
open Tait.Nanotube Tait.Nanotube.Connectivity

private instance : LawfulBEq Color where
  eq_of_beq := by intro a b eq; cases a <;> cases b <;> first | rfl | contradiction
  rfl := by intro a; cases a <;> rfl

def state (w : Nat) (v : Word) : Prop :=
  (w=5 ∧ v∈FiveFold.states.toList) ∨ (w=6 ∧ v∈Windows.balancedCuts.toList)
def sector (w : Nat) := if w=5 then FiveFold.majorityRed else Sector.balanced.accepts

private theorem start_state {w} (hw : w=5 ∨ w=6) {p : Tile} (h : p∈ends w (sector w)) :
    state w p.upper := by
  rcases hw with rfl|rfl
  · have test : (ends 5 (sector 5)).all (fun t => decide (t.upper∈FiveFold.states.toList))=true := by native_decide
    exact Or.inl ⟨rfl,of_decide_eq_true (List.all_eq_true.mp test p h)⟩
  · have test : (ends 6 (sector 6)).all (fun t => decide (t.upper∈Windows.balancedCuts.toList))=true := by native_decide
    exact Or.inr ⟨rfl,of_decide_eq_true (List.all_eq_true.mp test p h)⟩

private theorem next_state {w v f t} (sv : state w v) (h : t∈beltTiles f v) : state w t.upper := by
  rcases sv with ⟨rfl,mem⟩|⟨rfl,mem⟩
  · have test : ∀ d : Bool, FiveFold.states.toList.all (fun u => (beltTiles d u).all
        (fun p => decide (p.upper∈FiveFold.states.toList)))=true := by native_decide
    exact Or.inl ⟨rfl,of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (test f) v mem) t h)⟩
  · have test : ∀ d : Bool, Windows.balancedCuts.toList.all (fun u => (beltTiles d u).all
        (fun p => decide (p.upper∈Windows.balancedCuts.toList)))=true := by native_decide
    exact Or.inr ⟨rfl,of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (test f) v mem) t h)⟩

def markedAt (w pos : Nat) (x : Code) := match x.drop pos with
  | l::h::_ => Windows.markedTiles w l h
  | _ => false

def Replacement (w pos : Nat) (x y : Code) : Prop :=
  ∃ (pre : Code) (l h a b : Tile) (tail : Code),
    pre.length=pos ∧ x=pre++l::h::tail ∧ y=pre++a::b::tail ∧ (l,h)≠(a,b) ∧
    ∃ o vs, InteriorSwitch.certificate w (l,h) (a,b) o vs=true

private theorem prepend {w pos x y} (p : Tile) (h : Replacement w pos x y) :
    Replacement w (pos+1) (p::x) (p::y) := by
  obtain ⟨pre,l,t,a,b,tail,len,rfl,rfl,ne,h⟩ := h
  exact ⟨p::pre,l,t,a,b,tail,by simp [len],rfl,rfl,ne,h⟩

private theorem pair_phase : ∀ a b c d r : Residue,
    a+b=c+d → r+b+a=r+d+c := by decide

private theorem cap_switch {w n : Nat} (off : Nat) {v x} (sv : state w v)
    (hx : x∈codes (off+(2*n+2)) v) (mark : markedAt w off x=true) :
    ∃ y∈codes (off+(2*n+2)) v, Replacement w off x y ∧ residue y=residue x ∧ y.getLast?=x.getLast? := by
  induction off generalizing v x with
  | zero =>
    rw [Nat.zero_add] at hx ⊢
    obtain ⟨l,hl,tail⟩ := List.mem_flatMap.mp hx
    obtain ⟨us,hu,rfl⟩ := List.mem_map.mp tail
    obtain ⟨h,hh,tail⟩ := List.mem_flatMap.mp hu
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp tail
    simp only [show (2*n+1)%2=1 by omega,show (2*n)%2=0 by omega,beq_self_eq_true] at hl hh
    obtain ⟨a,ha,b,hb,upper,ne,ph,o,vs,cert⟩ := InteriorSwitch.marked_cycle sv hl hh mark
    refine ⟨a::b::xs,List.mem_flatMap.mpr ⟨a,?_,List.mem_map.mpr ⟨b::xs,?_,rfl⟩⟩,
      ⟨[],l,h,a,b,xs,rfl,rfl,rfl,Ne.symm ne,o,vs,cert⟩,pair_phase _ _ _ _ _ ph,?_⟩
    · simpa [show (2*n+1)%2=1 by omega] using ha
    · exact List.mem_flatMap.mpr ⟨b,by simpa [show (2*n)%2=0 by omega] using hb,
        List.mem_map.mpr ⟨xs,upper.symm ▸ hxs,rfl⟩⟩
    · have len := Gluing.cap_length hxs
      have nz : xs≠[] := by intro e; simp [e] at len
      simp [List.getLast?_cons_of_ne_nil nz]
  | succ off ih =>
    rw [show off+1+(2*n+2)=off+(2*n+2)+1 by omega] at hx ⊢
    obtain ⟨p,hp,tail⟩ := List.mem_flatMap.mp hx
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp tail
    obtain ⟨ys,hys,step,rr,last⟩ := ih (next_state sv hp) hxs mark
    have len := Gluing.cap_length hxs
    have len' := Gluing.cap_length hys
    have nz : xs≠[] := by intro e; simp [e] at len
    have nz' : ys≠[] := by intro e; simp [e] at len'
    exact ⟨p::ys,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨ys,hys,rfl⟩⟩,prepend p step,
      congrArg (·+p.offset) rr,by simpa [List.getLast?_cons_of_ne_nil nz,List.getLast?_cons_of_ne_nil nz'] using last⟩

/-- The certified single alternating cycle extends through an arbitrary
exterior on both sides, preserving both pole tiles and the Vigneron residue. -/
theorem closed_switch {w n off : Nat} (hw : w=5 ∨ w=6) {x : Code}
    (hx : x∈closedCodes w (off+(2*n+2)) (sector w)) (mark : markedAt w (off+1) x=true) :
    ∃ y∈closedCodes w (off+(2*n+2)) (sector w), Replacement w (off+1) x y ∧
      residue y=residue x ∧ y.head?=x.head? ∧ y.getLast?=x.getLast? := by
  obtain ⟨p,hp,tail⟩ := List.mem_flatMap.mp hx
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp tail
  obtain ⟨ys,hys,repl,rr,last⟩ := cap_switch off (start_state hw hp) hxs mark
  have len := Gluing.cap_length hxs
  have len' := Gluing.cap_length hys
  have nz : xs≠[] := by intro e; simp [e] at len
  have nz' : ys≠[] := by intro e; simp [e] at len'
  exact ⟨p::ys,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨ys,hys,rfl⟩⟩,prepend p repl,
    congrArg (·+p.offset) rr,rfl,by simpa [List.getLast?_cons_of_ne_nil nz,List.getLast?_cons_of_ne_nil nz'] using last⟩

theorem disjoint_replacements {w m n x y z} (hy : Replacement w m x y) (hz : Replacement w n x z)
    (apart : m+2≤n) : y≠z := by
  obtain ⟨pre,l,h,a,b,tail,len,orig,new,ne,_⟩ := hy
  have diff : y.take (m+2) ≠ x.take (m+2) := by
    rw [← len,orig,new,List.take_length_add_append,List.take_length_add_append]
    intro eq
    have same := (List.append_cancel_left eq).symm
    simp only [List.take_succ_cons,List.take_zero,List.cons.injEq] at same
    exact ne (Prod.ext same.1 same.2.1)
  obtain ⟨pre',l',h',a',b',tail',len',orig',new',_,_⟩ := hz
  have hl : m+2≤pre'.length := len'.symm ▸ apart
  intro e
  apply diff
  rw [e,new',orig',List.take_append_of_le_length hl,List.take_append_of_le_length hl]
end ParityTunneling.BlockSwitches
