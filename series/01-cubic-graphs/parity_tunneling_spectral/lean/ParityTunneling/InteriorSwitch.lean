import ParityTunneling.Windows
import ParityTunneling.WidthPatch

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Each marked two-belt filling admits an explicit distinct proper replacement
which switches exactly one simple alternating cycle on its physical edges. -/
namespace ParityTunneling.InteriorSwitch
open Tait.Nanotube Tait.Nanotube.Connectivity
open ParityTunneling.Windows (Edge interiorEdges markedTiles)
abbrev Pair := Tile × Tile

private def pairList (v : Word) := (beltTiles false v).flatMap fun l =>
  (beltTiles true l.upper).map fun h => (l,h)

private def cyclic (vs : List Nat) : List (Nat × Nat) := vs.zip (vs.drop 1 ++ vs.take 1)
private def joins (u v : Nat) (e : Edge) : Bool :=
  (e.u==u && e.v==v) || (e.u==v && e.v==u)

/-- An ordered, vertex-simple cycle, with every listed edge present, and
the entire replacement equal to the indicated color transposition on
precisely that cycle. Both external cuts retain all their colors. -/
def certificate (w : Nat) (p q : Pair) (omitted : Color) (vs : List Nat) : Bool :=
  let a := interiorEdges w p.1 p.2
  let b := interiorEdges w q.1 q.2
  let steps := cyclic vs
  decide (p.2.upper = q.2.upper) && decide (p ≠ q) && decide (3≤vs.length) &&
    decide vs.Nodup && (vs.all (· < 4*w)) &&
    (steps.all fun (u,v) => a.any (fun e => joins u v e && decide (e.color≠omitted))) &&
    decide (a.length=b.length) && (a.zip b).all (fun (e,d) =>
      e.u==d.u && e.v==d.v && decide (d.color =
        if steps.any (fun (u,v) => joins u v e) then flip omitted e.color else e.color)) &&
    WidthPatch.validate w p q omitted vs

theorem physical_certificate {w p q o vs} (h : certificate w p q o vs=true) :
    p.2.upper=q.2.upper ∧ WidthPatch.validate w p q o vs=true := by
  simp only [certificate,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨by grind,h.2⟩

private def follow (edges : List Edge) (start : Nat) : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | n+1,prev,now =>
    if now=start then [] else now :: (match edges.findSome? (fun e =>
      if e.u == now && e.v != prev then some e.v else if e.v == now && e.u != prev then some e.u else none) with
      | none => []
      | some next => follow edges start n now next)

private def walk (w : Nat) (p q : Pair) : List Nat :=
  let changed := ((interiorEdges w p.1 p.2).zip (interiorEdges w q.1 q.2)).filterMap
    fun (a,b) => if a.color=b.color then none else some a
  match changed with
  | [] => []
  | e::_ => e.u :: follow changed e.u (4*w) e.u e.v

private def candidate (w : Nat) (p q : Pair) := decide (p.2.upper=q.2.upper) && decide (p≠q) &&
  decide (p.1.offset+p.2.offset=q.1.offset+q.2.offset) &&
  colors.any (fun o => p.1.marks.atColor o == q.1.marks.atColor o &&
    p.2.marks.atColor o == q.2.marks.atColor o && certificate w p q o (walk w p q))

private theorem candidate_sound {w p q} (h : candidate w p q=true) :
    ∃ o vs, certificate w p q o vs=true := by
  simp only [candidate,Bool.and_eq_true] at h
  obtain ⟨o,_,hc⟩ := List.any_eq_true.mp h.2
  simp only [Bool.and_eq_true] at hc
  exact ⟨o,_,hc.2⟩

private def checkCut (w : Nat) (v : Word) : Bool :=
  let ps := pairList v
  ps.all fun p => !markedTiles w p.1 p.2 || ps.any (candidate w p)

private theorem checks :
    FiveFold.states.toList.all (checkCut 5)=true ∧
    Windows.balancedCuts.toList.all (checkCut 6)=true := by native_decide

/-- For both tube widths the actual marked-window enumeration supplies
the replacement tiles, preserved endpoints and an ordered cycle witness. -/
theorem marked_cycle {w : Nat} {v : Word} {l h : Tile}
    (state : (w=5 ∧ v∈FiveFold.states.toList) ∨ (w=6 ∧ v∈Windows.balancedCuts.toList))
    (hl : l∈beltTiles false v) (hh : h∈beltTiles true l.upper)
    (marked : markedTiles w l h=true) :
    ∃ l' ∈ beltTiles false v, ∃ h' ∈ beltTiles true l'.upper,
      h'.upper=h.upper ∧ (l',h')≠(l,h) ∧ l'.offset+h'.offset=l.offset+h.offset ∧
      ∃ o vs, certificate w (l,h) (l',h') o vs=true := by
  have ok : checkCut w v=true := by
    rcases state with ⟨rfl,hv⟩|⟨rfl,hv⟩
    · exact List.all_eq_true.mp checks.1 _ hv
    · exact List.all_eq_true.mp checks.2 _ hv
  have mem : (l,h) ∈ pairList v := List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨h,hh,rfl⟩⟩
  have e := List.all_eq_true.mp ok _ mem
  simp only [marked,Bool.not_true,Bool.false_or] at e
  obtain ⟨q,hq,cand⟩ := List.any_eq_true.mp e
  obtain ⟨l',hl',tail⟩ := List.mem_flatMap.mp hq
  obtain ⟨h',hh',rfl⟩ := List.mem_map.mp tail
  have first := cand
  simp only [candidate,Bool.and_eq_true,decide_eq_true_eq] at first
  exact ⟨l',hl',h',hh',first.1.1.1.symm,Ne.symm first.1.1.2,first.1.2.symm,candidate_sound cand⟩

/-- A legal replacement at fixed cuts extends across every north-cap
completion of even belt depth. -/
theorem replace_in_prefix {n w : Nat} {v : Word} {l h : Tile} {rest : Code}
    (state : (w=5 ∧ v∈FiveFold.states.toList) ∨ (w=6 ∧ v∈Windows.balancedCuts.toList))
    (orig : l::h::rest ∈ codes (2*n+2) v) (mark : markedTiles w l h=true) :
    ∃ l' h', l'::h'::rest ∈ codes (2*n+2) v ∧ (l',h')≠(l,h) ∧
      ∃ o vs, certificate w (l,h) (l',h') o vs=true := by
  have eq (k : Nat) (v : Word) (t : Tile) (xs : Code) : t::xs ∈ codes (k+1) v ↔
      t ∈ beltTiles (k%2==0) v ∧ xs∈codes k t.upper := by
    simp [codes,List.mem_flatMap,List.mem_map]
  rw [eq,eq,show (2*n+1)%2=1 by omega,show (2*n)%2=0 by omega] at orig
  obtain ⟨hl,hh,tail⟩ := orig
  obtain ⟨l',hl',h',hh',endEq,ne,_,o,vs,cert⟩ := marked_cycle state hl hh mark
  refine ⟨l',h',?_,ne,o,vs,cert⟩
  rw [eq,eq,show (2*n+1)%2=1 by omega,show (2*n)%2=0 by omega]
  exact ⟨hl',hh',endEq.symm ▸ tail⟩

end ParityTunneling.InteriorSwitch
