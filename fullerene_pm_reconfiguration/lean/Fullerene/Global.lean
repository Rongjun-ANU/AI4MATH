-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Sectors
namespace Fullerene
variable {p n q L : Nat} {u v : Word} {e : Tile}
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def anchor : Nat → Tile
  | 0 => ⟨0,0⟩
  | 2 => ⟨3,2⟩
  | 4 => ⟨15,10⟩
  | _ => ⟨63,42⟩

def column (e : Tile) : Nat → Word
  | 0 => [e]
  | n+1 => idle e.d :: column e n

def straight (q n : Nat) := foot (anchor q) :: column (anchor q) n

theorem column_node (e : Tile) (n : Nat) : node (column e n) = e.d := by
  cases n <;> rfl

theorem column_mem (hp : Width p) (he : e ∈ caps p) : Pref p n (column e n) := by
  induction n with
  | zero => exact .top he
  | succ n ih =>
    exact .add ih (by rw [column_node]; exact idle_mem hp (cap_spec hp he).1)

theorem anchor_mem (h : Admissible p q) : anchor q ∈ ports p q := by
  rcases h with ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl|rfl⟩ <;> decide +kernel

theorem Admissible.width (h : Admissible p q) : Width p := by
  unfold Admissible at h; unfold Width; omega

theorem straight_mem (h : Admissible p q) : Sec p n q (straight q n) :=
  finish (anchor_mem h) ⟨column_mem h.width (mem_ports.mp (anchor_mem h)).1,column_node _ _⟩

/-- Exact thresholds in every populated sector. n=k-1 and q=p-flux. -/
theorem intra_exact (h : Admissible p q) (hn : 1 ≤ n) :
    Exact (PM p n) (Sec p n q) (limit p n q) := by
  refine ⟨⟨_,straight_mem h⟩,sector_upper h hn,?_,fun _ c => sector_lower h hn c⟩
  by_cases hz : q = 0
  · exact .inl (by simp [limit,hz])
  refine .inr ⟨?_,?_⟩
  all_goals
    unfold limit
    repeat' first | split | omega

theorem populated (hp : Width p) : (∃ w, Sec p n q w) ↔ Admissible p q := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact admissible_of hp hw
  · intro h
    exact ⟨_,straight_mem h⟩

theorem column_dist (x y : Tile) (n : Nat) :
    dist (column x n) (column y n) = cost x y + n * cost (idle x.d) (idle y.d) := by
  induction n with
  | zero => simp [column,dist]
  | succ n ih => rw [column,column,dist,ih,Nat.succ_mul]; omega

theorem bridge_cost (h : q = 0 ∨ q = 2 ∨ q = 4) :
    dist (straight q n) (straight (q+2) n) = 4*(n+1) := by
  have a : cost (foot (anchor q)) (foot (anchor (q+2))) = 1 ∧
      cost (anchor q) (anchor (q+2)) = 3 ∧
      cost (idle (anchor q).d) (idle (anchor (q+2)).d) = 4 := by
    rcases h with rfl|rfl|rfl <;> decide +kernel
  unfold straight
  rw [dist,column_dist,a.1,a.2.1,a.2.2]; omega

theorem bridge_single (ha : Admissible p q) (hb : Admissible p (q+2)) :
    Single (PM p n) (straight q n) (straight (q+2) n) := by
  have h1 := straight_mem (n := n) ha
  have h2 := straight_mem (n := n) hb
  have hd := bridge_cost (n := n) (q := q) (by unfold Admissible at *; omega)
  have hne : holes (straight q n) ≠ holes (straight (q+2) n) := by rw [h1.2,h2.2]; omega
  refine ⟨fun eq => hne (congrArg holes eq),?_⟩
  intro w hw eq
  by_cases hv : holes w = holes (straight q n)
  · have g := crossing_gap ha.width hw h2.1 (hv ▸ hne)
    exact .inl (dist_zero.mp (show dist (straight q n) w = 0 by omega)).symm
  · have g := crossing_gap ha.width h1.1 hw (Ne.symm hv)
    exact .inr (dist_zero.mp (show dist w (straight (q+2) n) = 0 by omega))

def Cross (p n L : Nat) := ∃ u v, PM p n u ∧ PM p n v ∧ holes u ≠ holes v ∧
    Single (PM p n) u v ∧ dist u v ≤ L

theorem cross_exact (hp : Width p) : Cross p n L ↔ 4*(n+1) ≤ L := by
  constructor
  · rintro ⟨u,v,hu,hv,ne,_,d⟩
    exact Nat.le_trans (crossing_gap hp hu hv ne) d
  · intro d
    have a : Admissible p 0 := by unfold Admissible; unfold Width at hp; omega
    have b : Admissible p 2 := by unfold Admissible; unfold Width at hp; omega
    have x := straight_mem (n:=n) a
    have y := straight_mem (n:=n) b
    exact ⟨_,_,x.1,y.1,by rw [x.2,y.2]; decide,bridge_single a b,
      Nat.le_trans (Nat.le_of_eq (bridge_cost (.inl rfl))) d⟩

def globalLimit (p n : Nat) : Nat :=
  if p = 5 then 4*(n+1) else max 12 (4*(n+1))

theorem up_bridge (ha : Admissible p q) (hb : Admissible p (q+2)) :
    Chain (PM p n) (globalLimit p n) (straight q n) (straight (q+2) n) := by
  apply Chain.hop (straight_mem ha).1 (straight_mem hb).1
  rw [bridge_cost (by unfold Admissible at *; omega)]
  unfold globalLimit; split <;> omega

theorem root_chain (h : Admissible p q) :
    Chain (PM p n) (globalLimit p n) (straight 0 n) (straight q n) := by
  have a : Admissible p 0 := by unfold Admissible at *; omega
  have b : Admissible p 2 := by unfold Admissible at *; omega
  have c : Admissible p 4 := by unfold Admissible at *; omega
  have t : q = 0 ∨ q = 2 ∨ q = 4 ∨ q = 6 := by unfold Admissible at *; omega
  rcases t with rfl|rfl|rfl|rfl
  · exact .refl (straight_mem a).1
  · exact up_bridge a b
  · exact .trans (up_bridge a b) (up_bridge b c)
  · exact .trans (up_bridge a b) (.trans (up_bridge b c) (up_bridge c h))

theorem root_all (hp : Width p) (hn : 1 ≤ n) (hu : PM p n u) :
    Chain (PM p n) (globalLimit p n) (straight 0 n) u := by
  have h := admissible_of hp hu
  refine .trans (root_chain h) ((sector_joined h hn (straight_mem h) ⟨hu,rfl⟩).mono
    (fun _ a => a.1) ?_)
  unfold limit globalLimit
  unfold Admissible at h
  repeat' first | split | omega

theorem global_upper (hp : Width p) (hn : 1 ≤ n) :
    Connected (PM p n) (PM p n) (globalLimit p n) := by
  intro x y hx hy
  exact ((root_all hp hn hx).symm.trans (root_all hp hn hy)).walk (fun _ _ _ _ _ hc _ => hc)

theorem global_gap (hp : Width p) (c : Connected (PM p n) (PM p n) L) :
    4*(n+1) ≤ L := by
  have a : Admissible p 0 := by unfold Admissible; unfold Width at hp; omega
  have b : Admissible p 2 := by unfold Admissible; unfold Width at hp; omega
  have x := straight_mem (n:=n) a
  have y := straight_mem (n:=n) b
  apply Classical.byContradiction
  intro lt
  have eq : holes (straight 0 n) = holes (straight 2 n) := by
    refine (c x.1 y.1).invariant holes ?_
    intro u v hu hv d
    exact Classical.byContradiction fun ne => lt (Nat.le_trans (crossing_gap hp hu hv ne) d)
  rw [x.2,y.2] at eq
  contradiction

def exceptional : Word := [⟨0,36⟩,⟨54,1161⟩,⟨27,18⟩]

theorem exceptional_mem : Sec 6 1 4 exceptional := by
  apply (mem_words (by decide)).mp
  decide +kernel

theorem exceptional_gap (h : PM 6 1 u) (ne : u ≠ exceptional) : 12 ≤ dist exceptional u := by
  have check : [0,2,4,6].all (fun q => (words 6 q 1).all fun w =>
    w == exceptional || 12 ≤ dist exceptional w) = true := by decide +kernel
  have a := admissible_of (by decide) h
  have t : holes u ∈ [0,2,4,6] := by
    unfold Admissible at a
    simp; omega
  have b := List.all_eq_true.mp (List.all_eq_true.mp check _ t) _
    ((mem_words (by decide)).mpr ⟨h,rfl⟩)
  simpa [ne] using b

theorem exceptional_lower (c : Connected (PM 6 1) (PM 6 1) L) : 12 ≤ L := by
  have b := straight_mem (n:=1) (p:=6) (q:=0) (by unfold Admissible; omega)
  have go := c exceptional_mem.1 b.1
  have iso (w z) (hw : PM 6 1 w) (hz : PM 6 1 z) (d : dist w z ≤ L)
      (lt : ¬12 ≤ L) : (w = exceptional) = (z = exceptional) := by
    apply propext
    constructor
    · rintro rfl
      exact Classical.byContradiction fun ne => lt (Nat.le_trans (exceptional_gap hz ne) d)
    · rintro rfl
      rw [dist_symm] at d
      exact Classical.byContradiction fun ne => lt (Nat.le_trans (exceptional_gap hw ne) d)
  apply Classical.byContradiction
  intro lt
  have eq := go.invariant (fun x => decide (x = exceptional)) (fun a b ha hb d => by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact Iff.of_eq (iso a b ha hb d lt))
  have bad : straight 0 1 = exceptional := by simpa using eq
  have x := b.2
  rw [bad,exceptional_mem.2] at x
  contradiction

/-- k is the number of cuts, n the number of belt rings. -/
theorem global_exact (hp : Width p) (hn : 1 ≤ n) :
    Exact (PM p n) (PM p n) (globalLimit p n) := by
  have a : Admissible p 0 := by unfold Admissible; unfold Width at hp; omega
  refine ⟨⟨_,(straight_mem a).1⟩,global_upper hp hn,.inr ⟨?_,?_⟩,?_⟩
  · unfold globalLimit; split <;> omega
  · unfold globalLimit; split <;> omega
  intro m c
  have low := global_gap hp c
  rcases hp with rfl|rfl
  · exact low
  by_cases h : n = 1
  · subst n; exact exceptional_lower c
  · simp [globalLimit]; omega

end Fullerene
