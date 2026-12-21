import Tait.NanotubeConnectivity

namespace Tait.Nanotube.Connectivity
open Tait.Nanotube

def ends (w : Nat) (accept : Word → Bool) : List Tile :=
  ((words w).filter accept).flatMap (poleTiles false)

def closedCodes (w L : Nat) (accept : Word → Bool) : List Code :=
  (ends w accept).flatMap fun p => (codes L p.upper).map fun xs => p :: xs

def EndValid (w L : Nat) (accept : Word → Bool) (r : Residue) (x : Code) : Prop :=
  x ∈ closedCodes w L accept ∧ residue x = r

def EndProperty (w L : Nat) (accept : Word → Bool) : Prop :=
  ∀ r x y, EndValid w L accept r x → EndValid w L accept r y →
    Joined (EndValid w L accept r) x y

def closedBase (w L : Nat) (accept : Word → Bool) : Bool :=
  four.all fun r => connects swap ((closedCodes w L accept).filter fun x => decide (residue x = r))

theorem closedBase_sound {w L : Nat} {accept : Word → Bool} (h : closedBase w L accept = true) :
    EndProperty w L accept := by
  intro r a b ha hb
  let cs := (closedCodes w L accept).filter fun x => decide (residue x = r)
  have mem (x : Code) : x∈cs ↔ EndValid w L accept r x := by simp [cs,EndValid]
  exact connects_sound swap cs (List.all_eq_true.mp h _ (mem_four _))
    (fun a b => EndValid w L accept r a ∧ EndValid w L accept r b ∧ swap a b = true)
    id (fun x hx y hy H => .edge ⟨(mem _).mp hx,(mem _).mp hy,H⟩)
    _ ((mem _).mpr ha) _ ((mem _).mpr hb)

theorem ends_good {w : Nat} {accept : Word → Bool} {p : Tile} (hp : p ∈ ends w accept) :
    p.upper.length = w ∧ accept p.upper = true := by
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨hw,ha⟩ := List.mem_filter.mp hv
  have hw := (mem_words _ _).mp hw
  obtain ⟨seed,_,ht⟩ := List.mem_filterMap.mp hp
  cases hh : polePath false v seed with
  | none => simp [hh] at ht
  | some z =>
    obtain ⟨last,r⟩ := z
    by_cases he : last = seed
    · simp [hh,he] at ht
      subst p
      exact ⟨hw,ha⟩
    · simp [hh,he] at ht

theorem end_cons {w L : Nat} {accept : Word → Bool} {r : Residue} {p : Tile} {xs : Code} :
    EndValid w L accept r (p::xs) ↔
      p ∈ ends w accept ∧ xs ∈ codes L p.upper ∧ residue xs + p.offset = r := by
  simp [EndValid,closedCodes,residue,List.mem_flatMap,and_assoc]

structure Window where
  middle : Tile
  top : Tile

def tailResidue (p : Tile) (x : Window) : Residue := x.top.offset+x.middle.offset+p.offset

def windows (short : CapState) (r : Residue) (p : Tile) : List Window :=
  (beltTiles (!short.forward) p.upper).flatMap fun m =>
    ((beltTiles short.forward m.upper).filter fun a =>
      (short.table.get a.upper).has (r - (a.offset + m.offset + p.offset))).map fun a => ⟨m,a⟩

structure Terminal where
  pole : Tile
  options : List Window

def terminal (short : CapState) (r : Residue) (p : Tile) : Terminal := ⟨p,windows short r p⟩

def terminalNodes (w : Nat) (accept : Word → Bool) (short long : CapState) (r : Residue) :
    List Terminal :=
  ((ends w accept).filter fun p => (long.table.get p.upper).has (r-p.offset)).map (terminal short r)

def southEdge (p q : Terminal) : Bool :=
  p.options.any fun x => q.options.any fun y =>
    decide (x.top.upper = y.top.upper) && decide (tailResidue p.pole x = tailResidue q.pole y) &&
    swap [p.pole,x.middle,x.top] [q.pole,y.middle,y.top]

def southCheck (w : Nat) (accept : Word → Bool) (short long : CapState) : Bool :=
  four.all fun r => connects southEdge (terminalNodes w accept short long r)

def majorityRed (v : Word) : Bool := fiveAdmissible v && v.count .red == 3

private theorem node_mem {w : Nat} {accept : Word → Bool} {short long : CapState} {r : Residue}
    {n : Terminal} (h : n ∈ terminalNodes w accept short long r) :
    n.options = windows short r n.pole ∧ n.pole∈ends w accept ∧
      (long.table.get n.pole.upper).has (r-n.pole.offset) = true := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, List.mem_filter.mp hp⟩

private theorem node_iff {w L : Nat} {accept : Word → Bool} {short : CapState}
    {r : Residue} {p : Tile} :
    terminal short r p ∈ terminalNodes w accept short (state w L) r ↔
    ∃ xs, EndValid w L accept r (p::xs) := by
  constructor
  · intro h
    obtain ⟨_,hp,active⟩ := node_mem h
    have hw := (ends_good hp).1
    obtain ⟨xs,hm,hr⟩ := (valid_iff_filling _ _ _ hw _).mpr ((state_spec _ _ _ _ hw).mp active)
    refine ⟨xs,end_cons.mpr ⟨hp,hm,?_⟩⟩
    change residue xs+p.offset=r
    rw [hr]
    exact (by decide : ∀ a d : Residue, a-d+d=a) _ _
  · rintro ⟨xs,hx⟩
    obtain ⟨hp,hm,hr⟩ := end_cons.mp hx
    apply List.mem_map.mpr
    refine ⟨p,List.mem_filter.mpr ⟨hp,?_⟩,rfl⟩
    have hw := (ends_good hp).1
    apply (state_spec _ _ _ _ hw).mpr
    apply (valid_iff_filling _ _ _ hw _).mp
    refine ⟨xs,hm,?_⟩
    rw [←hr]
    exact ((by decide : ∀ a d : Residue, a+d-d=a) _ _).symm

private theorem window_mem {short : CapState} {r : Residue} {p : Tile} {x : Window}
    (h : x∈windows short r p) :
    x.middle ∈ beltTiles (!short.forward) p.upper ∧ x.top ∈ beltTiles short.forward x.middle.upper ∧
    (short.table.get x.top.upper).has (r-tailResidue p x) = true := by
  obtain ⟨m,hm,htMap⟩ := List.mem_flatMap.mp h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp htMap
  have hh := List.mem_filter.mp ht
  exact ⟨hm,hh.1,hh.2⟩

private theorem phase_flip (L : Nat) : (!(L%2==0)) = ((L+1)%2==0) := by
  have h : L%2 = 0 ∨ L%2 = 1 := by omega
  rcases h with h|h <;> simp [h] <;> omega

private theorem fit_window {w L : Nat} {accept : Word → Bool} {r : Residue} {p : Tile}
    (hp : p∈ends w accept) {x : Window} (hx : x∈windows (state w L) r p)
    {xs : Code} (pref : Valid L x.top.upper (r-tailResidue p x) xs) :
    EndValid w (L+2) accept r (p::x.middle::x.top::xs) := by
  obtain ⟨hm,ht,_⟩ := window_mem hx
  rw [state_forward,phase_flip] at hm
  rw [state_forward] at ht
  have full := valid_cons_make hm (valid_cons_make ht pref)
  refine end_cons.mpr ⟨hp,full.1,?_⟩
  rw [full.2]
  exact (by decide : ∀ r a b c : Residue, (r-(a+b+c)+a+b)+c=r) _ _ _ _

private theorem same_pole {w L : Nat} {capOK sector : Word → Bool} (ih : coreProperty w L capOK)
    (subset : ∀ v, v.length = w → sector v = true → capOK v = true)
    {r : Residue} {p : Tile} {x y : Code}
    (hx : EndValid w L sector r (p::x)) (hy : EndValid w L sector r (p::y)) :
    Joined (EndValid w L sector r) (p::x) (p::y) := by
  obtain ⟨hp,mx,rx⟩ := end_cons.mp hx
  obtain ⟨_,my,ry⟩ := end_cons.mp hy
  obtain ⟨width,sec⟩ := ends_good hp
  have eq : residue y = residue x :=
    (by decide : ∀ a b d : Residue, a+d=b+d → a=b) _ _ _ (ry.trans rx.symm)
  have path := ih _ width (subset _ width sec) (residue x) x y ⟨mx,rfl⟩ ⟨my,eq⟩
  apply prepend_path p (D := Valid L p.upper (residue x)) _ path
  intro z hz
  exact end_cons.mpr ⟨hp,hz.1,(congrArg (·+p.offset) hz.2).trans rx⟩

private theorem southEdge_sound {w L : Nat} {sector : Word → Bool} {r : Residue} {p q : Terminal}
    (hp : p ∈ terminalNodes w sector (state w L) (state w (L+2)) r)
    (hq : q ∈ terminalNodes w sector (state w L) (state w (L+2)) r)
    (he : southEdge p q = true) :
    ∃ x y, EndValid w (L+2) sector r (p.pole::x) ∧ EndValid w (L+2) sector r (q.pole::y) ∧
      swap (p.pole::x) (q.pole::y) = true := by
  obtain ⟨op,pm,_⟩ := node_mem hp
  obtain ⟨oq,qm,_⟩ := node_mem hq
  simp only [southEdge, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,op,oq] at he
  obtain ⟨x,hx,y,hy,⟨cut,delta⟩,matchColor⟩ := he
  obtain ⟨hm,ht,active⟩ := window_mem hx
  have width := (tile_belt _ _ _ ht).length_eq.trans
    ((tile_belt _ _ _ hm).length_eq.trans (ends_good pm).1)
  obtain ⟨xs,pre⟩ := (valid_iff_filling _ _ _ width _).mpr ((state_spec _ _ _ _ width).mp active)
  have pre' : Valid L y.top.upper (r-tailResidue q.pole y) xs := by rwa [←cut,←delta]
  refine ⟨x.middle::x.top::xs,y.middle::y.top::xs,fit_window pm hx pre,fit_window qm hy pre',?_⟩
  obtain ⟨c,hc,hm⟩ := List.any_eq_true.mp matchColor
  refine List.any_eq_true.mpr ⟨c,hc,?_⟩
  simpa [agree,agree_refl] using hm

/-- A checked graph on south-pole fillings lifts through the two remaining
belts and closes the tube. The cap induction supplies each fixed-pole fibre. -/
theorem south_lift {w L : Nat} {sector capOK : Word → Bool}
    (ih : coreProperty w (L+2) capOK)
    (subset : ∀ v, v.length=w → sector v=true → capOK v=true)
    (checked : southCheck w sector (state w L) (state w (L+2)) = true) :
    EndProperty w (L+2) sector := by
  classical
  intro r x y hx hy
  let nodes := terminalNodes w sector (state w L) (state w (L+2)) r
  have choice : ∀ n ∈ nodes, ∃ a, EndValid w (L+2) sector r (n.pole::a) := by
    rintro ⟨p,opts⟩ hn
    have hh := (node_mem hn).1
    change opts = windows (state w L) r p at hh
    subst opts
    exact node_iff.mp hn
  let pick (n : Terminal) := if h : n∈nodes then Classical.choose (choice n h) else []
  have pv (n : Terminal) (hn : n∈nodes) : EndValid w (L+2) sector r (n.pole::pick n) := by
    simp only [pick,dite_eq_left hn]
    exact Classical.choose_spec (choice n hn)
  have check := List.all_eq_true.mp checked r (mem_four _)
  let R := fun a b => EndValid w (L+2) sector r a ∧ EndValid w (L+2) sector r b ∧ swap a b = true
  have edge : ∀ p∈nodes, ∀ q∈nodes, southEdge p q=true → Path R (p.pole::pick p) (q.pole::pick q) := by
    intro p hp q hq he
    obtain ⟨a,b,va,vb,sw⟩ := southEdge_sound hp hq he
    exact .trans (same_pole ih subset (pv p hp) va)
      (.trans (.edge ⟨va,vb,sw⟩) (same_pole ih subset vb (pv q hq)))
  have path := connects_sound _ nodes check R (fun p => p.pole::pick p) edge
  obtain ⟨p,_,h⟩ := List.mem_flatMap.mp hx.1
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨q,_,h⟩ := List.mem_flatMap.mp hy.1
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  let np := terminal (state w L) r p
  let nq := terminal (state w L) r q
  have hnp : np∈nodes := node_iff.mpr ⟨a,hx⟩
  have hnq : nq∈nodes := node_iff.mpr ⟨b,hy⟩
  exact .trans (same_pole ih subset hx (pv np hnp))
    (.trans (path _ hnp _ hnq) (same_pole ih subset (pv nq hnq) hy))

end Tait.Nanotube.Connectivity
