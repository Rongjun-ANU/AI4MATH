import Tait.Strands
import Tait.Parity

namespace Tait.Skeleton
open Strands

abbrev Dart (V : Type) := V × Port

/-- Cubic graph specified by the edge pairing of its three ports per vertex. -/
structure Graph (V : Type) where
  vs : List V
  complete : ∀ v, v ∈ vs
  nodup : vs.Nodup
  opp : Dart V → Dart V
  reverse : ∀ d, opp (opp d) = d
  fixedFree : ∀ d, opp d ≠ d

def Proper (g : Graph V) (c : V → Frame) := ∀ d : Dart V,
  (colors (c d.1)).get d.2 = (colors (c (g.opp d).1)).get (g.opp d).2

def tag (a b : V → Frame) (d : Dart V) := delta (a d.1) (b d.1) d.2

def localTurn (p q : Frame) (i : Port) : Port :=
  if degree p q = 2 ∧ delta p q i ≠ 0
  then ((List.finRange 3).find? fun j => j != i && delta p q j != 0).getD i
  else i

private theorem turn_turn : ∀ p q i, localTurn p q (localTurn p q i) = i := by decide
private theorem turn_tag : ∀ p q i, delta p q (localTurn p q i) = delta p q i := by decide
private theorem fixed_iff : ∀ p q i, delta p q i ≠ 0 → (localTurn p q i=i ↔ degree p q=3) := by decide
private theorem label_inj : ∀ p q i j, degree p q=3 → delta p q i=delta p q j → i=j := by decide
private theorem changed_at_branch : ∀ p q i, degree p q=3 → delta p q i ≠ 0 := by decide

abbrev Active (a b : V → Frame) := {d : Dart V // tag a b d ≠ 0}

theorem edge_tag {g : Graph V} {a b} (ha : Proper g a) (hb : Proper g b) (d : Dart V) :
    tag a b (g.opp d) = tag a b d := by unfold tag delta; rw [ha d,hb d]

def support (g : Graph V) (a b : V → Frame) (ha : Proper g a) (hb : Proper g b) : System (Active a b) where
  darts := (g.vs.flatMap fun v => (List.finRange 3).map (v,·)).filterMap
    (fun d => if h : tag a b d ≠ 0 then some ⟨d,h⟩ else none)
  complete := by
    rintro ⟨⟨v,i⟩,h⟩
    exact List.mem_filterMap.mpr ⟨(v,i),List.mem_flatMap.mpr ⟨v,g.complete _,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩, by simp [h]⟩
  edge := fun d => ⟨g.opp d.val,by rw [edge_tag ha hb]; exact d.property⟩
  turn := fun d => ⟨(d.val.1,localTurn (a d.val.1) (b d.val.1) d.val.2),by simpa [tag,turn_tag] using d.property⟩
  ee := fun d => Subtype.ext (g.reverse _)
  tt := fun d => Subtype.ext (Prod.ext rfl (turn_turn _ _ _))
  free := fun d he => g.fixedFree _ (congrArg Subtype.val he)

variable {g : Graph V} {a b : V → Frame} (ha : Proper g a) (hb : Proper g b)
private abbrev S := support g a b ha hb

theorem fixed_branch (d : Active a b) :
    (S ha hb).turn d = d ↔ degree (a d.val.1) (b d.val.1) = 3 := by
  have h := fixed_iff (a d.val.1) (b d.val.1) d.val.2 d.property
  exact ⟨fun e => h.mp (congrArg (fun x : Active a b => x.val.2) e),
    fun e => Subtype.ext (Prod.ext rfl (h.mpr e))⟩

theorem constant_label {x y : Active a b} (path : (S ha hb).InStrand x y) :
    tag a b y.val = tag a b x.val := by
  induction path with
  | here => rfl
  | @cross d _ ih => exact (edge_tag ha hb d.val).trans ih
  | @through d _ ih => exact (turn_tag _ _ _).trans ih

private theorem path_trans {s : System D} {a b c : D} (h : s.InStrand a b) (j : s.InStrand b c) :
    s.InStrand a c := by
  induction j with | here => exact h | cross _ ih => exact .cross ih | through _ ih => exact .through ih

private theorem path_symm {s : System D} {a b : D} (h : s.InStrand a b) : s.InStrand b a := by
  induction h with
  | here => exact .here
  | @cross d h ih =>
    exact path_trans (show s.InStrand (s.edge d) d by simpa [s.ee] using
      (System.InStrand.cross (.here) : s.InStrand (s.edge d) (s.edge (s.edge d)))) ih
  | @through d h ih =>
    exact path_trans (show s.InStrand (s.turn d) d by simpa [s.tt] using
      (System.InStrand.through (.here) : s.InStrand (s.turn d) (s.turn (s.turn d)))) ih

abbrev End (a b : V → Frame) := {d : Active a b // degree (a d.val.1) (b d.val.1) = 3}

private theorem mate_exists (x : End a b) : ∃ y, ((S ha hb).InStrand x.val y ∧ (S ha hb).turn y = y ∧ y ≠ x.val) ∧
    ∀ z, (S ha hb).InStrand x.val z → (S ha hb).turn z=z → z≠x.val → z=y :=
  (S ha hb).unique_other_end ((fixed_branch ha hb x.val).mpr x.property)

/-- The other end of the unique maximal constant-label strand issuing from a branching port. -/
noncomputable def mate (x : End a b) : End a b :=
  ⟨Classical.choose (mate_exists ha hb x),
    (fixed_branch ha hb _).mp (Classical.choose_spec (mate_exists ha hb x)).1.2.1⟩

theorem mate_path (x : End a b) : (S ha hb).InStrand x.val (mate ha hb x).val :=
  (Classical.choose_spec (mate_exists ha hb x)).1.1

theorem mate_ne (x : End a b) : (mate ha hb x).val ≠ x.val :=
  (Classical.choose_spec (mate_exists ha hb x)).1.2.2

theorem mate_unique (x y : End a b) (path : (S ha hb).InStrand x.val y.val) (ne : y.val ≠ x.val) :
    y = mate ha hb x := Subtype.ext ((Classical.choose_spec (mate_exists ha hb x)).2 _ path
      ((fixed_branch ha hb y.val).mpr y.property) ne)

theorem mate_mate (x : End a b) : mate ha hb (mate ha hb x) = x :=
  (mate_unique ha hb _ _ (path_symm (mate_path ha hb x)) (Ne.symm (mate_ne ha hb x))).symm

theorem mate_loopless (x : End a b) : (mate ha hb x).val.val.1 ≠ x.val.val.1 := by
  intro eqv
  have same := constant_label ha hb (mate_path ha hb x)
  unfold tag at same
  rw [eqv] at same
  have eqp := label_inj _ _ _ _ x.property same
  exact mate_ne ha hb x (Subtype.ext (Prod.ext eqv eqp))

theorem regular_or_strand (x : Active a b) :
    (∃ m, (S ha hb).Period x m ∧ ∀ i, degree (a ((S ha hb).go x i).val.1) (b ((S ha hb).go x i).val.1) = 2) ∨
    ∃ y : End a b, (S ha hb).InStrand x y.val ∧ (S ha hb).InStrand y.val (mate ha hb y).val := by
  by_cases found : ∃ y : Active a b, (S ha hb).InStrand x y ∧ (S ha hb).turn y = y
  · obtain ⟨y,walk,fixy⟩ := found
    let z : End a b := ⟨y,(fixed_branch ha hb _).mp fixy⟩
    exact .inr ⟨z,walk,mate_path ha hb z⟩
  · have noEnd := fun (d : Active a b) (path : (S ha hb).InStrand x d) eq => found ⟨d,path,eq⟩
    obtain ⟨m,per,rest⟩ := (S ha hb).periodic_through noEnd
    refine .inl ⟨m,per,fun i => ?_⟩
    let d := (S ha hb).go x i
    have nn : degree (a d.val.1) (b d.val.1) ≠ 3 := fun h => rest i ((fixed_branch ha hb _).mpr h)
    have active : ∀ p q i, delta p q i ≠ 0 → degree p q=2 ∨ degree p q=3 := by decide
    exact (active _ _ _ d.property).resolve_right nn

/-- Traversal of a degree-two vertex exchanges the two changed colours. -/
private theorem swap_through : ∀ p q i, delta p q i ≠ 0 → degree p q = 2 →
    (colors p).get (localTurn p q i) = (colors q).get i ∧
    (colors q).get (localTurn p q i) = (colors p).get i := by decide

def pairAt (a b : V → Frame) (d : Active a b) :=
  ((colors (a d.val.1)).get d.val.2,(colors (b d.val.1)).get d.val.2)

theorem alternating_step (d : Active a b)
    (through : degree (a ((S ha hb).edge d).val.1) (b ((S ha hb).edge d).val.1) = 2) :
    pairAt a b ((S ha hb).step d) = (pairAt a b d).swap := by
  let e := (S ha hb).edge d
  have h := swap_through _ _ _ e.property through
  exact Prod.ext (h.1.trans (hb d.val).symm) (h.2.trans (ha d.val).symm)

theorem kempe_cycle {x : Active a b}
    (noBranch : ∀ d, (S ha hb).InStrand x d → degree (a d.val.1) (b d.val.1) ≠ 3) :
    ∃ m, (S ha hb).Period x m ∧ m%2=0 ∧ ∀ i, pairAt a b ((S ha hb).go x i) =
      if i%2=0 then pairAt a b x else (pairAt a b x).swap := by
  obtain ⟨m,per⟩ := (S ha hb).period x
  have alternate (i : Nat) : pairAt a b ((S ha hb).go x i) =
      if i%2=0 then pairAt a b x else (pairAt a b x).swap := by
    induction i with
    | zero => rfl
    | succ i ih =>
      let d := (S ha hb).go x i
      let e := (S ha hb).edge d
      have act : ∀ p q i, delta p q i ≠ 0 → degree p q=2 ∨ degree p q=3 := by decide
      have through := (act _ _ _ e.property).resolve_right (noBranch e (.cross ((S ha hb).in_go x i)))
      change pairAt a b ((S ha hb).step d) = _
      rw [alternating_step ha hb d through]
      change (pairAt a b ((S ha hb).go x i)).swap = _
      rw [ih]
      by_cases h : i%2=0
      · simp [h,show (i+1)%2≠0 by omega]
      · simp [h,show (i+1)%2=0 by omega]
  refine ⟨m,per,?_,alternate⟩
  by_cases h : m%2=0
  · exact h
  · have same := alternate m
    rw [per.closes,ite_eq_right h] at same
    have eq := congrArg Prod.fst same
    have diff : ∀ p q i, delta p q i ≠ 0 → (colors p).get i ≠ (colors q).get i := by decide
    exact False.elim (diff _ _ _ x.property eq)

/-- At each branch there is precisely one port for each nonzero flow colour. -/
def portOf (p q : Frame) (j : Color) :=
  ((List.finRange 3).find? fun i => delta p q i == j.val+1).getD 0
private theorem port_label : ∀ p q j, degree p q=3 → delta p q (portOf p q j)=j.val+1 := by decide

abbrev Branch (a b : V → Frame) := {v : V // degree (a v) (b v) = 3}

def atLabel (v : Branch a b) (j : Color) : End a b :=
  ⟨⟨(v.val,portOf (a v.val) (b v.val) j),changed_at_branch _ _ _ v.property⟩,v.property⟩

noncomputable def neighbor (j : Color) (v : Branch a b) : Branch a b :=
  ⟨(mate ha hb (atLabel v j)).val.val.1,(mate ha hb (atLabel v j)).property⟩

theorem neighbor_free (j : Color) (v : Branch a b) : neighbor ha hb j v ≠ v :=
  fun h => mate_loopless ha hb (atLabel v j) (congrArg Subtype.val h)

theorem same_end (v : Branch a b) (j : Color) :
    atLabel (neighbor ha hb j v) j = mate ha hb (atLabel v j) := by
  let y := mate ha hb (atLabel v j)
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · rfl
  apply label_inj _ _ _ _ y.property
  have first := port_label (a v.val) (b v.val) j v.property
  have second := constant_label ha hb (mate_path ha hb (atLabel v j))
  exact (port_label _ _ _ y.property).trans (second.trans first).symm

theorem neighbor_involution (j : Color) (v : Branch a b) :
    neighbor ha hb j (neighbor ha hb j v) = v := by
  apply Subtype.ext
  change (mate ha hb (atLabel (neighbor ha hb j v) j)).val.val.1 = v.val
  rw [same_end,mate_mate]; rfl

/-- With exactly two branch vertices each of their three differently coloured
ports ends at the other vertex, giving the theta multigraph. -/
theorem two_vertices_theta (v w : Branch a b) (_distinct : v ≠ w) (only : ∀ x : Branch a b,x=v ∨ x=w) :
    ∀ j, neighbor ha hb j v = w ∧ neighbor ha hb j w = v := by
  intro j
  exact ⟨(only _).resolve_left (neighbor_free ha hb j v),(only _).resolve_right (neighbor_free ha hb j w)⟩

end Tait.Skeleton
