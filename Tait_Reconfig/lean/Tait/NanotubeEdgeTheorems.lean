import Tait.NanotubeGraphCosts

namespace Tait.Nanotube.GraphRows
open Tait.Nanotube Tait.Nanotube.Connectivity

abbrev ColoringAt (w L : Nat) (g : EdgeColoring) := IsProper w L Sector.all.accepts g

def EdgeMove (w L budget : Nat) (a b : EdgeColoring) : Prop :=
  ColoringAt w L a ∧ ColoringAt w L b ∧ ∃ c, counts L a b=some c ∧ c.branches≤budget

abbrev EdgeReach (w L k : Nat) := Path (EdgeMove w L k)
def EdgeConnected (w L k : Nat) := ∀ a b, ColoringAt w L a → ColoringAt w L b → EdgeReach w L k a b
def EdgeCrosses (w L k : Nat) := EdgeConnected w L 0 ∨ ∃ a b, EdgeMove w L k a b ∧ ¬EdgeReach w L 0 a b
def BothThresholds (w L k : Nat) := LeastAt (EdgeCrosses w L) k ∧ LeastAt (EdgeConnected w L) k

def signResidue (L : Nat) (g : EdgeColoring) : Residue :=
  ((counts L g g).map (fun c => residueOf c.positiveA)).getD 0

def TwoParityClasses (w L : Nat) :=
  (∃ a b, ColoringAt w L a ∧ ColoringAt w L b ∧ signResidue L a≠signResidue L b ∧
    ∀ g, ColoringAt w L g → EdgeReach w L 0 g a ∨ EdgeReach w L 0 g b) ∧
  ∀ a b, ColoringAt w L a → ColoringAt w L b → (EdgeReach w L 0 a b ↔ signResidue L a=signResidue L b)

private abbrev Width (w : Nat) := w=5 ∨ w=6

private theorem width_pos {w} (h : Width w) : 0<w := by rcases h with rfl|rfl <;> decide

private theorem aligned {w L} (h : Width w) : Thresholds.AlignAll w L := by
  rcases h with rfl|rfl
  · exact fun a b => alignClosed5 L .all .all a b
  · exact fun a b => alignClosed6 L .all .all a b

private def graph (L : Nat) (x : Code) : EdgeColoring := (decode L x).getD ⟨.north [] [],[]⟩

private theorem graph_spec {w L x} (hx : Thresholds.Member w L x) :
    ColoringAt w L (graph L x) ∧ decode L x=some (graph L x) := by
  obtain ⟨g,d,h⟩ := sound w L _ hx
  simpa [graph,d] using h

private noncomputable def record (w L : Nat) (g : EdgeColoring) : Code := by
  classical
  exact if h : ColoringAt w L g then (complete h).choose else []

private theorem record_spec {w L g} (hg : ColoringAt w L g) :
    Thresholds.Member w L (record w L g) ∧ decode L (record w L g)=some g := by
  classical
  simpa [record,hg] using (complete hg).choose_spec

private theorem graph_record {w L g} (hg : ColoringAt w L g) : graph L (record w L g)=g := by
  simp [graph,(record_spec hg).2]

private theorem record_graph {w L x} (hw : Width w) (hx : Thresholds.Member w L x) :
    record w L (graph L x)=x := by
  have g := graph_spec hx
  have r := record_spec g.1
  exact injective w L (width_pos hw) _ r.1 hx (r.2.trans g.2.symm)

private theorem graph_counts {w L x y} (hw : Width w) (hx : Thresholds.Member w L x) (hy : Thresholds.Member w L y) :
    ∃ c, replayClosed L x y=some c ∧ counts L (graph L x) (graph L y)=some c ∧ CountsFor x y c := by
  obtain ⟨c,run,_,stats⟩ := aligned hw hx hy
  obtain ⟨g,h,ga,hb,eq⟩ := decoded_counts w L (width_pos hw) hx hy run
  exact ⟨c,run,by simpa [graph,ga,hb] using eq,stats⟩

private theorem graph_sign {w L x} (hw : Width w) (hx : Thresholds.Member w L x) :
    signResidue L (graph L x)=residue x := by
  obtain ⟨c,_,h,s⟩ := graph_counts hw hx hx
  simpa [signResidue,h] using s.first

private theorem move_graph {w L k x y} (hw : Width w) (hx : Thresholds.Member w L x) (hy : Thresholds.Member w L y) :
    Thresholds.MoveAt w L k x y ↔ EdgeMove w L k (graph L x) (graph L y) := by
  obtain ⟨c,r,s,_⟩ := graph_counts hw hx hy
  constructor
  · rintro ⟨_,_,d,dr,ok⟩
    exact ⟨(graph_spec hx).1,(graph_spec hy).1,c,s,((Option.some.inj (dr.symm.trans r)) ▸ ok)⟩
  · rintro ⟨_,_,d,ds,ok⟩
    exact ⟨hx,hy,c,r,((Option.some.inj (ds.symm.trans s)) ▸ ok)⟩

private theorem pathMap {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
    (f : A → B) (step : ∀ {x y}, R x y → S (f x) (f y)) {x y} (p : Path R x y) : Path S (f x) (f y) := by
  induction p with
  | refl => exact .refl _
  | edge h => exact .edge (step h)
  | symm _ ih => exact .symm ih
  | trans _ _ p q => exact .trans p q

private theorem move_record {w L k a b} (hw : Width w) (m : EdgeMove w L k a b) :
    Thresholds.MoveAt w L k (record w L a) (record w L b) := by
  apply (move_graph hw (record_spec m.1).1 (record_spec m.2.1).1).mpr
  simpa [graph_record m.1,graph_record m.2.1] using m

private theorem reach_graph {w L k x y} (hw : Width w) (hx : Thresholds.Member w L x) (hy : Thresholds.Member w L y) :
    Thresholds.Reach w L k x y ↔ EdgeReach w L k (graph L x) (graph L y) := by
  constructor
  · exact pathMap _ (fun h => (move_graph hw h.1 h.2.1).mp h)
  · intro p
    have h := pathMap (record w L) (move_record hw) p
    simpa [record_graph hw hx,record_graph hw hy] using h

private theorem conn_iff {w L k} (hw : Width w) : Thresholds.Connected w L k ↔ EdgeConnected w L k := by
  constructor
  · intro conn a b ha hb
    have ra := record_spec ha; have rb := record_spec hb
    have walk := (reach_graph hw ra.1 rb.1).mp (conn _ _ ra.1 rb.1)
    simpa [graph_record ha,graph_record hb] using walk
  · intro conn x y hx hy
    exact (reach_graph hw hx hy).mpr (conn _ _ (graph_spec hx).1 (graph_spec hy).1)

private theorem cross_iff {w L k} (hw : Width w) : Thresholds.Crosses w L k ↔ EdgeCrosses w L k := by
  constructor
  · rintro (conn|⟨x,y,m,apart⟩)
    · exact .inl ((conn_iff hw).mp conn)
    · exact .inr ⟨_,_,(move_graph hw m.1 m.2.1).mp m,fun p => apart ((reach_graph hw m.1 m.2.1).mpr p)⟩
  · rintro (conn|⟨a,b,m,apart⟩)
    · exact .inl ((conn_iff hw).mpr conn)
    · have move := move_record hw m
      refine .inr ⟨_,_,move,fun h => apart ?_⟩
      have walk := (reach_graph hw move.1 move.2.1).mp h
      simpa [graph_record m.1,graph_record m.2.1] using walk

private theorem least_iff {A B : Nat → Prop} (eq : ∀ k, A k ↔ B k) {k} (h : LeastAt A k) : LeastAt B k :=
  ⟨(eq k).mp h.1,fun i lt hit => h.2 i lt ((eq i).mpr hit)⟩

private theorem both {w L k} (hw : Width w) (h : Thresholds.Both w L k) : BothThresholds w L k :=
  ⟨least_iff (fun _ => cross_iff hw) h.1,least_iff (fun _ => conn_iff hw) h.2⟩

private theorem classes {w L} (hw : Width w) (two : Thresholds.TwoClasses w L) (cl : Thresholds.Classified w L) :
    TwoParityClasses w L := by
  obtain ⟨x,y,hx,hy,sep,all⟩ := two
  constructor
  · refine ⟨_,_,(graph_spec hx).1,(graph_spec hy).1,?_,?_⟩
    · rw [graph_sign hw hx,graph_sign hw hy]
      exact fun eq => sep ((cl _ _ hx hy).mpr eq)
    · intro g hg
      have mem := (record_spec hg).1
      rcases all _ mem with a|b
      · exact .inl (by simpa [graph_record hg] using (reach_graph hw mem hx).mp a)
      · exact .inr (by simpa [graph_record hg] using (reach_graph hw mem hy).mp b)
  · intro a b ha hb
    have ra := (record_spec ha).1; have rb := (record_spec hb).1
    have h := (reach_graph hw ra rb).symm.trans (cl _ _ ra rb)
    rw [←graph_sign hw ra,←graph_sign hw rb,graph_record ha,graph_record hb] at h
    exact h

/-- Theorem 5.1 on proper assignments to the physical edges. -/
theorem fivefold_edges (k : Nat) (hk : 5≤k) :
    BothThresholds 5 (k-1) 4 ∧ TwoParityClasses 5 (k-1) ∧
    ∀ g, ColoringAt 5 (k-1) g → (signResidue (k-1) g).val%2=k%2 := by
  have hw : Width 5 := .inl rfl
  obtain ⟨bound,two,cl,par⟩ := Thresholds.fivefold k hk
  refine ⟨both hw bound,classes hw two cl,?_⟩
  intro g hg
  have mem := (record_spec hg).1
  have sign := graph_sign hw mem
  rw [graph_record hg] at sign
  rw [sign]
  exact par _ mem

/-- Theorem 5.2 on the physical edges, including k = 2. -/
theorem sixfold_even_edges (k : Nat) (hk : 2≤k) (even : k%2=0) :
    BothThresholds 6 (k-1) 4 ∧ TwoParityClasses 6 (k-1) ∧
    ∀ g, ColoringAt 6 (k-1) g → signResidue (k-1) g=0 ∨ signResidue (k-1) g=2 := by
  have hw : Width 6 := .inr rfl
  obtain ⟨bound,two,cl,par⟩ := Thresholds.sixfold_even k hk even
  refine ⟨both hw bound,classes hw two cl,?_⟩
  intro g hg
  have mem := (record_spec hg).1
  have sign := graph_sign hw mem
  rw [graph_record hg] at sign
  rw [sign]
  exact par _ mem

theorem sixfold_odd_edges (k : Nat) (hk : 3≤k) (odd : k%2=1) :
    BothThresholds 6 (k-1) 0 ∧ EdgeConnected 6 (k-1) 0 ∧ (∃ g, ColoringAt 6 (k-1) g) ∧
    ∀ g, ColoringAt 6 (k-1) g → signResidue (k-1) g=2 := by
  have hw : Width 6 := .inr rfl
  obtain ⟨bound,conn,⟨x,hx⟩,par⟩ := Thresholds.sixfold_odd k hk odd
  refine ⟨both hw bound,(conn_iff hw).mp conn,⟨_,(graph_spec hx).1⟩,?_⟩
  intro g hg
  have mem := (record_spec hg).1
  have sign := graph_sign hw mem
  rw [graph_record hg] at sign
  exact sign.trans (par _ mem)

end Tait.Nanotube.GraphRows
