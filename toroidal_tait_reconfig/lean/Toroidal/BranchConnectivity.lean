import Toroidal.FaceCorners

namespace Toroidal.BranchConnectivity
open Dir Rays HoneycombEuler FaceCorners Relation
variable {a b : ℤ} [Fintype (X a b)] (c : Labels a b) (hc : Proper c)

private theorem receives : ∀ s rev f, Function.Bijective f → (∀ d, f d≠d) →
    ∀ k d, port s rev f k d → positive s rev (sign flat (f flat)) := by
  unfold port positive; decide
private theorem emits_all : ∀ s rev f, Function.Bijective f → (∀ d, f d≠d) →
    positive s rev (sign flat (f flat)) → ∀ d, port s rev f (other d (f d)) d := by
  unfold port positive; decide
set_option synthInstance.maxSize 4096 in
private theorem through : ∀ s rev f, Function.Bijective f → (∃ j, f j=j) →
    ∀ k i d, port s (!rev) f k i → f d≠d → d=i ∨ port s rev f k d := by
  unfold port positive; decide

theorem isBranch (s : End c) : branch c (vertex c s) := by
  cases s with | inl u | inr u => exact u.2.1

include hc in
theorem vertex_injective : Function.Injective (vertex c) := by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have e := (complementary _ _ (frame_good c hc y.1) y.2.1).1 y.2.2
    change x.val=y.val at h
    exact (e (h ▸ x.2.2)).elim
  · have e := (complementary _ _ (frame_good c hc x.1) x.2.1).1 x.2.2
    change x.val=y.val at h
    exact (e (h.symm ▸ y.2.2)).elim
  · exact congrArg Sum.inr (Subtype.ext h)

/-- A directed monochromatic path from a branch meets another branch only at
its actual matched endpoint. -/
theorem end_of_path (s : End c) (k) {w} (bw : branch c w)
    (q : ReflTransGen (RayStep c (side s) k) (vertex c s) w) :
    w=vertex c s ∨ w=vertex c (cross c hc k s) := by
  rcases q.cases_tail with eq|⟨v,_,edge⟩
  · exact Or.inl eq
  obtain ⟨d,portAt,rfl⟩ := edge
  have pin := (other_end c _ _ _ _).2 portAt
  have terminal := receives _ _ _ (frame_good c hc _) bw _ _ pin
  right
  cases s with
  | inl s =>
    let w : BranchOn c true := ⟨_,bw,terminal⟩
    exact (congrArg Subtype.val ((opposite_iff c hc k s w).2 q)).symm
  | inr s =>
    let w : BranchOn c false := ⟨_,bw,terminal⟩
    have eq := (opposite_iff c hc k w s).2 (reverse_path c true k q)
    exact congrArg Subtype.val ((opposite c hc k).eq_symm_apply.mpr eq)

private def Covered (P : End c → Prop) (u : Vertex (X a b)) :=
  ∃ s k, P s ∧ ReflTransGen (RayStep c (side s) k) (vertex c s) u

private theorem reached (P : End c → Prop) (stable : ∀ s k, P s → P (cross c hc k s))
    (u) (bu : branch c u) (hu : Covered c P u) : ∃ t, P t ∧ vertex c t=u := by
  obtain ⟨s,k,hs,q⟩ := hu
  rcases end_of_path c hc s k bu q with e|e
  · exact ⟨s,hs,e.symm⟩
  · exact ⟨_,stable s k hs,e.symm⟩

private theorem forward (P : End c → Prop) (stable : ∀ s k, P s → P (cross c hc k s))
    (u d) (hu : Covered c P u) (hd : frameAt c u d≠d) : Covered c P (neighbor u d) := by
  by_cases bu : branch c u
  · obtain ⟨s,hs,rfl⟩ := reached c hc P stable u bu hu
    let k := other d (frameAt c (vertex c s) d)
    have p : port (vertex c s).1 (side s) (frameAt c (vertex c s)) k d := by
      cases s with
      | inl s => exact emits_all _ _ _ (frame_good c hc _) s.2.1 s.2.2 d
      | inr s => exact emits_all _ _ _ (frame_good c hc _) s.2.1 s.2.2 d
    exact ⟨s,k,hs,.single ⟨d,p,rfl⟩⟩
  · obtain ⟨s,k,hs,q⟩ := hu
    rcases q.cases_tail with e|⟨v,prev,edge⟩
    · exact (bu (e ▸ isBranch c s)).elim
    obtain ⟨i,p,rfl⟩ := edge
    have fixed : ∃ j, frameAt c (neighbor v i) j=j := by simpa [branch] using bu
    rcases through _ _ _ (frame_good c hc _) fixed k i d ((other_end c v _ _ _).2 p) hd with rfl|pout
    · exact ⟨s,k,hs,(back v _).symm ▸ prev⟩
    · exact ⟨s,k,hs,q.tail ⟨d,pout,rfl⟩⟩

/-- Suppressing the actual through vertices preserves connectivity. Any predicate
closed under crossing the three ray matchings takes the same truth value everywhere. -/
theorem connected (cop : IsCoprime a b) (P : End c → Prop)
    (stable : ∀ s k, P s → P (cross c hc k s)) (s t : End c) (hs : P s) : P t := by
  have zero : project a b (offset flat)=0 := map_zero _
  have seed : Covered c P (vertex c s) := ⟨s,flat,hs,.refl⟩
  have single (u w) (e : ActiveEdge c u w) (hu : Covered c P u) : Covered c P w := by
    obtain ⟨x,i,h,e|e⟩ := e
    · obtain ⟨rfl,rfl⟩ := e; exact forward c hc P stable _ _ hu h
    · obtain ⟨rfl,rfl⟩ := e
      have hb : frameAt c (true,x+project a b (offset i)) i≠i := by simpa [frameAt,atB] using h
      simpa [neighbor] using forward c hc P stable _ i hu hb
  have atFlat (u : End c) : c (vertex c u).2 flat≠flat := by
    have e := isBranch c u flat
    cases h : vertex c u with
    | mk side x => cases side <;> simpa [h,frameAt,atB,zero] using e
  have both (u : End c) : Covered c P (vertex c u) ↔ Covered c P (false,(vertex c u).2) := by
    have act := atFlat u
    cases hu : vertex c u with
    | mk sd x =>
      rw [hu] at act
      cases sd
      · rfl
      · constructor
        · intro h; exact single _ _ ⟨x,flat,act,Or.inr ⟨rfl,by simp [zero]⟩⟩ h
        · intro h; exact single _ _ ⟨x,flat,act,Or.inl ⟨rfl,by simp [zero]⟩⟩ h
  have path := Support.connected cop c hc _ _ flat flat (atFlat s) (atFlat t)
  have travel {u w} (q : ReflTransGen (ActiveEdge c) u w) : Covered c P u → Covered c P w := by
    induction q with
    | refl => exact id
    | tail _ e ih => exact fun h => single _ _ e (ih h)
  obtain ⟨z,hz,eq⟩ := reached c hc P stable _ (isBranch c t) ((both t).2 (travel path ((both s).1 seed)))
  exact (vertex_injective c hc eq) ▸ hz

end Toroidal.BranchConnectivity
