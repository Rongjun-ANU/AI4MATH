import ParityTunneling.Orbits
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Construct the replacement graph with actual ports at each triangle
corner. It can be used as the input for the next truncation. -/
namespace ParityTunneling.Truncation
open Tait Tait.Truncation

def children (s : V → Bool) (v : V) := if s v then [attach s v 0,attach s v 1,attach s v 2] else [attach s v 0]
def outerPort (s : V → Bool) (v : V) (i : Port) : Port := if s v then 0 else i

inductive Join (G : Graph V) (s : V → Bool) : Point s → Port → Point s → Port → Prop
  | external {v i w j} (e : G.join v i w j) :
      Join G s (attach s v i) (outerPort s v i) (attach s w j) (outerPort s w j)
  | forward (v : V) (h : s v=true) (i : Port) : Join G s (attach s v i) 1 (attach s v (i+1)) 2
  | backward (v : V) (h : s v=true) (i : Port) : Join G s (attach s v (i+1)) 2 (attach s v i) 1

private theorem parent_of_child {s : V → Bool} {v p} (h : p∈children s v) : p.1=v := by
  unfold children at h
  split at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · rcases h with rfl|rfl|rfl <;> exact attach_fst _ _ _
  · subst p; exact attach_fst _ _ _

def glued (G : Graph V) (s : V → Bool) : Graph (Point s) where
  vertices := G.vertices.flatMap (children s)
  nodup := by
    refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
    · intro v _
      by_cases h : s v=true <;> simp [children,attach,h,List.nodup_cons]
    · apply G.nodup.imp
      intro v w ne p hp q hq eq
      subst q
      exact ne ((parent_of_child hp).symm.trans (parent_of_child hq))
  allVertices p := by
    apply List.mem_flatMap.mpr
    refine ⟨p.1,G.allVertices _,?_⟩
    have h := attach_self p
    by_cases active : s p.1=true
    · simp only [children,active,ite_true,List.mem_cons,List.not_mem_nil,or_false]
      rcases (by decide : ∀ i : Port, i=0 ∨ i=1 ∨ i=2) p.2.val with e|e|e
      · exact Or.inl (h.symm.trans (congrArg (attach s p.1) e))
      · exact Or.inr (Or.inl (h.symm.trans (congrArg (attach s p.1) e)))
      · exact Or.inr (Or.inr (h.symm.trans (congrArg (attach s p.1) e)))
    · have zero := p.2.property.resolve_left active
      simpa only [children,if_neg active,List.mem_singleton,zero] using h.symm
  join := Join G s

private def collect (s : V → Bool) (f : Point s → Frame) (v : V) := if s v then
  Cell.triangle (f (attach s v 0)) (f (attach s v 1)) (f (attach s v 2)) else .star (f (attach s v 0))

private theorem collected_outer (s : V → Bool) (f : Point s → Frame) (v : V) (i : Port) :
    (outer (collect s f v)).get i = (colors (f (attach s v i))).get (outerPort s v i) := by
  cases h : s v <;> fin_cases i <;> simp [collect,outer,outerPort,attach,h,Triple.get]

private def collectProper (G : Graph V) (s : V → Bool) (x : Coloring (glued G s)) : Expanded G s := by
  refine ⟨collect s x.val,fun v => ?_,?_⟩
  · cases h : s v with
    | false => simp [collect,h,Fits]
    | true =>
      have e (i : Port) := x.property _ _ _ _ (Join.forward (G:=G) v h i)
      simp only [collect,h,ite_true,Fits]
      exact ⟨e 0,e 1,e 2⟩
  · intro v i w j e
    simp only [collected_outer]
    exact x.property _ _ _ _ (.external e)

private theorem read_collected (s : V → Bool) (f : Point s → Frame) (p : Point s) :
    localFrame (collect s f p.1) p.2.val=f p := by
  obtain ⟨v,i,hi⟩ := p
  by_cases active : s v=true
  · fin_cases i <;> simp [collect,attach,active,localFrame,Triple.get]
  · have hz : i=0 := hi.resolve_left active
    subst i
    simp [collect,attach,active,localFrame]

private theorem frame_external (s : V → Bool) (f : V → Frame) (v : V) (i : Port) :
    (colors (localFrame (insert (s (attach s v i).1) (f (attach s v i).1)) (attach s v i).2.val)).get
      (outerPort s v i) = (colors (f v)).get i := by
  have loc : ∀ (a : Frame) (j : Port), (colors (localFrame (insert true a) j)).a = (colors a).get j := by decide
  by_cases h : s v=true
  · have idx : (attach s v i).2.val=i := by unfold attach; rw [dif_pos h]
    rw [idx,attach_fst,h]
    simpa [outerPort,h,Triple.get] using loc (f v) i
  · simp [attach,outerPort,h,Bool.eq_false_iff.mpr h,Tait.Truncation.insert,localFrame]

private theorem triangle_join : ∀ (f : Frame) (i : Port),
    (colors (localFrame (insert true f) i)).get 1 =
    (colors (localFrame (insert true f) (i+1))).get 2 := by decide

theorem read_corner (G : Graph V) (s : V → Bool) (x : Coloring G) {v} (hv : s v=true) (i : Port) :
    readAt (lift G s x) (attach s v i)=localFrame (Tait.Truncation.insert true (x.val v)) i := by
  have idx : (attach s v i).2.val=i := by unfold attach; rw [dif_pos hv]
  simp only [readAt,lift,attach_fst,idx,hv]

theorem read_star (G : Graph V) (s : V → Bool) (x : Coloring G) {v} (hv : s v=false) (i : Port) :
    readAt (lift G s x) (attach s v i)=x.val v := by
  simp [readAt,lift,attach_fst,hv,Tait.Truncation.insert,localFrame]

def place (G : Graph V) (s : V → Bool) (x : Coloring G) : Coloring (glued G s) := by
  refine ⟨readAt (lift G s x),?_⟩
  intro v i w j edge
  cases edge with
  | external e => exact (frame_external s x.val _ _).trans ((x.property _ _ _ _ e).trans (frame_external s x.val _ _).symm)
  | forward v hv i => simpa only [read_corner G s x hv] using triangle_join (x.val v) i
  | backward v hv i => simpa only [read_corner G s x hv] using (triangle_join (x.val v) i).symm

private theorem collect_place (G : Graph V) (s : V → Bool) (x : Coloring G) :
    collectProper G s (place G s x)=lift G s x := by
  apply Subtype.ext
  funext v
  by_cases h : s v=true
  · change collect s (readAt (lift G s x)) v=Tait.Truncation.insert (s v) (x.val v)
    rw [collect,if_pos h,read_corner G s x h,read_corner G s x h,read_corner G s x h,h]
    rfl
  · simp [collectProper,collect,place,readAt,lift,attach,h,Tait.Truncation.insert,localFrame,Triple.get]

def coloringEquiv (G : Graph V) (s : V → Bool) : Coloring G ≃ Coloring (glued G s) where
  toFun := place G s
  invFun := fun z => contract G s (collectProper G s z)
  left_inv x := by dsimp only; rw [collect_place,contract_lift]
  right_inv z := by
    apply Subtype.ext
    change readAt (lift G s (contract G s (collectProper G s z))) = z.val
    rw [lift_contract]
    exact funext (read_collected s z.val)

private theorem edge_equiv (G : Graph V) (s : V → Bool) (x : Coloring G) (o : Color) (p q : Point s) :
    baseEdge (glued G s) (place G s x).val o p q ↔ expandedEdge G s x.val o p q := by
  constructor
  · rintro ⟨i,j,e,h⟩
    cases e with
    | external e => exact .external e ((frame_external s x.val _ _) ▸ h)
    | forward v hv i =>
      exact .internal v hv (Or.inl ⟨rfl,by simpa [rot,place,read_corner G s x hv,Triple.get] using h⟩)
    | backward v hv i =>
      apply expandedEdge.internal v hv
      right
      refine ⟨rfl,?_⟩
      change (colors (localFrame (Tait.Truncation.insert true (x.val v)) i)).get 1 ≠ o
      rw [triangle_join]
      simpa only [place,read_corner G s x hv] using h
  · intro e
    cases e with
    | external e h => exact ⟨_,_,.external e,(frame_external s x.val _ _).symm ▸ h⟩
    | internal v hv a =>
      rcases a with ⟨rfl,h⟩|⟨rfl,h⟩
      · exact ⟨1,2,.forward v hv _,by simpa [rot,place,read_corner G s x hv,Triple.get] using h⟩
      · refine ⟨2,1,.backward v hv _,?_⟩
        simp only [place,read_corner G s x hv,next,← triangle_join]
        exact h

theorem glued_kempe (G : Graph V) (s : V → Bool) (x y : Coloring G) :
    originalAdjacent (glued G s) (place G s x) (place G s y) ↔ originalAdjacent G x y := by
  have e : baseEdge (glued G s) (place G s x).val = expandedEdge G s x.val :=
    funext (fun o => funext (fun p => funext (fun q => propext (edge_equiv G s x o p q))))
  apply Iff.trans _ (((partial_kempe_isomorphism G s).2.2 x y).2)
  simp only [originalAdjacent,e,truncatedAdjacent,contract_lift]
  rfl
end ParityTunneling.Truncation
