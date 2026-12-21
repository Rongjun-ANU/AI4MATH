import ParityTunneling.SecondarySeeds
import ParityTunneling.ProtectedQuotient

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Realize the two Atlas rotations of Remark 3.4 as cubic port graphs. Every
named coloring is a relabeling of a normalized seed row. -/
namespace ParityTunneling.SecondaryGraph
open Tait Tait.Truncation ProtectedIterates SecondarySeeds
open Tait.Finite (ports frames)
abbrev V (b : Bool) := Fin (rotation b).size
abbrev Row := Tait.Finite.Coloring
abbrev Valid (b : Bool) (r : Row) := Tait.Finite.Coverage.valid (rotation b) r=true
def G (b : Bool) : Graph (V b) where
  vertices := List.finRange _
  nodup := List.nodup_finRange _
  allVertices := List.mem_finRange
  join v i w j := ((rotation b)[v.val]!).get i=w.val ∧ ((rotation b)[w.val]!).get j=v.val
def stage (b : Bool) : Stage := ⟨V b,G b,fun v => !(frozen b).contains v.val⟩
abbrev A (b : Bool) (m : Nat) := iterate (stage b) m
private theorem positive_size (b : Bool) : 0<(rotation b).size := by cases b <;> decide
private theorem endpoint (b : Bool) : ∀ (v : V b) (i : Port),
    ((rotation b)[v.val]!).get i < (rotation b).size := by cases b <;> native_decide
private theorem port_mem (i : Port) : i∈ports := (by decide : ∀ i : Port, i∈ports) i
theorem frame_mem (s : Frame) : s∈frames := (by decide : ∀ s : Frame, s∈frames) s
private theorem agree_rename (s u v : Frame) (i j : Port) :
    (colors u).get i=(colors v).get j →
      (colors (permute s u)).get i=(colors (permute s v)).get j :=
  (by decide : ∀ (s u v : Frame) (i j : Port), (colors u).get i=(colors v).get j →
    (colors (permute s u)).get i=(colors (permute s v)).get j) s u v i j

def base (b : Bool) (r : Row) (valid : Valid b r) (s : Frame) : Coloring (G b) := by
  refine ⟨fun v => permute s r[v.val]!,?_⟩
  rintro v i w j ⟨edge,back⟩
  have all := (Bool.and_eq_true_iff.mp valid).2
  have item := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all v.val
    (List.mem_range.mpr v.isLt)) i (port_mem i)) j (port_mem j)
  change ((((rotation b)[((rotation b)[v.val]!).get i]!).get j != v.val) ||
    ((colors r[v.val]!).get i == (colors r[((rotation b)[v.val]!).get i]!).get j))=true at item
  rw [edge,back] at item
  exact agree_rename _ _ _ _ _ (eq_of_beq (by simpa only [bne_self_eq_false,Bool.false_or] using item))
def root (b : Bool) : V b := ⟨0,positive_size b⟩
def normal (b : Bool) (x : Coloring (G b)) : Row :=
  Array.ofFn (fun v : V b => permute (Tait.Finite.inverseFrame (x.val (root b))) (x.val v))
private theorem normal_at (b : Bool) (x : Coloring (G b)) (v : V b) :
    (normal b x)[v.val]! = permute (Tait.Finite.inverseFrame (x.val (root b))) (x.val v) := by
  simp [normal,v.isLt]
theorem normal_valid (b : Bool) (x : Coloring (G b)) : Valid b (normal b x) := by
  have hz : (normal b x)[0]?=some 0 := by
    have h := ((Tait.Finite.normalized_unique (x.val (root b)) _).mpr rfl)
    simpa [normal,positive_size b,root] using congrArg some h
  simp only [Valid,Tait.Finite.Coverage.valid,normal,Array.size_ofFn,beq_self_eq_true] at *
  refine Bool.and_eq_true_iff.mpr ⟨by simpa [normal] using hz,?_⟩
  apply List.all_eq_true.mpr; intro v hv
  apply List.all_eq_true.mpr; intro i _
  apply List.all_eq_true.mpr; intro j _
  let u : V b := ⟨v,List.mem_range.mp hv⟩
  let w : V b := ⟨((rotation b)[v]!).get i,endpoint b u i⟩
  by_cases back : ((rotation b)[w.val]!).get j=v
  · have eq := agree_rename (Tait.Finite.inverseFrame (x.val (root b))) _ _ i j
      (x.property u i w j ⟨rfl,back⟩)
    change (((rotation b)[w.val]!).get j != v || _)=true
    simp only [back,bne_self_eq_false,Bool.false_or,beq_iff_eq]
    change (colors (normal b x)[u.val]!).get i=(colors (normal b x)[w.val]!).get j
    simpa only [normal_at] using eq
  · change (((rotation b)[w.val]!).get j != v || _)=true
    exact Bool.or_eq_true_iff.mpr (Or.inl (bne_iff_ne.mpr back))
theorem member (b : Bool) {r : Row} (valid : Valid b r) : r∈part b (label b r) := by
  have h := List.all_eq_true.mp (components_checked b).2 r ((coverage b r).mpr valid)
  exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1
theorem valid_member {b : Bool} {i : Idx b} {r : Row} (hr : r∈part b i) :
    Valid b r ∧ label b r=i := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ((components_checked b).1 i).2 r hr)
  exact ⟨h.1,(of_decide_eq_true h.2).1⟩
def lift (b : Bool) (m : Nat) (r : Row) (h : Valid b r) (s : Frame) : Coloring (A b m).graph :=
  coloring (stage b) m (base b r h s)
def mark (b : Bool) (m : Nat) (x : Coloring (A b m).graph) : Idx b :=
  label b (normal b ((coloring (stage b) m).symm x))
theorem represented (b : Bool) (m : Nat) (x : Coloring (A b m).graph) :
    ∃ r∈part b (mark b m x), ∃ (h : Valid b r) (s : Frame), lift b m r h s=x := by
  let y := (coloring (stage b) m).symm x
  let r := normal b y
  have h := normal_valid b y
  obtain ⟨s,inv⟩ := (by decide : ∀ t : Frame, ∃ s : Frame, ∀ f : Frame,
    permute s (permute (Tait.Finite.inverseFrame t) f)=f) (y.val (root b))
  refine ⟨r,member b h,h,s,?_⟩
  have eq : base b r h s=y := Subtype.ext (funext (fun v =>
    (congrArg (permute s) (normal_at b y v)).trans (inv _)))
  exact (congrArg (coloring (stage b) m) eq).trans ((coloring (stage b) m).apply_symm_apply x)

def namedNormal (b : Bool) (r : Row) (s : Frame) : Row := Array.ofFn fun v : V b =>
  permute (Tait.Finite.inverseFrame (permute s r[0]!)) (permute s r[v.val]!)
def parity (b : Bool) (r : Row) (s : Frame) : Nat :=
  ((List.finRange (rotation b).size).map fun v => (positive (permute s r[v.val]!)).toNat).sum%4
private theorem row_data (b : Bool) : ∀ i : Idx b, (part b i).all (fun r => frames.all (fun s =>
    decide (label b (namedNormal b r s)=i ∧ parity b r s=side i)))=true := by cases b <;> native_decide
theorem mark_lift (b : Bool) (m : Nat) {i : Idx b} {r : Row} (hr : r∈part b i) (s : Frame) :
    mark b m (lift b m r (valid_member hr).1 s)=i := by
  apply (congrArg (fun z => label b (normal b z))
    ((coloring (stage b) m).symm_apply_apply (base b r (valid_member hr).1 s))).trans
  change label b (namedNormal b r s)=i
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (row_data b i) r hr) s (frame_mem _))).1
theorem parity_iff (b : Bool) (m : Nat) (x y : Coloring (A b m).graph) :
    positiveCount (A b m) x%4=positiveCount (A b m) y%4 ↔ side (mark b m x)=side (mark b m y) := by
  obtain ⟨r,hr,h,s,rx⟩ := represented b m x
  obtain ⟨t,ht,j,u,ty⟩ := represented b m y
  have pr := (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (row_data b _) r hr) s (frame_mem _))).2
  have pt := (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (row_data b _) t ht) u (frame_mem _))).2
  rw [← pr,← pt,← rx,← ty]
  exact ProtectedIterates.parity_partitions (stage b) m (base b r h s) (base b t j u)
theorem order (b : Bool) (m : Nat) : (A b m).graph.vertices.length=8+expanding b*3^m := by
  rw [ProtectedIterates.vertex_count]
  have h : weight (stage b) false (fun _ => 1)=8 ∧ weight (stage b) true (fun _ => 1)=expanding b := by
    cases b <;> native_decide
  rw [h.1,h.2,Nat.mul_comm]
end ParityTunneling.SecondaryGraph
