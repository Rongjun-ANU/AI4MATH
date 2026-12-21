/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Carrier
import JFlat.TripleDots

/-! Realize a supported word as a single body on the fixed planar
drawing. Derive its records and the degree of every extension. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Rays Radial Roots Ordinary

namespace Supported
variable {w : Web} {b : Bool} {e : Expression} (P : Supported w b e) (V : View w)
  (u : Index e)

theorem rim_ok : Bordered (P.atlas u) := marked_border P.marked (P.paths _ u.property) _

def exhibit : Body V := (P.alignment u).body V (P.rim_ok u) u.val.dots

theorem traced : (P.exhibit V u).Traced := (P.alignment u).body_traced V _ _

theorem mark_count : (P.exhibit V u).marks.length = u.val.dots.sum :=
  (P.alignment u).all_marks V (P.rim_ok u) ((P.atlas u).marks_length (P.grading u).2)

theorem records_eq (i : Nat) : (P.exhibit V u).entries i = P.summand false u i := by
  unfold Body.entries summand
  split
  · exact (P.alignment u).body_over V (P.rim_ok u) _ _
  · rfl

theorem exhibit_degree : (P.exhibit V u).degree = u.val.deg :=
  graded (P.alignment u).incidence _

theorem homogeneous : (P.exhibit V u).Graded := by
  intro k hk a ha
  have hc : (enumerate w)[k]! ∈ (enumerate w).toList := by
    rw [getElem!_pos (enumerate w) k hk]
    exact Array.getElem_mem_toList hk
  rw [P.records_eq V u,summand,dite_eq_left hk,Aligned.cellsOf_eq] at ha
  change a ∈ P.tableOf u k at ha
  have hp := P.paths _ u.property
  rw [P.table_entry u hk,(Cells.cell_formula P.marked hp hc).2,
    ← ((all_supports P.marked hp).2.2 _ hc).1] at ha
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp P.valid).2 _ u.property
  rw [P.exhibit_degree]
  exact Term.word (Bool.and_eq_true_iff.mp good).2 ((Exhaust.all_eight P.marked).sound _ hc) ha

end Supported
end
end JFlat.Disk.Spherical.Fixed

/-! Reflect an arbitrary second incoming presentation into the region
above the first. Two compact carriers meet only on the common diagram.
Their regular parts meet along its open edges. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Set Topology Rays Radial Roots
namespace Stack
variable {w : Web} {V : View w} (D E : Body V)

def turn : XYZ ≃ₜ XYZ where
  toFun p := PL.atLevel (PL.xy p) (D.height + 1 + (E.height + 1) - PL.up p)
  invFun p := PL.atLevel (PL.xy p) (D.height + 1 + (E.height + 1) - PL.up p)
  left_inv := by intro p; simp [PL.xy,PL.up,PL.atLevel]
  right_inv := by intro p; simp [PL.xy,PL.up,PL.atLevel]
  continuous_toFun := by unfold PL.atLevel PL.xy PL.up; fun_prop
  continuous_invFun := by unfold PL.atLevel PL.xy PL.up; fun_prop

theorem at_lid (u : PL.Plane) : turn D E (E.lid u) = D.lid u := by
  simp [turn,Body.lid,PL.xy,PL.atLevel,PL.up]

def whole := D.support ∪ turn D E '' E.support
def upper := turn D E '' E.regular
def smooth := D.regular ∪ upper D E

theorem flat : PL.Polyhedral (whole D E) := by
  have same : (turn D E : XYZ → XYZ) = PL.axis (D.height + 1 + (E.height + 1)) (-1) := by
    funext p
    simp [turn,PL.axis,sub_eq_add_neg]
  rw [whole,same]
  exact .join D.polyhedral (E.polyhedral.axis_image _ _)

theorem compact : IsCompact (whole D E) :=
  D.compact.union (E.compact.image (turn D E).continuous)

theorem contact {x y : XYZ} (hx : x ∈ D.support) (hy : y ∈ E.support)
    (eq : turn D E y = x) : ∃ u ∈ V.diagram, x = D.lid u ∧ y = E.lid u := by
  have sum : D.height + 1 + (E.height + 1) - PL.up y = PL.up x := congrArg PL.up eq
  have l := (D.limits x hx).2
  have r := (E.limits y hy).2
  have a : x = D.lid (PL.xy x) := by
    unfold Body.lid
    rw [show D.height + 1 = PL.up x by linarith]
    rfl
  have b : y = E.lid (PL.xy x) := by
    apply (turn D E).injective
    rw [at_lid,eq,a.symm]
  exact ⟨_,(D.product (PL.xy x) _ (by linarith) le_rfl).mp (a ▸ hx : D.lid (PL.xy x) ∈ D.support),
    a,b⟩

theorem surface_intersection {x : XYZ} :
    x ∈ D.support ∩ turn D E '' E.support ↔ ∃ u ∈ V.diagram, x = D.lid u := by
  constructor
  · rintro ⟨hx,y,hy,t⟩
    obtain ⟨u,k,q,_⟩ := contact D E hx hy t
    exact ⟨u,k,q⟩
  · rintro ⟨u,h,rfl⟩
    exact ⟨(D.product u _ (by linarith) le_rfl).mpr h,
      E.lid u,(E.product u _ (by linarith) le_rfl).mpr h,at_lid D E u⟩

variable (a : D.Traced) (b : E.Traced)

include a b in
theorem cover : Cover D.regular (upper D E) (smooth D E) := by
  refine ⟨rfl,?_,?_⟩
  · rintro x ⟨hx,k⟩
    rcases hx with m|⟨y,hy,e⟩
    · exact m
    have s := closure_minimal D.subset D.compact.isClosed k
    obtain ⟨u,_,v,t⟩ := contact D E s (E.subset hy) e
    exact v.symm ▸ (a.top u).mpr ((b.top u).mp (t ▸ hy))
  · rintro x ⟨hx,k⟩
    rcases hx with m|m
    · have q : upper D E ⊆ turn D E '' E.support := image_mono E.subset
      obtain ⟨y,hy,e⟩ := closure_minimal q (E.compact.image (turn D E).continuous).isClosed k
      obtain ⟨u,_,v,t⟩ := contact D E (D.subset m) hy e
      exact ⟨_,t.symm ▸ (b.top u).mpr ((a.top u).mp (v ▸ m)),e⟩
    · exact m

def reflectParts : Components E.regular ≃ Components (upper D E) :=
  transfer (turn D E).isEmbedding rfl

theorem reflect_at {y : XYZ} (hy : y ∈ E.regular) {x : XYZ}
    (hx : x ∈ upper D E) (e : turn D E y = x) : reflectParts D E (atom hy) = atom hx := by
  subst x
  exact transfer_at (turn D E).isEmbedding rfl hy hx

abbrev PaintAll := Components (smooth D E) → Nat

def first (F : PaintAll D E) := F ∘ push (show D.regular ⊆ smooth D E from subset_union_left)
def second (F : PaintAll D E) := (F ∘ push
    (show upper D E ⊆ smooth D E from subset_union_right)) ∘ reflectParts D E

include a b in
theorem ext {F G : PaintAll D E} (l : first D E F = first D E G)
    (r : second D E F = second D E G) : F = G := by
  apply (cover D E a b).same l
  funext i
  obtain ⟨x,rfl⟩ := (reflectParts D E).surjective i
  exact congrFun r x

include a b in
theorem paste {c : Paint} (f : D.Color c) (g : E.Color c) :
    ∃ F : PaintAll D E, first D E F = f.val ∧ second D E F = g.val := by
  let _ := D.finite
  let _ : Finite (Components E.regular) := E.finite
  let _ : Finite (Components (upper D E)) := Finite.of_surjective _ (reflectParts D E).surjective
  let r := g.val ∘ (reflectParts D E).symm
  have m (x : XYZ) (hx : x ∈ D.regular) (k : x ∈ upper D E) : f.val (atom hx) = r (atom k) := by
    obtain ⟨y,hy,e⟩ := show x ∈ turn D E '' E.regular from k
    obtain ⟨u,_,t,v⟩ := contact D E (D.subset hx) (E.subset hy) e
    have h := reflect_at D E hy k e
    simp only [r,Function.comp_apply,← h,Equiv.symm_apply_apply]
    clear h k e
    subst x
    subst y
    obtain ⟨i,hi,hu⟩ := (a.top u).mp hx
    exact (a.agrees f i hi _ hu hx).trans (b.agrees g i hi _ hu hy).symm
  obtain ⟨F,⟨l,h⟩,_⟩ := (cover D E a b).paste f.val r m
  refine ⟨F,l,?_⟩
  change (F ∘ push (cover D E a b).inr) ∘ reflectParts D E = _
  rw [h]
  funext i
  exact congrArg g.val ((reflectParts D E).symm_apply_apply i)

end Stack
end
end JFlat.Disk.Spherical.Fixed.Ordinary

/-! Bijection between seam-compatible colorings of a stack and pairs
of incoming colorings with a common boundary label. There is no
uniqueness assumption for either incoming coloring. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Stack
noncomputable section
open Set Rays Roots
variable {w : Web} {V : View w} (D E : Body V)
variable (a : D.Traced) (b : E.Traced) (ok : Exhaust.Exact w (enumerate w).toList)
abbrev Label (w : Web) := {c // c ∈ (enumerate w).toList}

def valid (D : Body V) (f : Components D.regular → Nat) :=
  ∃ c : Label w, D.legal c.val f

abbrev Color := {F : PaintAll D E // valid D (first D E F) ∧ valid E (second D E F)}
abbrev Pairing := Σ c : Label w, D.Color c.val × E.Color c.val

theorem same_trace (F : PaintAll D E) (u : PL.Plane)
    (h : D.lid u ∈ D.regular) (k : E.lid u ∈ E.regular) :
    first D E F (atom h) = second D E F (atom k) := by
  have v : D.lid u ∈ upper D E := ⟨_,k,at_lid D E u⟩
  rw [second,Function.comp_apply,reflect_at D E k v (at_lid D E u)]
  simp only [first,Function.comp_apply,push_atom]

include a b ok in
theorem same_label (F : PaintAll D E) {c d : Label w} (h : D.legal c.val (first D E F))
    (k : E.legal d.val (second D E F)) : c = d := by
  apply Subtype.ext
  apply List.inj_on_of_nodup_map ok.distinct c.property d.property
  apply List.map_congr_left
  intro i hi
  obtain ⟨u,hu⟩ := a.nonempty i hi
  have l := (a.top u).mpr ⟨i,hi,hu⟩
  have r := (b.top u).mpr ⟨i,hi,hu⟩
  exact ((a.agrees ⟨_,h⟩ i hi u hu l).symm.trans
    (same_trace D E F u l r)).trans (b.agrees ⟨_,k⟩ i hi u hu r)

include a b ok in
theorem restriction (F : Color D E) :
    ∃ c : Label w, D.legal c.val (first D E F.val) ∧ E.legal c.val (second D E F.val) := by
  obtain ⟨⟨c,h⟩,⟨d,k⟩⟩ := F.property
  have e := same_label D E a b ok _ (c:=c) (d:=d) h k
  exact ⟨c,h,e.symm ▸ k⟩

def combine (a : D.Traced) (b : E.Traced) (p : Pairing D E) : Color D E :=
  let k := paste D E a b p.2.1 p.2.2
  ⟨k.choose,⟨p.1,k.choose_spec.1.symm ▸ p.2.1.property⟩,
    ⟨p.1,k.choose_spec.2.symm ▸ p.2.2.property⟩⟩

theorem combined (p : Pairing D E) :
    first D E (combine D E a b p).val = p.2.1.val ∧
    second D E (combine D E a b p).val = p.2.2.val :=
  (paste D E a b p.2.1 p.2.2).choose_spec

def splitPair (a : D.Traced) (b : E.Traced) (ok : Exhaust.Exact w (enumerate w).toList)
    (F : Color D E) : Pairing D E :=
  let k := restriction D E a b ok F
  ⟨k.choose,⟨_,k.choose_spec.1⟩,⟨_,k.choose_spec.2⟩⟩

include a b ok in
theorem pair_unique {F : Color D E} {p q : Pairing D E}
    (lp : first D E F.val = p.2.1.val) (rp : second D E F.val = p.2.2.val)
    (lq : first D E F.val = q.2.1.val) (rq : second D E F.val = q.2.2.val) : p = q := by
  have k := same_label D E a b ok F.val (c:=p.1) (d:=q.1)
    (lp.symm ▸ p.2.1.property) (rq.symm ▸ q.2.2.property)
  obtain ⟨c,f,g⟩ := p
  obtain ⟨d,x,y⟩ := q
  change c = d at k
  subst d
  have l : f = x := Subtype.ext (lp.symm.trans lq)
  have r : g = y := Subtype.ext (rp.symm.trans rq)
  rw [l,r]

def cutEquiv (a : D.Traced) (b : E.Traced) (ok : Exhaust.Exact w (enumerate w).toList) :
    Pairing D E ≃ Color D E where
  toFun := combine D E a b
  invFun := splitPair D E a b ok
  left_inv p := pair_unique D E a b ok (F:=combine D E a b p) rfl rfl
    (combined D E a b p).1 (combined D E a b p).2
  right_inv F := Subtype.ext (ext D E a b (combined D E a b (splitPair D E a b ok F)).1
    (combined D E a b (splitPair D E a b ok F)).2)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Stack

/-! Enumerate each global coloring once, even if its recorded term
coincides with that of another coloring. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Stack
noncomputable section
open Set Rays Roots
variable {w : Web} {V : View w} (D E : Body V)
variable (a : D.Traced) (b : E.Traced) (ok : Exhaust.Exact w (enumerate w).toList)

def choices (c : Label w) := List.ofFn (D.labels c.val c.property).2

theorem every (c : Label w) (F : D.Color c.val) : F ∈ choices D c :=
  List.mem_ofFn.mpr ((D.labels c.val c.property).2.surjective F)

theorem single (c : Label w) : (choices D c).Nodup :=
  List.nodup_ofFn.mpr (D.labels c.val c.property).2.injective

def pairsAt (c : Label w) : List (Pairing D E) :=
  ((choices D c) ×ˢ (choices E c)).map (Sigma.mk c)

def pairs : List (Pairing D E) := (enumerate w).toList.attach.flatMap (pairsAt D E)

theorem all_pairs (p : Pairing D E) : p ∈ pairs D E := by
  obtain ⟨c,f,g⟩ := p
  exact List.mem_flatMap.mpr ⟨c,List.mem_attach _ _,List.mem_map.mpr
    ⟨(f,g),List.mem_product.mpr ⟨every D c f,every E c g⟩,rfl⟩⟩

include ok in
theorem unique_pairs : (pairs D E).Nodup := by
  have n := (List.Nodup.of_map _ ok.distinct).attach
  apply List.nodup_flatMap.mpr
  refine ⟨fun c _ => List.Nodup.map ?_ ((single D c).product (single E c)),?_⟩
  · intro x y e
    cases e
    rfl
  · apply n.pairwise_of_forall_ne
    intro c _ d _ diff
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,_,k⟩ := List.mem_map.mp hq
    exact diff (congrArg Sigma.fst k.symm)

def allColors (a : D.Traced) (b : E.Traced) (ok : Exhaust.Exact w (enumerate w).toList) :=
  (pairs D E).map (cutEquiv D E a b ok)

theorem occurs (F : Color D E) : F ∈ allColors D E a b ok :=
  List.mem_map.mpr ⟨_,all_pairs D E _,(cutEquiv D E a b ok).apply_symm_apply F⟩

theorem once : (allColors D E a b ok).Nodup :=
  (unique_pairs D E ok).map (cutEquiv D E a b ok).injective

def both (p : Pairing D E) := (D.term p.2.1).attach (E.term p.2.2)

def atPaint (c : Paint) : List Term := by
  classical
  exact if k : c ∈ (enumerate w).toList then D.over c k else []

theorem paint_eq {i : Nat} (hi : i < (enumerate w).size) :
    D.entries i = atPaint D (enumerate w)[i]! := by
  have h : (enumerate w)[i]! ∈ (enumerate w).toList := by
    rw [getElem!_pos (enumerate w) i hi]
    exact Array.getElem_mem_toList hi
  rw [Body.entries,dite_eq_left hi,atPaint,dite_eq_left h]

def perPaint (c : Paint) := (atPaint D c).flatMap fun t => (atPaint E c).map t.attach

theorem choices_eq (c : Label w) :
    atPaint D c.val = (choices D c).map D.term := by
  rw [atPaint,dite_eq_left c.property,choices,List.map_ofFn]
  rfl

theorem perPaint_eq (c : Label w) :
    (pairsAt D E c).map (both D E) = perPaint D E c.val := by
  rw [perPaint,choices_eq D c,choices_eq E c,List.flatMap_map]
  change (((choices D c).flatMap fun f => (choices E c).map (Prod.mk f)).map
    (fun p => (⟨c,p⟩ : Pairing D E))).map (both D E) = _
  simp only [List.map_map,List.map_flatMap]
  rfl

theorem records : (pairs D E).map (both D E) =
    Roots.cut (enumerate w).size D.entries E.entries := by
  have e := congrArg (List.flatMap (perPaint D E)) (enumerate_indices (enumerate w))
  rw [List.flatMap_map] at e
  rw [pairs,List.map_flatMap]
  have q : (enumerate w).toList.attach.flatMap (fun c => (pairsAt D E c).map (both D E)) =
      (enumerate w).toList.flatMap (perPaint D E) := by
    have l : (enumerate w).toList.attach.map Subtype.val = (enumerate w).toList := by simp
    have v := congrArg (List.flatMap (perPaint D E)) l
    rw [List.flatMap_map] at v
    exact (List.flatMap_congr (fun c _ => perPaint_eq D E c)).trans v
  rw [q,← e,Roots.cut]
  apply List.flatMap_congr
  intro i hi
  rw [paint_eq D (List.mem_range.mp hi),paint_eq E (List.mem_range.mp hi)]
  rfl

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Stack

/-! The recorded Euler counts subtract the common two-color boundary.
Every dot is an actual point of the joined regular set. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Stack
noncomputable section
open Set Topology Rays Radial Roots
variable {w : Web} {V : View w} (D E : Body V)
variable (a : D.Traced) (b : E.Traced) (ok : Exhaust.Exact w (enumerate w).toList)
  (dbl : (w.flatMap labels).Perm (edges w ++ edges w))

def leftSite (x : ↥D.regular) : ↥(smooth D E) := ⟨x.val,Or.inl x.property⟩
def rightSite (x : ↥E.regular) : ↥(smooth D E) :=
  ⟨turn D E x.val,Or.inr ⟨_,x.property,rfl⟩⟩

def sites := D.marks.map (leftSite D E) ++ E.marks.map (rightSite D E)

theorem sites_distinct : (sites D E).Nodup := by
  refine List.nodup_append'.mpr ⟨D.distinct.map ?_,E.distinct.map ?_,?_⟩
  · exact fun _ _ k => Subtype.ext (congrArg (fun z : ↥(smooth D E) => z.val) k)
  · exact fun _ _ k => Subtype.ext ((turn D E).injective (congrArg Subtype.val k))
  · apply List.disjoint_left.mpr
    intro p l r
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp l
    obtain ⟨y,_,e⟩ := List.mem_map.mp r
    obtain ⟨u,_,t,_⟩ := contact D E (D.subset x.property) (E.subset y.property)
      (congrArg Subtype.val e)
    exact (D.interior _ hx).ne (congrArg PL.up t)

def counts (a : D.Traced) (b : E.Traced) (ok : Exhaust.Exact w (enumerate w).toList)
    (F : Color D E) (k : Nat) :=
  let p := splitPair D E a b ok F
  D.count _ p.2.1 k + E.count _ p.2.2 k - webEuler w (hue p.1.val) k

def cellTerm (a : D.Traced) (b : E.Traced) (ok : Exhaust.Exact w (enumerate w).toList)
    (F : Color D E) : Term :=
  ⟨counts D E a b ok F 0,counts D E a b ok F 1,counts D E a b ok F 2,
    D.groups (first D E F.val) ++ E.groups (second D E F.val)⟩

theorem sites_read (F : Color D E) :
    (sites D E).map (fun x => F.val (atom x.property)) =
      (cellTerm D E a b ok F).dots.flatMap fun t => List.replicate t.2 t.1 := by
  have l : (fun x : ↥(smooth D E) => F.val (atom x.property)) ∘ leftSite D E =
      fun x => first D E F.val (atom x.property) := by
    funext x
    simp only [first,Function.comp_apply,push_atom]
    rfl
  have r : (fun x : ↥(smooth D E) => F.val (atom x.property)) ∘ rightSite D E =
      fun x => second D E F.val (atom x.property) := by
    funext x
    have y : turn D E x.val ∈ upper D E := ⟨_,x.property,rfl⟩
    simp only [second,Function.comp_apply,reflect_at D E x.property y rfl,push_atom]
    rfl
  rw [sites,List.map_append,List.map_map,List.map_map,l,r,D.grouped,E.grouped,cellTerm]
  exact (List.flatMap_append).symm

include dbl in
theorem term_eq (F : Color D E) :
    cellTerm D E a b ok F = both D E (splitPair D E a b ok F) := by
  let p := splitPair D E a b ok F
  have t := ok.sound _ p.1.property
  have z (k : Nat) (h : k < 3) : webEuler w (hue (splitPair D E a b ok F).1.val) k = 0 :=
    web_zero dbl t h
  simp only [cellTerm,counts,z 0 (by decide),z 1 (by decide),z 2 (by decide),sub_zero]
  rfl

def observed (a : D.Traced) (b : E.Traced) (ok : Exhaust.Exact w (enumerate w).toList) :=
  (allColors D E a b ok).map (cellTerm D E a b ok)

include dbl in
theorem observed_eq :
    observed D E a b ok = Roots.cut (enumerate w).size D.entries E.entries := by
  rw [observed,allColors,List.map_map,← records D E]
  apply List.map_congr_left
  intro p _
  rw [Function.comp_apply,term_eq D E a b ok dbl]
  exact congrArg (both D E) ((cutEquiv D E a b ok).symm_apply_apply p)

theorem graded (g : D.Graded) (h : E.Graded) {v : Term}
    (k : v ∈ Roots.cut (enumerate w).size D.entries E.entries) :
    v.weight = D.degree + E.degree := by
  obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp k
  obtain ⟨x,hx,s⟩ := List.mem_flatMap.mp t
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp s
  rw [Term.add_weight,g i (List.mem_range.mp hi) x hx,h i (List.mem_range.mp hi) y hy]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Stack

/-! Insert three new interior marks on a regular vertical interval of
the product collar. Connectedness identifies the component throughout
the interval. The chosen heights avoid all the previous mark heights. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Rays Radial Roots
variable {w : Web} {V : View w}

namespace Ordinary.Body

structure Track (D : Body V) where
  u : PL.Plane
  regular : ∀ t : ℝ, 0 < t → t ≤ 1 → PL.atLevel u (D.height + t) ∈ D.regular

theorem fresh_height (D : Body V) (l : List ↥D.regular) :
    ∃ n : Nat, D.height + intervalSlot n ∉ l.map (fun x => PL.up x.val) := by
  have h : Function.Injective (fun n => D.height + intervalSlot n) :=
    fun _ _ e => different (add_left_cancel e)
  obtain ⟨_,⟨n,rfl⟩,k⟩ := (Set.infinite_range_of_injective h).exists_notMem_finite
    (l.map (fun x => PL.up x.val)).finite_toSet
  exact ⟨n,k⟩

namespace Track
variable {D : Body V} (R : Track D)

def base : Components D.regular := atom (R.regular 1 one_pos le_rfl)

def atSlot (n : Nat) : ↥D.regular :=
  ⟨_,R.regular _ (slot n).1 (slot n).2.le⟩

theorem same_slot (n : Nat) : atom (R.atSlot n).property = R.base := by
  let f (t : ℝ) := PL.atLevel R.u (D.height + t)
  have c : Continuous f := by unfold f PL.atLevel; fun_prop
  have inside : f '' Ioc (0:ℝ) 1 ⊆ D.regular := by
    rintro _ ⟨t,ht,rfl⟩
    exact R.regular t ht.1 ht.2
  have a : (R.atSlot n).val ∈ f '' Ioc (0:ℝ) 1 :=
    ⟨intervalSlot n,⟨(slot n).1,(slot n).2.le⟩,rfl⟩
  have b : D.lid R.u ∈ f '' Ioc (0:ℝ) 1 := ⟨1,⟨one_pos,le_rfl⟩,rfl⟩
  exact Subtype.ext (connectedComponentIn_eq
    ((isPreconnected_Ioc.image _ c.continuousOn).subset_connectedComponentIn a inside b))

theorem boundary_color (tr : D.Traced) :
    ∃ e ∈ edges w, ∀ {c} (F : D.Color c), F.val R.base = hue c e := by
  obtain ⟨e,he,h⟩ := (tr.top R.u).mp (R.regular 1 one_pos le_rfl)
  exact ⟨e,he,fun F => tr.agrees F e he R.u h (R.regular 1 one_pos le_rfl)⟩

def pick (l : List ↥D.regular) := R.atSlot (D.fresh_height l).choose

theorem unused (l : List ↥D.regular) :
    PL.up (R.pick l).val ∉ l.map (fun x => PL.up x.val) :=
  (D.fresh_height l).choose_spec

theorem fresh (l : List ↥D.regular) : R.pick l ∉ l :=
  fun h => R.unused l (List.mem_map.mpr ⟨_,h,rfl⟩)

theorem below (l : List ↥D.regular) : PL.up (R.pick l).val < D.height + 1 :=
  add_lt_add_right (slot (D.fresh_height l).choose).2 _

theorem same (l : List ↥D.regular) : atom (R.pick l).property = R.base :=
  R.same_slot _

def first := R.pick D.marks
def second := R.pick (R.first :: D.marks)
def third := R.pick (R.second :: R.first :: D.marks)

def add : Body V :=
  { D with
    marks := R.third :: R.second :: R.first :: D.marks
    distinct := List.nodup_cons.mpr ⟨R.fresh _,List.nodup_cons.mpr
      ⟨R.fresh _,List.nodup_cons.mpr ⟨R.fresh _,D.distinct⟩⟩⟩
    interior := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|rfl|hx
      · exact R.below _
      · exact R.below _
      · exact R.below _
      · exact D.interior x hx
    groups := fun F => (F R.base,3) :: D.groups F
    grouped := by
      intro F
      simp only [List.map_cons,third,second,first,R.same,D.grouped]
      rfl
    degree := D.degree + 6 }

theorem unchanged :
    R.add.support = D.support ∧ R.add.regular = D.regular ∧
    R.add.height = D.height ∧ R.add.legal = D.legal ∧ R.add.count = D.count ∧
    R.add.labels = D.labels ∧ R.add.degree = D.degree + 6 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem length : R.add.marks.length = D.marks.length + 3 := rfl

theorem grouped (F : Components D.regular → Nat) :
    R.add.groups F = (F R.base,3) :: D.groups F := rfl

theorem traced (tr : D.Traced) : R.add.Traced :=
  ⟨tr.top,tr.nonempty,tr.agrees,tr.three⟩

def again : Track R.add := ⟨R.u,R.regular⟩

def card (tr : D.Traced) {c : Paint} (F : D.Color c) : TripleDots.Card where
  plain := D.term F
  color := ⟨F.val R.base,tr.three F _⟩
  dots := (R.add.term (c:=c) F).dots
  inserted := List.Perm.refl _

theorem cards (tr : D.Traced) (i : Nat) :
    ∃ l : List TripleDots.Card,
      D.entries i = l.map TripleDots.Card.plain ∧
      R.add.entries i = l.map TripleDots.Card.extra := by
  by_cases hi : i < (enumerate w).size
  · let c := (enumerate w)[i]!
    have hc : c ∈ (enumerate w).toList := by
      unfold c
      rw [getElem!_pos (enumerate w) i hi]
      exact Array.getElem_mem_toList hi
    refine ⟨List.ofFn (fun j => R.card tr ((D.labels c hc).2 j)),?_,?_⟩
    · rw [entries,dite_eq_left hi,List.map_ofFn]
      rfl
    · rw [entries,dite_eq_left hi,List.map_ofFn]
      rfl
  · exact ⟨[],by simp [entries,hi],by simp [entries,hi]⟩

theorem card_weight (a : TripleDots.Card) :
    a.extra.weight = a.plain.weight + 6 := by
  have h := (a.inserted.map Prod.snd).sum_eq
  simp only [List.map_cons,List.sum_cons] at h
  simp only [Term.weight,Term.mass,TripleDots.Card.extra,h,Int.natCast_add]
  omega

theorem term_weight {c : Paint} (F : D.Color c) :
    (R.add.term (c:=c) F).weight = (D.term F).weight + 6 := by
  let m := (D.term F).mass
  let z := D.count c F 0 + D.count c F 1 + D.count c F 2
  have k : (R.add.term (c:=c) F).mass = 3 + m := by
    change (((F.val R.base,3) :: D.groups F.val).map Prod.snd).sum = 3 + m
    rw [List.map_cons,List.sum_cons]
    rfl
  change 2 * ((R.add.term (c:=c) F).mass : Int) - z = 2 * (m : Int) - z + 6
  rw [k]
  omega

/-- Weight depends on the number of new dots but not their color.
No trace or root-of-unity calculation is necessary for grading. -/
theorem graded (h : D.Graded) : R.add.Graded := by
  intro i hi a ha
  rw [entries,dite_eq_left hi,over] at ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  let c := (enumerate w)[i]!
  have hc : c ∈ (enumerate w).toList := by
    unfold c
    rw [getElem!_pos (enumerate w) i hi]
    exact Array.getElem_mem_toList hi
  let F : D.Color c := (D.labels c hc).2 j
  have m : D.term F ∈ D.entries i := by
    rw [entries,dite_eq_left hi,over]
    exact List.mem_ofFn.mpr ⟨j,rfl⟩
  change (R.add.term (c:=c) F).weight = D.degree + 6
  rw [R.term_weight,h i hi _ m]

end Track

variable {K : Type} [Field K] {r : Roots K} {A : Boundary} {n : Nat}

/-- An ordinary family needs to contain the body after insertion. The
correspondence on the coloring records then follows from the geometry. -/
def marking (X : Form r A n) (body : A.Foam → Body V)
    (tr : ∀ a, (body a).Traced) (rail : ∀ a, Track (body a))
    (closed : ∀ a, ∃ b, body b = (rail a).add)
    (read : ∀ a i, i < n → (X.cards a i).Perm ((body a).entries i)) :
    TripleDots.Marking X where
  add a := (closed a).choose
  cards := by
    intro a i hi
    obtain ⟨l,u,v⟩ := (rail a).cards (tr a) i
    refine ⟨l,(read a i hi).trans (.of_eq u),?_⟩
    have e := read (closed a).choose i hi
    rw [(closed a).choose_spec,v] at e
    exact e

/-- The class of traced graded bodies admitting a regular product
interval is closed under any number of triple insertions. -/
abbrev Markable (V : View w) :=
  {D : Body V // D.Traced ∧ D.Graded ∧ Nonempty (Track D)}

def Markable.track (a : Markable V) : Track a.val := Classical.choice a.property.2.2

def Markable.next (a : Markable V) : Markable V :=
  ⟨a.track.add,a.track.traced a.property.1,a.track.graded a.property.2.1,
    ⟨a.track.again⟩⟩

def Markable.marking (test : Markable V → Markable V → F)
    (X : Form r (⟨Markable V,test⟩ : Boundary) n)
    (read : ∀ a : Markable V, ∀ i < n, (X.cards a i).Perm (a.val.entries i)) :
    TripleDots.Marking X :=
  Body.marking X (fun a : Markable V => a.val) (fun a => a.property.1)
    Markable.track (fun a => ⟨a.next,rfl⟩) read

end Ordinary.Body

namespace Aligned
variable {p : Path} {A : Atlas w p}

/-- An actual product interval for each original projected half-foam. -/
def body_track (h : Aligned A) (V : View w) (b : Bordered A) (ds : List Nat)
    {e : Nat} (he : e ∈ edges w) : Ordinary.Body.Track (h.body V b ds) where
  u := PL.xy (V.project ((64:ℝ) • middle (endpoints w e)))
  regular := by
    intro t lo hi
    have a : (64:ℝ) • middle (endpoints w e) ∈ dilate 64 (drawing w) :=
      ⟨_,⟨e,he,middle_mem _⟩,rfl⟩
    exact (h.common.half_interval V a (h.common.midpoint false b he) lo.le hi).choose

end Aligned
end
end JFlat.Disk.Spherical.Fixed

/-! The remaining input concerns the ordinary status of the bodies
and the closed invariant on their stacks. No matrix entry, list
factorization, or pairing with a selected row is part of this input. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Roots

variable {w : Web} {V : View w} {K : Type} [Field K] {r : Roots K}
  {t : Frame} {j n : Nat}

structure Family (V : View w) where
  included : Body V → Prop
  trace : ∀ D, included D → D.Traced
  graded : ∀ D, included D → D.Graded
  exactColors : Exhaust.Exact w (enumerate w).toList
  double : (w.flatMap labels).Perm (edges w ++ edges w)

namespace Family
variable (C : Family V)

abbrev Generator := {D // C.included D}

def observed (x y : C.Generator) :=
  Stack.observed x.val y.val (C.trace _ x.property) (C.trace _ y.property) C.exactColors

/-- Polynomiality, evenness, degree and evaluation of the closed
color sum at the unit specialization, for all incoming generators. -/
structure ClosedLaw (r : Roots K) where
  poly : C.Generator → C.Generator → ℕ →₀ F
  parity : ∀ (x y : C.Generator) (f : Stack.Color x.val y.val),
    (Stack.cellTerm x.val y.val (C.trace _ x.property) (C.trace _ y.property) C.exactColors f).even
  homogeneous : ∀ x y, Homogeneous (poly x y) (x.val.degree + y.val.degree)
  value : ∀ x y, ((C.observed x y).map r.closedTerm).sum =
    if unitValue (poly x y) = 0 then 0 else 1

variable {C} (L : C.ClosedLaw r)

def ClosedLaw.boundary : Boundary := ⟨C.Generator,fun x y => L.poly x y 0⟩

def ClosedLaw.cuts {m : Nat} (dim : m = (enumerate w).size) : r.CutData L.boundary m where
  degree := fun x : C.Generator => x.val.degree
  colors := fun x : C.Generator => x.val.entries
  closed := {
    terms := C.observed
    even := by
      intro x y v h
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp h
      exact L.parity x y f
    poly := L.poly
    constant := fun _ _ => rfl
    evaluate := L.value
  }
  degree_add := L.homogeneous
  split := by
    intro x y
    subst m
    exact .of_eq (Stack.observed_eq x.val y.val (C.trace _ x.property)
      (C.trace _ y.property) C.exactColors C.double)

theorem ClosedLaw.weights {m : Nat} (dim : m = (enumerate w).size) :
    GradedCuts (L.cuts dim) := by
  subst m
  intro x y a h
  exact Stack.graded x.val y.val (C.graded _ x.property) (C.graded _ y.property) h

def ClosedLaw.form {m : Nat} (dim : m = (enumerate w).size) : Form r L.boundary m :=
  fromClosed (L.cuts dim) (L.weights dim)

theorem ClosedLaw.evaluate {m : Nat} (dim : m = (enumerate w).size)
    (x y : C.Generator) (k : Nat) :
    binary (K:=K) (L.poly x y k) =
      r.coefficient (Roots.cut m x.val.entries y.val.entries) 0 (3 * (k : Int)) := by
  have h := (L.form dim).closed x y k
  exact (congrArg (binary (K:=K)) (coeff_gen (L.cuts dim) x y k).symm).trans h

def ClosedLaw.marking {m : Nat} (dim : m = (enumerate w).size)
    (track : ∀ x : C.Generator, Body.Track x.val)
    (add : ∀ x, C.included (track x).add) :
    TripleDots.Marking (L.form dim) :=
  Body.marking (L.form dim) (fun x : C.Generator => x.val)
    (fun x => C.trace _ x.property) track
    (fun x => ⟨(⟨_,add x⟩ : C.Generator),rfl⟩) (fun _ _ _ => .refl _)

end Family

namespace Family.ClosedLaw
variable {V : View t.input.web[j]!} {C : Family V}
  (L : C.ClosedLaw r) (U : Rows t j n)

theorem size_eq (U : Rows t j n) : size t j = (enumerate t.input.web[j]!).size :=
  congrArg Array.size U.colors

def Contains (C : Family V) (U : Rows t j n) :=
  ∀ i : Fin n, ∀ u, C.included ((U.supported i).exhibit V u)

def place (h : Contains C U) : Placed (L.form (size_eq U)) U where
  part i u := (⟨_,h i u⟩ : C.Generator)
  fibers i u k _ := List.Perm.of_eq ((U.supported i).records_eq V u k)

theorem gram (h : Contains C U) (l : (L.place U h).Lifts)
    {G : Mat n n} (k : U.closedGram r G) :
    L.boundary.Gram ((L.place U h).reps l) G :=
  (L.place U h).gram l k

end Family.ClosedLaw
end
end JFlat.Disk.Spherical.Fixed.Ordinary
