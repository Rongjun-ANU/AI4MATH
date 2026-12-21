/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.MiddleLaw
import JFlat.GeometricGram

/-! Advance the cell colorings of each selected expression by the
actual middle page assignments. The source and test are separate
polyhedral carriers. The comparison here is between lists of records. -/
namespace JFlat.Disk.Middle
open Interface
variable {j : Nat} {l : List Nat} {t : Frame} {e : Link} {p : Paint}

/-- Equality on four ports and on every other exterior edge, using
the indices in the original ordered lists of Tait colorings. -/
theorem matching {a : Input} :
    e ∈ interfaces a j ↔ ∃ tail,
    (signatures a j)[e.src]? = some (e.ends,tail) ∧
    (signatures a ((j+1)%4))[e.dst]? = some (e.ends,tail) := by
  constructor
  · intro h
    obtain ⟨⟨⟨x,y⟩,s⟩,hs,u⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨w,d⟩,hd,f⟩ := List.mem_filterMap.mp u
    change (if (x,y) == w then some (Link.mk s d x) else none) = some e at f
    split at f
    · rename_i eq
      cases eq_of_beq eq
      cases Option.some.inj f
      exact ⟨y,List.mk_mem_zipIdx_iff_getElem?.mp hs,List.mk_mem_zipIdx_iff_getElem?.mp hd⟩
    · contradiction
  · rintro ⟨tail,s,d⟩
    apply List.mem_flatMap.mpr
    refine ⟨_,List.mk_mem_zipIdx_iff_getElem?.mpr s,List.mem_filterMap.mpr
      ⟨_,List.mk_mem_zipIdx_iff_getElem?.mpr d,?_⟩⟩
    simp

def choices (j : Nat) (l : List Nat) : List Paint :=
  let p := fill j l
  if valid j p && trace j p == l then [p] else []

theorem complete (hj : j < 4) :
    p ∈ choices j l ↔ valid j p = true ∧ trace j p = l := by
  constructor
  · simp only [choices,Bool.and_eq_true,beq_iff_eq]
    split
    · rename_i h
      intro hp
      exact (List.mem_singleton.mp hp).symm ▸ h
    · simp
  · rintro ⟨v,rfl⟩
    have a := counts hj v
    simp only [facts,Bool.and_eq_true,beq_iff_eq] at a
    simp [choices,a.1.1.1.2,v]

theorem distinct (j : Nat) (l : List Nat) : (choices j l).Nodup := by
  unfold choices
  dsimp only
  split <;> simp

theorem one (hj : j < 4) (h : check t j = true) (he : e ∈ interfaces t.input j) :
    ∃ p, choices j e.ends = [p] ∧ record j p = Roots.elbow e ∧
      change j p 0 + change j p 1 + change j p 2 = -JFlat.shift[j]! := by
  obtain ⟨p,⟨v,u⟩,_⟩ := link t hj h he
  have a := counts hj v
  simp only [facts,Bool.and_eq_true,beq_iff_eq] at a
  refine ⟨p,?_,link_record hj v u,(accepted hj v).2⟩
  simp [choices,← u,a.1.1.1.2,v]

def advance (a : Input) (j : Nat) (X : Roots.Fibers) : Roots.Fibers :=
  fun i => (interfaces a j).flatMap fun e =>
    if e.dst = i then (choices j e.ends).flatMap fun p =>
        (X e.src).map (record j p).attach
    else []

theorem advance_eq (hj : j < 4) (h : check t j = true)
    {X Y : Roots.Fibers} (q : ∀ i < t.input.colors[j]!.size, X i = Y i) :
    advance t.input j X = Roots.across t.input j Y := by
  funext i
  apply List.flatMap_congr
  intro e he
  have d := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at d
  obtain ⟨p,hp,r,_⟩ := one hj h he
  simp [hp,r,q _ d.1.1.1]

end JFlat.Disk.Middle

namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Roots

variable {w : Web} {b : Bool} {e : Expression} {t : Frame} {j m n : Nat}
  {d : Quad} {a : Bits} {s : Square} {K : Type} [Field K] (r : Roots K)

namespace Aligned
variable {p : Path} {A : Atlas w p} (h : Aligned A) (o : Bool)
  {c : Paint} (hc : c ∈ (enumerate w).toList)

def cellsOf (hc : c ∈ (enumerate w).toList) (ds : List Nat) :=
  List.ofFn fun i => h.cellTerm o c ds ((h.terms o hc ds) i).val

theorem cellsOf_eq (ds : List Nat) :
    h.cellsOf o hc ds = sheetList A ds c := by
  unfold cellsOf sheetList
  simp_rw [← h.indexed o hc ds]
  exact List.ofFn_getElem

end Aligned

namespace Supported
variable (P : Supported w b e)

def summand (o : Bool) (u : Index e) (i : Nat) : List Term :=
  if hi : i < (enumerate w).size then
    (P.alignment u).cellsOf o (c:=(enumerate w)[i]!) (by
      rw [getElem!_pos (enumerate w) i hi]
      exact Array.getElem_mem_toList hi) u.val.dots
  else []

def fromComponents (o : Bool) : Fibers := combined e.terms.attach (P.summand o)

theorem fromComponents_eq (o : Bool) (h : t.input.colors[j]! = enumerate w)
    (i : Nat) (hi : i < t.input.colors[j]!.size) :
    P.fromComponents o i = book t.input j e i := by
  rw [h] at hi
  rw [← P.table_book _ _ h hi]
  apply List.flatMap_congr
  intro u _
  rw [summand,dite_eq_left hi,Aligned.cellsOf_eq]
  rfl

end Supported

namespace Rows
variable (U : Rows t j n) (V : Rows t ((j+1)%4) m)

def image (i : Fin m) (k : Fin n) :=
  Roots.cut t.input.colors[(j+1)%4]!.size
    (Middle.advance t.input j ((U.supported k).fromComponents false))
    ((V.supported i).fromComponents true)

theorem image_eq (hj : j < 4) (h : Interface.check t j = true) (i : Fin m) (k : Fin n) :
    U.image V i k = Roots.cut t.input.colors[(j+1)%4]!.size
      (across t.input j (lists t j k.val)) (lists t ((j+1)%4) i.val) := by
  rw [image,Middle.advance_eq hj h ((U.supported k).fromComponents_eq false U.colors)]
  apply List.flatMap_congr
  intro x hx
  rw [(V.supported i).fromComponents_eq true V.colors x (List.mem_range.mp hx)]
  rfl

end Rows

def TileImage (t : Frame) (j m n : Nat) (a : Bits) : Prop :=
  ∃ (U : Rows t j n) (V : Rows t ((j+1)%4) m), ∀ (i : Fin m) (k : Fin n),
    measured r (U.image V i k) ((t.v j k.val).degree + JFlat.shift[j]! +
      (t.v ((j+1)%4) i.val).degree) ((bitsAt a k.val).testBit i.val)

theorem images_of_rows {lift : Bool} (hj : j < 4) (h : Interface.check t j = true)
    (u : inFrame t j n = true) (v : inFrame t ((j+1)%4) m = true)
    (ok : t.prepared j n lift = true) (g : r.ImageSum t j m n a) :
    TileImage r t j m n a := by
  refine ⟨rows_of_test u,rows_of_test v,fun i k => ?_⟩
  have deg : (t.u j k.val).degree = (t.v j k.val).degree + JFlat.shift[j]! := by
    rw [(at_index ok k).2.2,Frame.saddle,Interface.move_eq]
    rfl
  rw [← deg]
  exact measured_perm r (List.Perm.of_eq ((rows_of_test u).image_eq (rows_of_test v) hj h i k))
    (g i k)

structure TileImages (t : Frame) (d : Quad) (s : Square) : Prop where
  ih : TileImage r t 0 d.b d.a s.p[0]!
  unzip : TileImage r t 1 d.c d.b s.p[1]!
  saddle : TileImage r t 2 d.d d.c s.p[2]!
  zip : TileImage r t 3 d.a d.d s.p[3]!

theorem images_of_blocks {web : Web} {mark : Nat} {lift : Bool}
    (src : t.source web mark d lift = true)
    (check : Interface.allFour t = true) (sample : allRows t d = true)
    (g : r.Blocks t d s) : TileImages r t d s := by
  simp only [Frame.source,Interface.allFour,allRows,Bool.and_eq_true] at src check sample
  obtain ⟨⟨⟨⟨_,p⟩,q⟩,u⟩,v⟩ := src
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := check
  obtain ⟨⟨⟨x,y⟩,z⟩,w⟩ := sample
  exact ⟨images_of_rows r (by decide) a x y p g.p0,images_of_rows r (by decide) b y z q g.p1,
    images_of_rows r (by decide) c z w u g.p2,images_of_rows r (by decide) d w x v g.p3⟩

theorem images_c30 :
    ∃ t s, cFrame = some t ∧ c30FromRotation = some s ∧ TileImages r t cDims s := by
  obtain ⟨t,s,q,e,g⟩ := r.blocks_c30
  have h := (Bool.and_eq_true_iff.mp sampled_replay).1
  have x := (Bool.and_eq_true_iff.mp four_replay).1
  rw [q] at h
  rw [q,e] at x
  exact ⟨t,s,q,e,images_of_blocks r (Bool.and_eq_true_iff.mp x).1 (Interface.c30 q) h g⟩

theorem images_w4 :
    ∃ raw t u z, wFrames = some (raw,t,u) ∧ w4FromRotation = some z ∧
      TileImages r t wSmall z.small ∧ TileImages r u wDims z.one := by
  obtain ⟨raw,t,u,z,q,e,g,f⟩ := r.blocks_w4
  have h := (Bool.and_eq_true_iff.mp sampled_replay).2
  have x := (Bool.and_eq_true_iff.mp four_replay).2
  rw [q] at h
  rw [q,e] at x
  change (inFrame raw 0 180 && allRows t wSmall && allRows u wDims) = true at h
  simp only [Bool.and_eq_true,wPass] at h x
  obtain ⟨⟨⟨⟨_,a⟩,_⟩,b⟩,_⟩ := x
  obtain ⟨_,c,d⟩ := Interface.w4 q
  exact ⟨raw,t,u,z,q,e,images_of_blocks r a c h.1.2 g,images_of_blocks r b d h.2 f⟩

end
end JFlat.Disk.Spherical.Fixed
