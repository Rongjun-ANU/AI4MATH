/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.ObservedGram
import JFlat.EulerCells

/-! Recover each exponent of the observed Gram records directly from
the colored pages. These counts use the distinct cells of the two
retained subcomplexes. The common boundary has Euler number zero. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Radial Roots

namespace Retain

def selected (d : Grid) (f : Nat → Nat) (k : Nat) :=
  (d.cells.toList.zipIdx.filter fun z => f z.2 != k).map Prod.fst

def pageEuler (d : Grid) (f : Nat → Nat) (k : Nat) : Int :=
  let r := selected d f k
  ((r.flatMap fun z => Radial.corners z.1).toFinset.card : Int) -
    (r.flatMap fun z => z.1.sides).toFinset.card + r.length

theorem selected_eq {d : Grid} {f c : Nat → Nat} (k : Nat)
    (ok : ∀ i : Page d, f i.val = c (d.owner i.val)) :
    selected d f k = d.cells.toList.filter (fun z => c z.2 != k) := by
  have replace : d.cells.toList.filter (fun z => c z.2 != k) =
      (d.cells.toList.zipIdx.filter fun z => c z.1.2 != k).map Prod.fst := by
    simpa only [List.zipIdx_map_fst,Function.comp_def] using
      (List.filter_map (l:=d.cells.toList.zipIdx) (f:=Prod.fst) (p:=fun z : Row => c z.2 != k))
  rw [replace,selected]
  apply congrArg (List.map Prod.fst)
  apply List.filter_congr
  rintro ⟨⟨b,i⟩,n⟩ h
  obtain ⟨hn,e⟩ := List.mem_zipIdx' h
  have lt : n < d.cells.size := by simpa using hn
  have a : (b,i) = d.cells[n] := by simpa using e
  have he : d.owner n = i := by rw [Grid.owner,getElem!_pos d.cells n lt,← a]
  change (f n != k) = (c i != k)
  rw [← he,ok ⟨n,List.mem_range.mpr lt⟩]

theorem read_pages {d : Grid} {f c : Nat → Nat} (k : Nat)
    (ok : ∀ i : Page d, f i.val = c (d.owner i.val)) :
    pageEuler d f k = subEuler d c k := by
  rw [pageEuler,selected_eq k ok,alternating,countPages,List.countP_eq_length_filter]
  rfl

end Retain

namespace Cut
variable {w : Web} {p q : Path} {A : Atlas w p} {B : Atlas w q}
  {h : Aligned A} {g : Aligned B} (M : Cut h g) (V : View w)

abbrev Assignment (h : Aligned A) (g : Aligned B) (V : View w) :=
  {F // incidentTests h g V F}

theorem first_read (F : Assignment h g V) (i : Page A.grid) :
    F.property.1.choose i.val =
      h.pageTint false (M.left (F.val ∘ h.common.changeOfParts g.common V)) i.val := by
  obtain ⟨x,v⟩ := h.inhabited_part i
  obtain ⟨⟨y,e⟩,k⟩ := F.property.1.choose_spec.2 i x v
  have a := h.common.counterpart g.common V (Quot.mk _ (.inl x))
    (M.cover.inl (h.pressed_part false i x v))
  rw [h.page_color false i x v]
  simp only [left,Function.comp_apply,push_atom]
  exact (k y e).trans (congrArg F.val (a.2 y e)).symm

theorem second_read (F : Assignment h g V) (i : Page B.grid) :
    F.property.2.choose i.val =
      g.pageTint true (M.right (F.val ∘ h.common.changeOfParts g.common V)) i.val := by
  obtain ⟨x,v⟩ := g.inhabited_part i
  obtain ⟨⟨y,e⟩,k⟩ := F.property.2.choose_spec.2 i x v
  have a := h.common.counterpart g.common V (Quot.mk _ (.inr x))
    (M.cover.inr (g.pressed_part true i x v))
  rw [g.page_color true i x v]
  simp only [right,Function.comp_apply,push_atom]
  exact (k y e).trans (congrArg F.val (a.2 y e)).symm

def directEuler (F : Assignment h g V) (k : Nat) :=
  Retain.pageEuler A.grid F.property.1.choose k + Retain.pageEuler B.grid F.property.2.choose k

theorem read_euler (d : (w.flatMap labels).Perm (edges w ++ edges w))
    (F : Assignment h g V) (k : Nat) (hk : k < 3) :
    directEuler V F k = M.joinedEuler ((M.dress V).symm (M.byIncidence V F)) k := by
  let G := (M.dress V).symm (M.byIncidence V F)
  have a := h.traced false _ M.first G.property.1
  have l := Retain.read_pages (d:=A.grid) (f:=F.property.1.choose)
    (c:=h.inks false #[] (M.left G.val)) k (M.first_read V F)
  have r := Retain.read_pages (d:=B.grid) (f:=F.property.2.choose)
    (c:=g.inks true #[] (M.right G.val)) k (M.second_read V F)
  rw [directEuler,l,r,joinedEuler,web_zero d a hk,sub_zero]

def readPoints (ds es : List Nat) (F : Assignment h g V) : Term :=
  ⟨directEuler V F 0,directEuler V F 1,directEuler V F 2,
    (M.spots V ds es).map fun x => (F.val (atom x.property),1)⟩

theorem observed_eq (d : (w.flatMap labels).Perm (edges w ++ edges w))
    (ds es : List Nat) (F : Assignment h g V) :
    M.readPoints V ds es F = M.observed V ds es F := by
  rw [readPoints,M.read_euler V d F 0 (by decide),M.read_euler V d F 1 (by decide),
    M.read_euler V d F 2 (by decide)]
  rfl

end Cut

namespace Supported
variable {w : Web} {b : Bool} {e l : Expression}
  (P : Supported w b e) (Q : Supported w b l) (V : View w)

def direct := e.terms.attach.flatMap fun u => l.terms.attach.flatMap fun v =>
  let M := P.cutAt Q u v
  (M.assignments V).map (M.readPoints V u.val.dots v.val.dots)

theorem direct_eq : P.direct Q V = P.observations Q V := by
  unfold direct observations
  refine List.flatMap_congr fun u _ => List.flatMap_congr fun v _ => ?_
  unfold Cut.observedList
  exact List.map_congr_left fun F _ =>
    (P.cutAt Q u v).observed_eq V (edge_twice P.marked) u.val.dots v.val.dots F

end Supported

variable {K : Type} [Field K] (r : Roots K) {t : Frame} {j n : Nat}
  {d : Quad} {s : Square} {a : Bits}

def DirectGram (t : Frame) (j n : Nat) (a : Bits) : Prop :=
  ∃ H : Rows t j n, ∃ V : View t.input.web[j]!, ∀ i m : Fin n,
    measured r ((H.supported m).direct (H.supported i) V)
      ((t.v j m.val).degree + (t.v j i.val).degree)
      ((bitsAt a m.val).testBit i.val)

theorem direct_of_gram (k : PlanarGram r t j n a) : DirectGram r t j n a := by
  obtain ⟨H,V,f⟩ := k.observed
  exact ⟨H,V,fun i m => by rw [Supported.direct_eq]; exact f i m⟩

structure DirectGrams (t : Frame) (d : Quad) (s : Square) : Prop where
  l0 : DirectGram r t 0 d.a s.g[0]!
  l1 : DirectGram r t 1 d.b s.g[1]!
  k0 : DirectGram r t 2 d.c s.g[2]!
  k1 : DirectGram r t 3 d.d s.g[3]!

theorem direct_of_blocks (x : PlanarGrams r t d s) : DirectGrams r t d s :=
  ⟨direct_of_gram r x.l0,direct_of_gram r x.l1,direct_of_gram r x.k0,direct_of_gram r x.k1⟩

theorem direct_c30 :
    ∃ t s, cFrame = some t ∧ c30FromRotation = some s ∧ DirectGrams r t cDims s := by
  obtain ⟨t,s,e,k,a⟩ := planar_c30 r
  exact ⟨t,s,e,k,direct_of_blocks r a⟩

theorem direct_w4 :
    ∃ raw t u z, wFrames = some (raw,t,u) ∧ w4FromRotation = some z ∧
      DirectGram r raw 0 180 z.base[0]! ∧ DirectGrams r t wSmall z.small ∧
      DirectGrams r u wDims z.one := by
  obtain ⟨raw,t,u,z,e,k,x,y,a⟩ := planar_w4 r
  exact ⟨raw,t,u,z,e,k,direct_of_gram r x,direct_of_blocks r y,direct_of_blocks r a⟩

end
end JFlat.Disk.Spherical.Fixed
