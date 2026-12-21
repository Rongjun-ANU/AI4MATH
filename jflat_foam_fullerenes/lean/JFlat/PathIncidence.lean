/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PathCells

/-! Keep separate copies of all the pages before imposing the
identifications. For example the two arms of a square can have the
same exterior label. They still represent distinct pages of that tile.
The contact graph has the page occurrences and the exterior edge tracks
as its vertices. -/
namespace JFlat.Disk.Unbounded
open Cells Exhaust

structure Touch where
  first : ℕ
  rest : List ℕ

def Touch.ends (a : Touch) := a.first :: a.rest
def Touch.pairs (a : Touch) := a.rest.map fun i => (a.first,i)

/-- Top intervals of each page, in the order of the tile. A page with
two intervals identifies them. -/
def bands (z : Patch) : List Touch :=
  match z.r,z.x with
  | [e],[a,d,b,c] => [⟨a,[d]⟩,⟨b,[c]⟩,⟨e,[]⟩]
  | [e,f],[a,b] => [⟨e,[]⟩,⟨f,[]⟩,⟨a,[b]⟩]
  | [e,f,g],[a,b,c] => [⟨a,[]⟩,⟨b,[]⟩,⟨c,[]⟩,⟨e,[]⟩,⟨f,[]⟩,⟨g,[]⟩]
  | [e,f,g,h],[a,b,c,d] => [⟨a,[b]⟩,⟨e,[]⟩,⟨f,[h]⟩,⟨g,[]⟩,⟨c,[d]⟩]
  | _,_ => []

def strips (z : Patch) :=
  bands z ++ (capLabels z).map fun i => Touch.mk i []

variable {w : Web} {b : Bool} {p : Path} {z : Patch} {q : Cell} {c : Paint}

theorem band_data (h : model z = some q) :
    (strips z).map Touch.first = q.tile.pages ++ capLabels z ∧
    (∀ i, i ∈ (strips z).flatMap Touch.ends ↔ i ∈ z.r ++ z.x ++ capLabels z) ∧
    (∀ d, d ∈ (strips z).flatMap Touch.pairs ↔ d ∈ joins z) := by
  have caps (xs : List ℕ) :
      (xs.map (fun i => Touch.mk i [])).flatMap Touch.ends = xs ∧
      (xs.map (fun i => Touch.mk i [])).flatMap Touch.pairs = [] ∧
      (xs.map (fun i => Touch.mk i [])).map Touch.first = xs := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [Touch.ends,Touch.pairs,ih]
  unfold strips
  rw [List.map_append,List.flatMap_append,List.flatMap_append,
    (caps _).1,(caps _).2.1,(caps _).2.2]
  unfold model at h
  split at h <;> simp only [Option.some.injEq,reduceCtorEq] at h
  all_goals
    subst q
    simp_all [bands,Tile.pages,Touch.ends,Touch.pairs,joins]
  all_goals grind

/-- Each page is an occurrence, including the unique cap. -/
abbrev Page (p : Path) := Fin (p.flatMap strips).length
def band (j : Page p) : Touch := (p.flatMap strips).get j

abbrev Track (w : Web) (p : Path) := Label w ⊕ Page p

inductive Touches (w : Web) (p : Path) : Track w p → Track w p → Prop
  | attached (i : Label w) (j : Page p) (endpt : i.val ∈ (band j).ends) :
      Touches w p (.inl i) (.inr j)

abbrev Piece (w : Web) (p : Path) := Quot (Touches w p)

def outer (p : Path) (i : Label w) : Piece w p := Quot.mk _ (.inl i)
def inner (w : Web) (j : Page p) : Piece w p := Quot.mk _ (.inr j)

namespace Complete

variable (a : Complete w b p)
include a

theorem band_top (j : Page p) {i : ℕ} (h : i ∈ (band j).ends) : i ∈ edges w := by
  have t : band j ∈ p.flatMap strips := List.get_mem _ _
  obtain ⟨z,hz,hi⟩ := List.mem_flatMap.mp t
  obtain ⟨q,m,_⟩ := a.placement ℚ z hz
  exact a.labels.2.1 z hz (((band_data m).2.1 i).mp (List.mem_flatMap.mpr ⟨_,hi,h⟩))

theorem same_piece (d : ℕ × ℕ) :
    d ∈ p.flatMap joins ↔ ∃ j : Page p, d ∈ (band j).pairs := by
  constructor
  · intro h
    obtain ⟨z,hz,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨q,m,_⟩ := a.placement ℚ z hz
    obtain ⟨t,ht,k⟩ := List.mem_flatMap.mp (((band_data m).2.2 _).mpr hi)
    have hit : t ∈ p.flatMap strips := List.mem_flatMap.mpr ⟨z,hz,ht⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hit
    exact ⟨j,by rw [band,hj]; exact k⟩
  · rintro ⟨j,h⟩
    have hit : band j ∈ p.flatMap strips := List.get_mem _ _
    obtain ⟨z,hz,hi⟩ := List.mem_flatMap.mp hit
    obtain ⟨q,m,_⟩ := a.placement ℚ z hz
    exact List.mem_flatMap.mpr ⟨z,hz,((band_data m).2.2 _).mp
      (List.mem_flatMap.mpr ⟨_,hi,h⟩)⟩

theorem contact (i k : Label w) (h : linked w p i k) : outer p i = outer p k := by
  obtain ⟨j,r⟩ := (a.same_piece _).mp h
  obtain ⟨y,hy,d⟩ := List.mem_map.mp r
  obtain ⟨e,g⟩ := Prod.mk.inj d
  have l : i.val ∈ (band j).ends := List.mem_cons.mpr (.inl e.symm)
  have r : k.val ∈ (band j).ends := List.mem_cons.mpr (.inr (g ▸ hy))
  exact (Quot.sound (Touches.attached i j l)).trans (Quot.sound (Touches.attached k j r)).symm

def first (j : Page p) : Label w :=
  ⟨(band j).first,a.band_top j (List.mem_cons_self ..)⟩

theorem on_page (i : Label w) (j : Page p) (h : i.val ∈ (band j).ends) :
    Quot.mk (linked w p) i = Quot.mk _ (a.first j) := by
  rcases List.mem_cons.mp h with x|x
  · exact congrArg (Quot.mk (linked w p)) (Subtype.ext x)
  · exact (Quot.sound (r:=linked w p) (a:=(a.first j)) (b:=i)
      ((a.same_piece _).mpr ⟨j,List.mem_map.mpr ⟨_,x,rfl⟩⟩)).symm

def project : Piece w p → Facet w p :=
  Quot.lift (fun u => match u with
    | .inl i => Quot.mk _ i
    | .inr j => Quot.mk _ (a.first j)) (by
      intro x y r
      cases r with
      | attached i j h => exact a.on_page i j h)

/-- Every disk and tile page belongs to a component meeting the boundary.
Adding the interiors contributes exactly the word identifications. -/
def pieces : Facet w p ≃ Piece w p where
  toFun := Quot.lift (outer p) a.contact
  invFun := a.project
  left_inv := by
    intro i
    exact Quot.inductionOn i fun _ => rfl
  right_inv := by
    intro u
    induction u using Quot.inductionOn with
    | _ j =>
      cases j with
      | inl i => rfl
      | inr i => exact Quot.sound (Touches.attached (a.first i) i (List.mem_cons_self ..))

theorem all_outer (u : Piece w p) : ∃ i : Label w, outer p i = u := by
  obtain ⟨v,rfl⟩ := a.pieces.surjective u
  exact Quot.inductionOn v fun i => ⟨i,rfl⟩

theorem page_extension (t : Tait w (hue c)) :
    Passes p (hue c) ↔ ∃! g : Piece w p → ℕ, ∀ i : Label w, g (outer p i) = hue c i.val := by
  constructor
  · intro h
    obtain ⟨f,hf,_⟩ := (a.extension t).mp h
    refine ⟨f ∘ a.pieces.symm,fun i => hf.1 i,?_⟩
    intro g hg
    funext x
    obtain ⟨i,rfl⟩ := a.all_outer x
    exact (hg i).trans (hf.1 i).symm
  · rintro ⟨g,hg,_⟩ z hz d hd
    have h : d ∈ p.flatMap joins := List.mem_flatMap.mpr ⟨_,hz,hd⟩
    have k := a.labels.1 _ h
    let i : Label w := ⟨d.1,k.1⟩
    let j : Label w := ⟨d.2,k.2⟩
    exact (hg i).symm.trans ((congrArg g (a.contact i j h)).trans (hg j))

end Complete
end JFlat.Disk.Unbounded
