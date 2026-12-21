/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PathEuler

/-! Agreement of the imperative page counter and the quotient word
record, by induction on an arbitrary completed path. -/
namespace JFlat.Disk.Unbounded
open Exhaust Cells FaceDegree

variable {w : Web} {b : Bool} {p : Path} {c : Paint} {q : Cell} {z : Patch}

/-- The loop of Cells.readCells, generalized to any incoming state. -/
private def scan (p : Path) (c : Paint) (i j l : ℤ) (before : Array ℕ) :
    Option (Array ℤ × Array ℕ) := do
  let mut u := #[i,j,l]
  let mut tags := before
  for z in p do
    let q ← model z
    guard (q.fits c)
    for k in [:3] do
      u := u.modify k (· + q.change c k)
    tags := tags ++ (q.dots.map (hue c)).toArray
    if z.cap != 0 then
      for k in [:3] do
        u := u.modify k (· + (Tile.disk z.cap).chi c k)
      tags := tags.push (hue c z.cap)
  return (u,tags)

private def addCap (q : Cell) (z : Patch) (c : Paint) (k : ℕ) (i : ℤ) : ℤ :=
  if z.cap != 0 then i + q.change c k + (Tile.disk z.cap).chi c k else i + q.change c k

private def appendTags (q : Cell) (z : Patch) (c : Paint) (before : Array ℕ) :=
  let a := before ++ (q.dots.map (hue c)).toArray
  if z.cap != 0 then a.push (hue c z.cap) else a

private theorem accept {α β : Type} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

private theorem advance (m : model z = some q) (h : q.fits c = true)
    (i j l : ℤ) (tags : Array ℕ) :
    scan (z::p) c i j l tags = scan p c
      (addCap q z c 0 i) (addCap q z c 1 j) (addCap q z c 2 l) (appendTags q z c tags) := by
  have ok : (guard (q.fits c) : Option Unit) = some () := by simp [guard,h]
  rw [scan,List.forIn_cons,scan]
  cases cut : z.cap != 0 <;> simp only [m,accept,ok,↓reduceIte,addCap,appendTags,cut,
    Bool.false_eq_true,Std.Legacy.Range.forIn_eq_forIn_range'] <;> rfl

private theorem reject (m : model z = some q) (h : q.fits c = false)
    (i j l : ℤ) (tags : Array ℕ) :
    scan (z::p) c i j l tags = none := by
  rw [scan,List.forIn_cons]
  simp only [m,accept,guard,h,↓reduceIte,Bool.false_eq_true]
  rfl

private theorem addCap_eq (m : model z = some q) (t : Tait q.tile.ridges (hue c))
    (k : ℕ) (h : k < 3) (i : ℤ) : addCap q z c k i = i + delta z c k := by
  rw [(increment_eq m t h).1]
  by_cases cut : z.cap = 0
  · simp [addCap,capLabels,cut,kept_nil]
  · simp [addCap,capLabels,cut,kept,Tile.chi,Tile.pages,Tile.ridges,Tile.center,add_assoc]

private theorem appendTags_eq (m : model z = some q) (tags : Array ℕ) :
    appendTags q z c tags = tags ++ ((dotLabels z).map (hue c)).toArray := by
  rw [← (model_data m).2.1]
  by_cases cut : z.cap = 0 <;> apply Array.toList_inj.mp <;>
    simp [appendTags,cut,capLabels]

private theorem success_scan
    (data : ∀ z ∈ p, ∃ q, model z = some q ∧ q.fits c = true)
    (i j l : ℤ) (tags : Array ℕ) :
    scan p c i j l tags = some (#[i + euler p c 0,j + euler p c 1,l + euler p c 2],
      tags ++ ((p.flatMap dotLabels).map (hue c)).toArray) := by
  induction p generalizing i j l tags with
  | nil => simp [scan,euler]
  | cons z p ih =>
    obtain ⟨q,m,h⟩ := data _ (List.mem_cons_self ..)
    have u := h
    simp only [Cell.fits,Bool.and_eq_true,List.all_eq_true] at u
    have t := proper_iff.mp u.2
    rw [advance m h,addCap_eq m t 0 (by decide),addCap_eq m t 1 (by decide),
      addCap_eq m t 2 (by decide),appendTags_eq m,
      ih (fun _ hy => data _ (List.mem_cons_of_mem _ hy)),euler_cons,euler_cons,euler_cons,
      add_assoc,add_assoc j,add_assoc l]
    apply congrArg some
    apply Prod.ext
    · rfl
    · apply Array.toList_inj.mp
      simp

private theorem scan_some
    (get : ∀ z ∈ p, ∃ q, model z = some q)
    (i j l : ℤ) (tags : Array ℕ) (hit : scan p c i j l tags ≠ none) :
    ∀ z ∈ p, ∃ q, model z = some q ∧ q.fits c = true := by
  induction p generalizing i j l tags with
  | nil => simp
  | cons z p ih =>
    obtain ⟨q,m⟩ := get _ (List.mem_cons_self ..)
    cases h : q.fits c with
    | false => exact False.elim (hit (reject m h _ _ _ _))
    | true =>
      rw [advance m h] at hit
      intro y hy
      rcases List.mem_cons.mp hy with rfl|k
      · exact ⟨q,m,h⟩
      · exact ih (fun _ hu => get _ (List.mem_cons_of_mem _ hu)) _ _ _ _ hit y k

theorem Complete.read_cells (a : Complete w b p) (t : Tait w (hue c)) :
    readCells p c = sewn p c := by
  change scan p c 0 0 0 #[] = _
  by_cases h : Passes p (hue c)
  · rw [success_scan ((a.cells t).mp h)]
    simp [sewn,(a.accepts_iff t).mpr h]
  · rw [(a.fails t h).2]
    by_contra hit
    have get : ∀ z ∈ p, ∃ q, model z = some q := by
      intro z hz
      obtain ⟨q,m,_⟩ := a.placement ℚ z hz
      exact ⟨q,m⟩
    exact h ((a.cells t).mpr (scan_some get _ _ _ _ hit))

end JFlat.Disk.Unbounded
