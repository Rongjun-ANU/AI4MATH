/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PathSurgery

/-! Propagate arbitrary Tait assignments across all levels of a reduction.
The outer Tait condition and the identifications of continued strands and
transverse pages suffice. In particular the lower vertex of a contracted
triangle is forced to be proper. -/
namespace JFlat.Disk.Unbounded
open Exhaust Cells

variable {w v vs : Web} {z : Patch} {loose : List ℕ} {b : Bool}
  {p : Path} {f : ℕ → ℕ} {c : Paint} {q : Cell}

/-- Boundary and page identifications. -/
def Passes (p : Path) (f : ℕ → ℕ) := ∀ z ∈ p, EqualOn f (joins z)

theorem proper_iff {v : Web} : (∀ u ∈ v, proper c u = true) ↔ Tait v (hue c) := by
  simp only [proper,List.contains_iff_mem,local_iff,readAt]

theorem all_ridges (s : sectors z = some vs) (m : model z = some q)
    (t : Tait vs f) (k : EqualOn f (joins z)) :
    Tait (seams z) f ∧ Tait q.tile.ridges f ∧ Tait (hub z) f := by
  unfold sectors at s
  split at s <;> simp_all only [model,Option.some.injEq,reduceCtorEq]
  all_goals
    subst q
    subst vs
    simp_all [joins,seams,EqualOn,hub,Tait,Tile.ridges]
  all_goals omega

theorem Step.propagate (a : Step w z v loose) (t : Tait w f) (k : EqualOn f (joins z)) :
    Tait (seams z) f ∧ (∃ q, model z = some q ∧ Tait q.tile.ridges f) ∧ Tait v f := by
  obtain ⟨vs,used,rest,s,o,inc,_,eq⟩ := a.cut
  have top := occ_tait inc (f:=f) (fun u hu => t u (o.mem_iff.mpr (List.mem_append_left _ hu)))
  obtain ⟨⟨q,m⟩,_,d,_⟩ := shape s
  obtain ⟨seam,ridges,hubtop⟩ := all_ridges s m top k
  refine ⟨seam,⟨q,m,ridges⟩,?_⟩
  have preserved := rep_color (l:=strands z) (f:=f) (fun y h => k y (d y h))
  cases eq.symm
  intro u hu
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
  simp only [preserved]
  rcases List.mem_append.mp hy with h|h
  · exact t y (o.mem_iff.mpr (List.mem_append_right _ h))
  · exact hubtop y h

theorem Complete.propagate (a : Complete w b p) (t : Tait w f) (k : Passes p f) :
    ∀ z ∈ p, Tait (seams z) f ∧ ∃ q, model z = some q ∧ Tait q.tile.ridges f := by
  induction a with
  | @fill w z b _ _ last =>
    intro u hu
    cases List.mem_singleton.mp hu
    have h := last.propagate t (k _ (by simp))
    exact ⟨h.1,h.2.1⟩
  | @add w v z b p _ _ st _ ih =>
    have h := st.propagate t (k _ (by simp))
    intro u hu
    rcases List.mem_cons.mp hu with rfl|h'
    · exact ⟨h.1,h.2.1⟩
    · exact ih h.2.2 (fun _ hu => k _ (List.mem_cons_of_mem _ hu)) _ h'

theorem Complete.accepts_iff (a : Complete w b p) (t : Tait w (hue c)) :
    accepts p c = true ↔ Passes p (hue c) := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
  constructor
  · exact fun h z hz x hx => h.1 x (List.mem_flatMap.mpr ⟨z,hz,hx⟩)
  · intro h
    constructor
    · intro x hx
      obtain ⟨z,hz,hi⟩ := List.mem_flatMap.mp hx
      exact h _ hz _ hi
    · intro x hx
      obtain ⟨z,hz,hi⟩ := List.mem_flatMap.mp hx
      exact proper_iff.mpr (a.propagate t h z hz).1 _ hi

theorem Complete.extension (a : Complete w b p) (t : Tait w (hue c)) :
    Passes p (hue c) ↔ ∃! g, Agrees w p c g := by
  rw [← a.accepts_iff t,extension_iff a.labels.1]
  exact ⟨fun ⟨g,h⟩ => ⟨g,h,fun _ k => extension_unique k h⟩,
    fun ⟨g,h,_⟩ => ⟨g,h⟩⟩

theorem Complete.fails (a : Complete w b p) (t : Tait w (hue c)) (no : ¬Passes p (hue c)) :
    (¬∃ g, Agrees w p c g) ∧ sewn p c = none := by
  have bad := mt (a.accepts_iff t).mp no
  exact ⟨mt (extension_iff a.labels.1).mpr bad,by simp [sewn,bad]⟩

theorem model_data (m : model z = some q) :
    q.same = joins z ∧ q.dots ++ capLabels z = dotLabels z ∧
    q.tile.pages ⊆ z.r ++ z.x := by
  unfold model at m
  split at m <;> simp only [Option.some.injEq,reduceCtorEq] at m
  all_goals
    subst q
    simp_all [joins,dotLabels,Tile.pages,List.subset_def]

theorem Complete.cells (a : Complete w b p) (t : Tait w (hue c)) :
    Passes p (hue c) ↔ ∀ z ∈ p, ∃ q, model z = some q ∧ q.fits c = true := by
  constructor
  · intro k z hz
    obtain ⟨q,m,r⟩ := (a.propagate t k z hz).2
    refine ⟨q,m,?_⟩
    simp only [Cell.fits,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,(model_data m).1]
    exact ⟨k _ hz,proper_iff.mpr r⟩
  · intro k z hz
    obtain ⟨q,m,r⟩ := k _ hz
    simp only [Cell.fits,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,(model_data m).1] at r
    exact r.1

theorem Complete.placement (a : Complete w b p) (K : Type) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    ∀ z ∈ p, ∃ q, model z = some q ∧ q.tile.pages ⊆ edges w ∧
      ∃ place : PL.Local K q.tile ↪ PL.Point K, ∀ x, PL.unit (place x).2.2 := by
  have get : ∀ z ∈ p, ∃ q, model z = some q := by
    induction a with
    | fill _ _ last => simpa using last.labels.2.2.1
    | add _ _ st _ ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact st.labels.2.2.1
      · exact ih u h
  intro z hz
  obtain ⟨q,m⟩ := get _ hz
  exact ⟨q,m,(fun _ h => a.labels.2.1 z hz (List.mem_append_left _ ((model_data m).2.2 h))),
    PL.placement _,PL.placement_height _⟩

/-- Every assignment, with no bound on the largest edge number, has a
paint that agrees on the full boundary and passes exactly the same tests. -/
theorem Complete.paint (a : Complete w b p) (t : Tait w f) :
    ∃ c, (∀ e ∈ edges w, hue c e = f e) ∧ Tait w (hue c) ∧
      (Passes p f ↔ Passes p (hue c)) := by
  let c := Array.ofFn (fun i : Fin ((edges w).sum+1) => f i)
  have read (e : ℕ) (he : e ∈ edges w) : hue c e = f e := by
    have h : e < (edges w).sum + 1 := by
      suffices ∀ xs : List ℕ, e ∈ xs → e ≤ xs.sum from Nat.lt_succ_of_le (this _ he)
      intro xs
      induction xs with
      | nil => simp
      | cons i xs ih =>
        rw [List.sum_cons,List.mem_cons]
        rintro (rfl|q)
        · omega
        · exact Nat.le_add_left_of_le (ih q)
    simp [hue,Array.getD,c,h]
  refine ⟨c,read,?_,?_⟩
  · intro u hu
    have x (i) (hi : i ∈ JFlat.labels u) := read i (edge_iff.mpr ⟨u,hu,hi⟩)
    simpa only [x u.1 (by simp [JFlat.labels]),x u.2.1 (by simp [JFlat.labels]),
      x u.2.2 (by simp [JFlat.labels])] using t u hu
  · unfold Passes EqualOn
    refine forall_congr' fun z => forall_congr' fun hz => forall_congr' fun d =>
      forall_congr' fun hd => ?_
    have k := a.labels.1 d (List.mem_flatMap.mpr ⟨z,hz,hd⟩)
    rw [read _ k.1,read _ k.2]

end JFlat.Disk.Unbounded
