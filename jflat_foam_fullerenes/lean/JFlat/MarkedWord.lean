/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedPaths
import JFlat.ShellCutFormula

/-! An assignment to inactive labels can be changed before evaluating a
cut. The result therefore applies to the actual arrays indexed by the
marked frame, even when the realization chose a different array. -/
namespace JFlat.Disk.Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject Exhaust
noncomputable section
variable {w : Web} {p : Path} {b : Bool} {c d : Paint}
  {P : Prescribed.Diagram} {W : Set PL.Plane} {G : Oriented}
  {K : Type} [Field K]

theorem same_record (a : Complete w b p) (t : Tait w (hue d))
    (h : ∀ e ∈ edges w, hue c e = hue d e) : sewn p c = sewn p d := by
  have i : Tait w (hue c) := by
    intro u hu
    have x (e) (he : e ∈ labels u) := h e (edge_iff.mpr ⟨u,hu,he⟩)
    simpa only [x u.1 (by simp [labels]),x u.2.1 (by simp [labels]),
      x u.2.2 (by simp [labels])] using t u hu
  have e : accepts p c = true ↔ accepts p d = true := by
    rw [a.accepts_iff i,a.accepts_iff t]
    unfold Passes EqualOn
    refine forall_congr' fun z => forall_congr' fun hz => forall_congr' fun q =>
      forall_congr' fun hq => ?_
    have k := a.labels.1 q (List.mem_flatMap.mpr ⟨z,hz,hq⟩)
    rw [h _ k.1,h _ k.2]
  have tags : (p.flatMap dotLabels).map (hue c) = (p.flatMap dotLabels).map (hue d) := by
    apply List.map_congr_left
    intro x hx
    obtain ⟨z,m,n⟩ := List.mem_flatMap.mp hx
    apply h x (a.labels.2.1 z m ?_)
    unfold dotLabels at n
    split at n <;> simp_all only [List.mem_append,List.mem_cons,List.not_mem_nil] <;> tauto
  have eq (k : ℕ) : Disk.euler p c k = Disk.euler p d k := by
    have steps (z : Patch) (m : z ∈ p) :
        ((pages z).1 ++ capLabels z).countP (fun i => hue c i != k) =
        ((pages z).1 ++ capLabels z).countP (fun i => hue d i != k) := by
      apply List.countP_congr
      intro x n
      have u : x ∈ edges w := by
        apply a.labels.2.1 z m
        unfold pages at n
        split at n <;> simp_all only [List.mem_append,List.mem_cons,List.not_mem_nil] <;> tauto
      rw [h _ u]
    unfold Disk.euler
    generalize (0 : ℤ) = l
    clear a e tags
    induction p generalizing l with
    | nil => rfl
    | cons z p ih =>
      simp only [List.foldl_cons,steps z List.mem_cons_self]
      exact ih (fun _ m => steps _ (List.mem_cons_of_mem _ m)) _
  simp only [sewn,e,eq,tags]

theorem same_value (A : Representative P W) (s : Specialization K)
    (h : ∀ e ∈ edges w, hue c e = hue d e) : A.value w c s = A.value w d s := by
  have eq (f) : Color w P A.regular A.seams c f ↔ Color w P A.regular A.seams d f := by
    unfold Color
    simp only [fun i : Label w => h _ i.property]
  let _ := A.enumeration w c
  let _ := A.enumeration w d
  rw [A.formula,A.formula]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight eq) _ _ (fun _ => rfl)

structure Reads (A : Representative P W) (w : Web) (u : Word) : Prop where
  dots : A.marks.length = u.dots.sum
  value : ∀ c ∈ (enumerate w).toList, ∀ {K : Type} [Field K] (s : Specialization K),
    A.value w c s = s.coordinate u.path c u.dots
  degree : ∀ c ∈ (enumerate w).toList, accepts u.path c = true →
    Scene.degree (scene A) = u.deg

theorem from_result (m : (w,b) ∈ Disk.marked) (u : Word) (v : u ∈ decorated w b)
    {e : G.support = Prescribed.view P all} (a : Cut.Result e w (renamed id u.path)) :
    ∃ A : Representative P G.vertices, Reads A w u := by
  obtain ⟨hp,ds⟩ := (words _).mp v
  have r := of_check checked m hp
  obtain ⟨A,j,n,_,_,f⟩ := a u.dots (by rwa [counts])
  obtain ⟨j',z⟩ := Cut.half_mk e A
  have y : j' = j := Subsingleton.elim _ _
  subst j'
  refine ⟨A,n,?_,?_⟩
  · intro c hc K inst s
    have t := (all_eight m).sound c hc
    obtain ⟨d,h,_,_,_,val⟩ := f _ t
    have q := (val s).1
    rw [← z,Cut.coordinate_half,same_value A s h] at q
    rw [q,Specialization.coordinate,Specialization.coordinate,
      same_record r.history.complete t h,r.read _ hc]
  · intro c hc pass
    have t := (all_eight m).sound c hc
    obtain ⟨_,_,_,g,_⟩ := f _ t
    have ok : accepts (renamed id u.path) c = true := by
      have l := r.read c hc
      unfold sewn at l
      split at l
      · assumption
      · contradiction
    have q := g ((r.history.complete.accepts_iff t).mp ok)
    rw [Cut.degree_mk,degree] at q
    exact q.symm

end
end JFlat.Disk.Unbounded.Shell.Joint.Tables
