import HomologicalSnark.OrientedPolygons
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! Reading the oriented polygons directly from a finite face permutation.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Singular.OrientedPolygons
open Equiv Equiv.Perm

private def orbitWord [Fintype D] [DecidableEq D] (p : Perm D) (x : D) :=
  if p x = x then [x] else p.toList x

private theorem word_mem [Fintype D] [DecidableEq D] (p : Perm D) (x y : D) :
    y ∈ orbitWord p x ↔ p.SameCycle x y := by
  by_cases fixed : p x = x
  · simp only [orbitWord,ite_eq_left fixed,List.mem_singleton]
    exact ⟨fun h => h.symm.sameCycle p,fun h => (h.eq_of_left fixed).symm⟩
  · simp [orbitWord,fixed,mem_toList_iff,mem_support]

private theorem word_nodup [Fintype D] [DecidableEq D] (p : Perm D) (x : D) :
    (orbitWord p x).Nodup := by
  by_cases fixed : p x = x <;> simp [orbitWord,fixed,nodup_toList]

private theorem get_rotate {xs : List D} (i : Fin xs.length) :
    (finRotate xs.length i).val = (i.val + 1) % xs.length := by
  let _ := i.neZero
  rw [finRotate_apply]
  simp [Fin.val_add,Nat.add_mod_mod]

private theorem word_step [Fintype D] [DecidableEq D] (p : Perm D) (x : D)
    (i : Fin (orbitWord p x).length) :
    (orbitWord p x).get (finRotate _ i) = p ((orbitWord p x).get i) := by
  by_cases fixed : p x = x
  · have only (j : Fin (orbitWord p x).length) : (orbitWord p x).get j = x := by
      have mem := (orbitWord p x).get_mem j
      simpa [orbitWord,fixed] using mem
    rw [only,only,fixed]
  · have step (l : List D) (eq : l = p.toList x) (j : Fin l.length) :
        l.get (finRotate _ j) = p (l.get j) := by
      subst l
      have h := next_toList_eq_apply p x _ ((p.toList x).get_mem j)
      simp only [List.get_eq_getElem] at h
      rw [List.next_getElem _ (nodup_toList p x)] at h
      exact (congrArg (p.toList x).get (Fin.ext (get_rotate j))).trans h
    exact step _ (ite_eq_right fixed) i

variable {E F : Type} [Fintype E] [DecidableEq E]
variable (p : Perm (E × Fin 2)) (f : E × Fin 2 → F) (onto : Function.Surjective f)
variable (orbits : ∀ a b, p.SameCycle a b ↔ f a = f b)

private noncomputable def word (t : F) := orbitWord p (onto t).choose

include orbits

private theorem word_has (t : F) (s : E × Fin 2) : s ∈ word p f onto t ↔ f s = t := by
  rw [word,word_mem,orbits,(onto t).choose_spec,eq_comm]

private noncomputable def positions :
    (Σ t : F, Fin (word p f onto t).length) ≃ (E × Fin 2) := by
  let atPos (a : Σ t : F, Fin (word p f onto t).length) := (word p f onto a.1).get a.2
  have loc (a) : f (atPos a) = a.1 := (word_has p f onto orbits _ _).mp (List.get_mem ..)
  refine Equiv.ofBijective atPos ⟨?_,?_⟩
  · rintro ⟨t,i⟩ ⟨u,j⟩ h
    have same := (loc ⟨t,i⟩).symm.trans ((congrArg f h).trans (loc ⟨u,j⟩))
    change t = u at same
    subst u
    exact congrArg (Sigma.mk t) ((List.nodup_iff_injective_get.mp (word_nodup p _)) h)
  · intro s
    have mem := (word_has p f onto orbits (f s) s).mpr rfl
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    exact ⟨⟨f s,⟨i,hi⟩⟩,eq⟩

noncomputable def ofPermutation : SideLists E F :=
  ⟨fun t => (word p f onto t).length,positions p f onto orbits⟩

theorem label_ofPermutation (s : E × Fin 2) : label (ofPermutation p f onto orbits) s = f s := by
  let e := positions p f onto orbits
  obtain ⟨⟨t,i⟩,rfl⟩ := e.surjective s
  have loc := (word_has p f onto orbits t _).mp ((word p f onto t).get_mem i)
  change (e.symm (e ⟨t,i⟩)).1 = f (e ⟨t,i⟩)
  rw [e.symm_apply_apply]
  exact loc.symm

theorem successor_ofPermutation : successor (ofPermutation p f onto orbits) = p := by
  apply Equiv.ext
  intro s
  let e := positions p f onto orbits
  obtain ⟨⟨t,i⟩,rfl⟩ := e.surjective s
  have step : successor (ofPermutation p f onto orbits) (e ⟨t,i⟩) = e ⟨t,finRotate _ i⟩ := by
    simp [successor,ofPermutation,e]
  exact step.trans (word_step p _ i)

end HomologicalSnark.Singular.OrientedPolygons
