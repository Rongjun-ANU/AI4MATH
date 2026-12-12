-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Offsets
namespace FiveCDC.Parallel
open Graph
open scoped Classical
variable {w n m d : Nat} {C : Matrix (Fin m)} {L : Stars (Fin n) (Fin m)}
variable {l : List (Fin m)} {D : Record}

theorem big_edges (pr : Processed w D (keyCols w C l)) (u : Narrow w D (keyCols w C l))
    (a : Checked L C w) (b : total (code L) ≤ w) (c : Determines L l) (s : separated w C)
    (p : 10*w ≤ 2^d) : arcs (code L) = 2 * collisions w D (keyCols w C l) d := by
  obtain ⟨f,g⟩ := pr.1.spec
  let K := (keyCols w C l).map (route D.switches)
  let R := fun i j : Fin (10*w) => value i.val K = value j.val K
  let row := fun i : Fin (10*w) => (f i).modNat
  let idx := fun i : Fin (10*w) => (f i).divNat
  let A (i : Fin (10*w)) : Cover (code L) := ⟨_,a.valid (row i)⟩
  let node := fun i => state (A i)
  have rep (i) : f i = pos (idx i) (row i) :=
    Fin.ext (Nat.div_add_mod (f i).val w).symm
  have eq (i) : value i.val K = value (pos (idx i) (row i)).val (keyCols w C l) := by
    rw [← rep]
    apply value_congr
    unfold K; rw [List.map_map]
    simp only [Function.comp_def,g]
  have same (i j) : R i j ↔ tri (A i).val (idx i) = tri (A j).val (idx j) := by
    unfold R; rw [eq,eq,key_iff a c]
  have transport (i j) (ne : i ≠ j) (v : R i j) : Adj (node i) (node j) := by
    apply (pr.criterion u a b c _ _).mpr
    refine ⟨?_,idx i,idx j,(eq i).symm.trans (v.trans (eq j))⟩
    intro e
    have y := (same i j).mp v
    change tri (read C (row i).val) (idx i) = tri (read C (row j).val) (idx j) at y
    rw [e] at y
    have t : idx i = idx j := by
      by_contra h
      obtain ⟨k,r,_⟩ := extra _ _ h
      exact r k (s.inj _ (congrFun y k).symm)
    apply ne; apply f.injective; rw [rep i,rep j,t,e]
  have uniq (i j x y) (v : R i j) (z : R x y)
      (ne : node i ≠ node j) (e : node i = node x) (h : node j = node y) : i = x := by
    have r : row i = row x := a.inj e
    have t : row j = row y := a.inj h
    have q := (same x y).mp z
    change tri (read C (row x).val) (idx x) = tri (read C (row y).val) (idx y) at q
    rw [← r,← t] at q
    have w : idx i = idx x := overlap (A i) (A j) (s.inj _) ne ((same _ _).mp v) q
    apply f.injective; rw [rep i,rep x,r,w]
  have enc (r : Fin w) (k : Ten) : ∃ i, row i = r ∧ idx i = k := by
    let i := f.symm (pos k r)
    have t : f i = pos k r := f.apply_symm_apply _
    exact ⟨i,(pos_inj ((rep i).symm.trans t)).symm⟩
  have bij : (Finset.univ.filter (fun q : Fin (10*w) × Fin (10*w) =>
      q.1 ≠ q.2 ∧ R q.1 q.2)).card = arcs (code L) := by
    apply Finset.card_bij (fun q _ => (node q.1,node q.2))
    · intro q h
      have z := (Finset.mem_filter.mp h).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,transport _ _ z.1 z.2⟩
    · rintro ⟨i,j⟩ h ⟨x,y⟩ k z
      obtain ⟨_,m,v⟩ := Finset.mem_filter.mp h
      obtain ⟨_,_,w⟩ := Finset.mem_filter.mp k
      have ne := (transport i j m v).1
      have e : node i = node x := congrArg Prod.fst z
      have t : node j = node y := congrArg Prod.snd z
      exact Prod.ext (uniq i j x y v w ne e t) (uniq j i y x (Eq.symm v) (Eq.symm w) ne.symm t e)
    rintro ⟨X,Y⟩ H
    obtain ⟨r,hr⟩ := (a.equiv b).surjective X
    obtain ⟨t,ht⟩ := (a.equiv b).surjective Y
    have z : Adj X Y := (Finset.mem_filter.mp H).2
    rw [← hr,← ht] at z
    obtain ⟨ne,i,j,h⟩ := (pr.criterion u a b c r t).mp z
    obtain ⟨x,rfl,rfl⟩ := enc r i
    obtain ⟨y,rfl,rfl⟩ := enc t j
    exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e => ne (congrArg row e),
      (eq x).trans (h.trans (eq y).symm)⟩,Prod.ext hr ht⟩
  rw [← bij]
  trans 2 * forward _ R
  · rw [← twice R (fun _ _ v => Eq.symm v)]; congr 1; ext q; simp
  exact congrArg (2 * ·) (pr.2.offsets u p)
end FiveCDC.Parallel
