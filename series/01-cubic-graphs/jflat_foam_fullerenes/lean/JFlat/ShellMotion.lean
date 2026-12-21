/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellFoam

/-! Simultaneous motion of finitely many indistinguishable dots.

Mark the current positions and the next desired position. The last
visit to a reachable mark isolates a slide which misses all other
marks. A transposition along such a slide moves at most one dot.
When both positions are occupied, the configuration already agrees
up to permutation. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology
open JFlat.PL (Space)
open scoped Classical
variable {S A : Set Space} {l m n : List Space} {x y z : Space}

/-- Each starting point follows a continuous path. The paths take
values in the specified locus and are pairwise disjoint at every
common time. The final dots are identified up to permutation. -/
def Together (S : Set Space) (l m : List Space) :=
  ∃ F : ℝ → Space → Space,
    (∀ x ∈ l, Continuous fun t => F t x) ∧
    (∀ x ∈ l, F 0 x = x) ∧ (l.map (F 1)).Perm m ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ l, F t x ∈ S) ∧
    ∀ t ∈ Icc (0:ℝ) 1, (l.map (F t)).Nodup

namespace Together

theorem still (d : l.Nodup) (v : ∀ x ∈ l, x ∈ S) (p : l.Perm m) :
    Together S l m :=
  ⟨fun _ => id,fun _ _ => continuous_const,fun _ _ => rfl,by simpa using p,
    fun _ _ => v,fun _ _ => by simpa using d⟩

theorem trans (a : Together S l m) (b : Together S m n) : Together S l n := by
  obtain ⟨f,h,j,p,k,d⟩ := a
  obtain ⟨g,u,v,q,w,e⟩ := b
  have r (x) (i : x ∈ l) : f 1 x ∈ m := p.subset (List.mem_map_of_mem i)
  let F := fun (t : ℝ) x => if t ≤ 1/2 then f (2*t) x else g (2*t-1) (f 1 x)
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro x i
    apply continuous_if_le continuous_id continuous_const
    · exact ((h x i).comp (show Continuous (fun t : ℝ => 2*t) by fun_prop)).continuousOn
    · exact ((u _ (r x i)).comp (show Continuous (fun t : ℝ => 2*t-1) by fun_prop)).continuousOn
    intro t z
    change t = 1/2 at z
    rw [z]
    norm_num [v _ (r x i)]
  · intro x i
    norm_num [F,j x i]
  · have a : F 1 = g 1 ∘ f 1 := by funext x; norm_num [F]
    rw [a,← List.map_map]
    exact (p.map _).trans q
  · rintro t ⟨t₀,t₁⟩ x i
    unfold F
    split
    · exact k _ ⟨by linarith,by linarith⟩ x i
    exact w _ ⟨by linarith,by linarith⟩ _ (r x i)
  rintro t ⟨t₀,t₁⟩
  by_cases i : t ≤ 1/2
  · simpa only [F,ite_eq_left i] using d (2*t) ⟨by linarith,by linarith⟩
  have a : F t = g (2*t-1) ∘ f 1 := by funext x; simp only [F,ite_eq_right i,Function.comp_apply]
  rw [a,← List.map_map]
  exact (p.map _).nodup_iff.mpr (e _ ⟨by linarith,by linarith⟩)

theorem slides (a : Together S l m) : ∃ t, List.Perm t m ∧ List.Forall₂ (Slide S) l t := by
  obtain ⟨f,h,i,p,q,_⟩ := a
  refine ⟨_,p,?_⟩
  rw [List.forall₂_map_right_iff,List.forall₂_same]
  exact fun x k => ⟨fun t => f t x,h _ k,i _ k,rfl,fun _ t => q _ t x k⟩

/-- Marked positions other than the two endpoints are avoided. -/
def clear (S A : Set Space) (x y : Space) :=
  {u ∈ S | u ∈ A → u = x ∨ u = y}

theorem vacant (a : Slide (clear S A x y) x y)
    (v : ∀ w ∈ l, w ∈ S) (d : l.Nodup) (k : ∀ w ∈ l, w ∈ A) (n : y ∉ l) :
    Together S l (l.map (Equiv.swap x y)) := by
  obtain ⟨f,h,b,e,c⟩ := a
  let F := fun t (u : Space) => if u = x then f t else u
  have free (t) (m : t ∈ Icc (0:ℝ) 1) (u) (p : u ∈ l) (q : u ≠ x) : f t ≠ u := by
    intro a
    have w : u ∈ clear S A x y := a ▸ c m
    exact (w.2 (k u p)).elim q (fun g => n (g ▸ p))
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro u _
    by_cases j : u = x
    · simpa [F,j] using h
    simp [F,j,continuous_const]
  · intro u _
    simp [F,b]
    exact Eq.symm
  · apply List.Perm.of_eq
    apply List.map_congr_left
    intro u m
    have r : u ≠ y := fun g => n (g ▸ m)
    simp [Equiv.swap_apply_def,F,e,r]
  · intro t m u i
    unfold F
    split
    · exact (c m).1
    exact v u i
  intro t m
  apply d.map_on
  intro u i w j
  unfold F
  split_ifs with p q r
  · exact fun _ => p.trans q.symm
  · exact fun g => (free _ m _ j q g).elim
  · exact fun g => (free _ m _ i p g.symm).elim
  exact id

/-- Occupied endpoints can exchange their roles without moving. -/
theorem same_pair (u : x ∈ l) (v : y ∈ l) (d : l.Nodup) :
    l.Perm (l.map (Equiv.swap x y)) := by
  have k (z) (h : z ∈ l) : Equiv.swap x y z ∈ l := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  apply (List.perm_ext_iff_of_nodup d (d.map (Equiv.swap x y).injective)).mpr
  intro z
  constructor
  · intro m
    exact List.mem_map.mpr ⟨_,k z m,Equiv.swap_apply_self _ _ _⟩
  rintro m
  obtain ⟨w,i,rfl⟩ := List.mem_map.mp m
  exact k w i

def Exchange (S A : Set Space) (x y : Space) :=
  ∀ l : List Space, l.Nodup → (∀ w ∈ l, w ∈ A) → Together S l (l.map (Equiv.swap x y))

theorem close (p : A ⊆ S) (a : Slide (clear S A x y) x y) : Exchange S A x y := by
  intro l d k
  have v : ∀ w ∈ l, w ∈ S := fun w i => p (k w i)
  by_cases i : y ∈ l
  · by_cases j : x ∈ l
    · exact still d v (same_pair j i d)
    have h : clear S A x y = clear S A y x := by ext; simp [clear,or_comm]
    rw [h] at a
    rw [Equiv.swap_comm]
    exact vacant a.symm v d k j
  exact vacant a v d k i

theorem map_mem (a : x ∈ A) (b : y ∈ A) (k : ∀ w ∈ l, w ∈ A) :
    ∀ w ∈ l.map (Equiv.swap x y), w ∈ A := by
  intro w h
  obtain ⟨u,p,rfl⟩ := List.mem_map.mp h
  rw [Equiv.swap_apply_def]
  split_ifs
  · exact b
  · exact a
  exact k _ p

theorem Exchange.trans (h : Exchange S A x y) (r : Exchange S A y z)
    (a : x ∈ A) (b : y ∈ A) (c : z ∈ A) : Exchange S A x z := by
  by_cases o : z = x
  · subst z
    intro l d i
    have k := (h _ d i).trans
      (h _ (d.map (Equiv.swap x y).injective) (map_mem a b i))
    simp only [List.map_map,Function.comp_def,Equiv.swap_apply_self] at k
    simpa using k
  by_cases g : z = y
  · subst z; exact h
  intro l d i
  have m := map_mem a b i
  have f := d.map (Equiv.swap x y).injective
  have s := ((h _ d i).trans (r _ f m)).trans
    (h _ (f.map (Equiv.swap y z).injective) (map_mem b c m))
  have e : ((⇑(Equiv.swap x y)) ∘ (⇑(Equiv.swap y z))) ∘ (⇑(Equiv.swap x y)) =
      ⇑(Equiv.swap x z) := by
    funext w
    simp only [Function.comp_apply,Equiv.swap_apply_def]
    split_ifs <;> grind
  rwa [List.map_map,List.map_map,e] at s

/-- Last visit to a reachable marked point followed by first visit
to an unreachable one. The subpath avoids all other marked points. -/
theorem exchange (p : A ⊆ S) (q : A.Finite) (a : x ∈ A) (b : y ∈ A)
    (s : Slide S x y) : Exchange S A x y := by
  let U := {w ∈ A | Exchange S A x w}
  let V := A \ U
  have r : x ∈ U := by
    refine ⟨a,?_⟩
    intro l d k
    have e : l.map (Equiv.swap x x) = l := by simp
    rw [e]
    exact still d (fun _ i => p (k _ i)) (List.Perm.refl _)
  by_contra bad
  have u : y ∈ V := ⟨b,fun m => bad m.2⟩
  obtain ⟨f,h,m,n,j⟩ := s
  have k : IsClosed U := (q.subset (show U ⊆ A from fun _ i => i.1)).isClosed
  have l : IsClosed V := (q.subset (show V ⊆ A from fun _ i => i.1)).isClosed
  obtain ⟨v,⟨i,t⟩,g⟩ := (isCompact_Icc.inter_right (k.preimage h)).exists_isGreatest
    (show (Icc (0:ℝ) 1 ∩ f ⁻¹' U).Nonempty from ⟨0,⟨le_rfl,zero_le_one⟩,show f 0 ∈ U by rwa [m]⟩)
  obtain ⟨w,⟨d,e⟩,z⟩ := (isCompact_Icc.inter_right (l.preimage h)).exists_isLeast
    (show (Icc v 1 ∩ f ⁻¹' V).Nonempty from ⟨1,⟨i.2,le_rfl⟩,show f 1 ∈ V by rwa [n]⟩)
  change f v ∈ U at t
  change f w ∈ V at e
  apply e.2
  refine ⟨e.1,t.2.trans (close p ?_) a t.1 e.1⟩
  let F (u : ℝ) := v + u*(w-v)
  refine ⟨fun t => f (F t),h.comp (by unfold F; fun_prop),by simp [F],?_,?_⟩
  · have h₁ : F 1 = w := by unfold F; ring
    exact congrArg f h₁
  rintro u ⟨u₀,u₁⟩
  have k₀ : v ≤ F u := le_add_of_nonneg_right (mul_nonneg u₀ (sub_nonneg.mpr d.1))
  have k₁ : F u ≤ w := by
    have g' := mul_le_mul_of_nonneg_right u₁ (sub_nonneg.mpr d.1)
    unfold F
    linarith
  have n₀ : F u ∈ Icc (0:ℝ) 1 := ⟨i.1.trans k₀,k₁.trans d.2⟩
  refine ⟨j n₀,fun h => ?_⟩
  by_cases g' : f (F u) ∈ U
  · exact .inl (congrArg f (k₀.antisymm (g ⟨n₀,g'⟩)).symm)
  exact .inr (congrArg f (k₁.antisymm (z ⟨⟨k₀,n₀.2⟩,h,g'⟩)))

theorem domain (h : List.Forall₂ (Slide S) l m) : ∀ z ∈ l, z ∈ S := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    obtain ⟨f,_,rfl,_,v⟩ := a
    intro z k
    rcases List.mem_cons.mp k with rfl|i
    · exact v (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    exact ih _ i

theorem shift (r : Slide S x y) (h : List.Forall₂ (Slide S) l m) :
    List.Forall₂ (Slide S) (l.map (Equiv.swap x y)) m := by
  rw [List.forall₂_map_left_iff]
  apply h.imp
  intro w u a
  rw [Equiv.swap_apply_def]
  split
  · subst w
    exact r.symm.trans a
  split
  · subst w
    exact r.trans a
  exact a

/-- The prefix lists the positions already placed. The exchange
leaves that prefix fixed at its end. The remaining starts are
permuted and stay in the same slide classes. -/
theorem route (P : List Space) (v : ∀ z ∈ P, z ∈ S)
    (h : List.Forall₂ (Slide S) l m) (d : (P ++ l).Nodup) (e : (P ++ m).Nodup) :
    Together S (P ++ l) (P ++ m) := by
  induction m generalizing l P with
  | nil =>
    cases h
    exact still d (by simpa using v) (List.Perm.refl _)
  | cons y m ih =>
    cases h with
    | @cons x _ l _ r h =>
      have b : y ∈ S := by
        obtain ⟨f,_,_,j,k⟩ := r
        rw [← j]
        exact k (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
      let A := insert y {z | z ∈ P ++ x :: l}
      have p : A ⊆ S := by
        intro z i
        rcases mem_insert_iff.mp i with rfl|a
        · exact b
        rcases List.mem_append.mp a with a|a
        · exact v _ a
        exact domain (.cons r h) z a
      have f : A.Finite := (List.finite_toSet _).insert _
      have t : x ∈ A := .inr (List.mem_append_right _ (List.mem_cons_self ..))
      have u := exchange p f t (mem_insert _ _) r _ d (fun _ j => .inr j)
      have g : P.map (Equiv.swap x y) = P := by
        refine (List.map_congr_left ?_).trans (List.map_id P)
        intro z i
        exact Equiv.swap_apply_of_ne_of_ne
          ((List.nodup_append.mp d).2.2 z i x (List.mem_cons_self ..))
          ((List.nodup_append.mp e).2.2 z i y (List.mem_cons_self ..))
      have o : (P ++ x :: l).map (Equiv.swap x y) = (P ++ [y]) ++ l.map (Equiv.swap x y) := by
        rw [List.map_append,g,List.map_cons,Equiv.swap_apply_left,List.append_assoc]
        rfl
      have d' := d.map (Equiv.swap x y).injective
      rw [o] at d' u
      apply u.trans
      have v' : ∀ z ∈ P ++ [y], z ∈ S := by
        intro z i
        rcases List.mem_append.mp i with a|a
        · exact v _ a
        exact (List.mem_singleton.mp a).symm ▸ b
      have t' := ih (P ++ [y]) v' (shift r h) d' (by simpa using e)
      simpa using t'

theorem of_slides (d : l.Nodup) (e : m.Nodup)
    (h : List.Forall₂ (Slide S) l m) : Together S l m := by
  simpa using route [] (by simp) h (by simpa using d) (by simpa using e)

theorem perm (a : Together S l m) (b : m.Perm n) : Together S l n := by
  obtain ⟨F,h,i,p,q,r⟩ := a
  exact ⟨F,h,i,p.trans b,q,r⟩

theorem iff_slides (d : l.Nodup) (e : m.Nodup) :
    Together S l m ↔ ∃ t, List.Perm t m ∧ List.Forall₂ (Slide S) l t := by
  refine ⟨slides,?_⟩
  rintro ⟨t,p,h⟩
  exact (of_slides d (p.nodup_iff.mpr e) h).perm p

end Together

namespace Isotopy
variable (D : Isotopy) (t : ℝ) {a b : Scene}

theorem open_slab (h : PL.up x ∈ Ioo (0:ℝ) 1) :
    PL.up (D.lift t x) ∈ Ioo (0:ℝ) 1 := by
  have u : D.lift t x ∈ slab := D.lift_slab t ▸ mem_image_of_mem (D.lift t)
    (show x ∈ slab from ⟨h.1.le,h.2.le⟩)
  have ne : ¬Boundary (D.lift t x) := by
    intro r
    have k := (D.lift t).injective (D.lift_fixed t r)
    rw [k] at r
    exact r.elim h.1.ne' h.2.ne
  exact ⟨lt_of_le_of_ne u.1 (fun h => ne (.inl h.symm)),
    lt_of_le_of_ne u.2 (fun h => ne (.inr h))⟩

theorem image_part (S Z : Set Space) :
    D.lift t '' interiorPart S Z = interiorPart (D.lift t '' S) (D.lift t '' Z) := by
  ext x
  obtain ⟨x,rfl⟩ := (D.lift t).surjective x
  simp only [interiorPart,(D.lift t).injective.mem_set_image,mem_inter_iff,
    mem_sdiff,mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨D.open_slab t,?_⟩
  intro m
  simpa only [D.reverse_lift,Homeomorph.symm_apply_apply] using D.reverse.open_slab t m

/-- Dot paths in the moving foam. Distinctness and membership in
the regular open-slab locus are required at every common time. -/
def Tracks (a b : Scene) :=
  ∃ F : ℝ → Space → Space,
    (∀ x ∈ a.dots, Continuous fun r => F r x) ∧
    (∀ x ∈ a.dots, F 0 x = x) ∧ (a.dots.map (F 1)).Perm b.dots ∧
    (∀ r ∈ Icc (0:ℝ) 1, ∀ x ∈ a.dots, F r x ∈
      interiorPart (D.lift r '' a.body) (D.lift r '' a.seam)) ∧
    ∀ r ∈ Icc (0:ℝ) 1, (a.dots.map (F r)).Nodup

theorem track (p : D.lift 1 '' a.body = b.body) (q : D.lift 1 '' a.seam = b.seam)
    (e : Together (interiorPart b.body b.seam) (a.dots.map (D.lift 1)) b.dots) :
    D.Tracks a b := by
  obtain ⟨F,h,i,r,j,k⟩ := e
  let G := fun t x => D.lift t ((D.lift 1).symm (F t (D.lift 1 x)))
  have mem (x) (m : x ∈ a.dots) : D.lift 1 x ∈ a.dots.map (D.lift 1) :=
    List.mem_map_of_mem m
  refine ⟨G,?_,?_,?_,?_,?_⟩
  · intro x m
    exact (continuous_family D.direct).comp (continuous_id.prodMk
      ((D.lift 1).symm.continuous.comp (h _ (mem x m))))
  · intro x m
    simp only [G,D.lift_zero,i _ (mem x m),Homeomorph.symm_apply_apply]
  · have b : G 1 = F 1 ∘ D.lift 1 := by funext x; simp [G]
    rwa [b,← List.map_map]
  · intro t u x m
    have z := j _ u _ (mem x m)
    rw [← p,← q,← D.image_part] at z
    rw [← D.image_part]
    apply mem_image_of_mem (D.lift t)
    obtain ⟨v,c,o⟩ := z
    rwa [← o,Homeomorph.symm_apply_apply]
  intro t u
  have m := ((k _ u).map (D.lift 1).symm.injective).map (D.lift t).injective
  simpa only [List.map_map,Function.comp_def,G] using m

theorem slide_back (p : D.lift 1 '' a.body = b.body) (q : D.lift 1 '' a.seam = b.seam)
    (e : D.Tracks a b) :
    Together (interiorPart b.body b.seam) (a.dots.map (D.lift 1)) b.dots := by
  obtain ⟨G,h,i,r,j,k⟩ := e
  let F := fun t y => D.lift 1 ((D.lift t).symm (G t ((D.lift 1).symm y)))
  have s (t) : (a.dots.map (D.lift 1)).map (F t) =
      ((a.dots.map (G t)).map (D.lift t).symm).map (D.lift 1) := by
    simp only [List.map_map,Function.comp_def,F,Homeomorph.symm_apply_apply]
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro y m
    obtain ⟨x,c,rfl⟩ := List.mem_map.mp m
    have v := (continuous_family (f:=fun u => (D.stage u).symm) D.inverse).comp
      (continuous_id.prodMk (h x c))
    have g := (D.lift 1).continuous.comp v
    simp only [F,Homeomorph.symm_apply_apply]
    exact g
  · intro y m
    obtain ⟨x,c,rfl⟩ := List.mem_map.mp m
    have u : (D.lift 0).symm x = x :=
      (D.lift 0).symm_apply_eq.mpr (D.lift_zero x).symm
    simp only [F,Homeomorph.symm_apply_apply,i _ c,u]
  · rw [s]
    simpa only [List.map_map,Function.comp_def,Homeomorph.apply_symm_apply] using r
  · intro t u y m
    obtain ⟨x,c,rfl⟩ := List.mem_map.mp m
    have z := j _ u x c
    rw [← D.image_part] at z
    obtain ⟨v,w,o⟩ := z
    simp only [F,Homeomorph.symm_apply_apply,← o]
    exact D.inside_map p q w
  intro t u
  rw [s]
  exact ((k _ u).map (D.lift t).symm.injective).map (D.lift 1).injective

/-- The matching may change since the dots are indistinguishable.
The given ambient isotopy, including its parametrization, is fixed. -/
theorem tracks_iff (p : D.lift 1 '' a.body = b.body) (q : D.lift 1 '' a.seam = b.seam)
    (d : a.dots.Nodup) (e : b.dots.Nodup) :
    D.Tracks a b ↔ ∃ L : List Space, L.Perm b.dots ∧
      List.Forall₂ (fun x y => Slide (interiorPart b.body b.seam) (D.lift 1 x) y) a.dots L := by
  have r : D.Tracks a b ↔
      Together (interiorPart b.body b.seam) (a.dots.map (D.lift 1)) b.dots :=
    ⟨D.slide_back p q,D.track p q⟩
  rw [r,Together.iff_slides (d.map (D.lift 1).injective) e]
  simp only [List.forall₂_map_left_iff]

end Isotopy

namespace Scene
variable {D E : Obj} {a b : Scene}

/-- An ambient isotopy with concurrent pairwise distinct dots. -/
def Simultaneous (a b : Scene) :=
  ∃ I : Isotopy, I.lift 1 '' a.body = b.body ∧ I.lift 1 '' a.seam = b.seam ∧
    I.Tracks a b

theorem related_iff_simultaneous (u : a.dots.Nodup) (v : b.dots.Nodup) :
    Related a b ↔ Simultaneous a b := by
  constructor
  · rintro ⟨I,p,q,h⟩
    exact ⟨I,p,q,(I.tracks_iff p q u v).mpr h⟩
  rintro ⟨I,p,q,h⟩
  exact ⟨I,p,q,(I.tracks_iff p q u v).mp h⟩

theorem arrow_eq_simultaneous (a b : Scene) (u : Foam a) (v : Foam b)
    (p : EdgeAt false a D.val) (q : EdgeAt true a E.val)
    (r : EdgeAt false b D.val) (s : EdgeAt true b E.val) :
    arrow D E a u p q = arrow D E b v r s ↔ Simultaneous a b :=
  (arrow_eq a b u v p q r s).trans (related_iff_simultaneous u.distinct v.distinct)

end Scene

variable {P : Prescribed.Diagram} {W : Set PL.Plane}

theorem embed_eq_simultaneous (p : Prescribed.Plan P) (g : W.Finite)
    (A B : Representative P W) :
    embed p g A (Quot.mk full A) = embed p g A (Quot.mk full B) ↔
      Scene.Simultaneous (scene A) (scene B) :=
  (embed_eq p g A B).trans (Scene.related_iff_simultaneous (Scene.actual A).distinct
    (Scene.actual B).distinct)

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
