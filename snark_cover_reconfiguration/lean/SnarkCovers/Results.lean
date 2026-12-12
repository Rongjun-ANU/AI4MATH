-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Enumeration

/-! ## Fibres -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


def fibre (m : Selection k) (w : Walk k 4) := cover w ∧ edges (doubled w) = m

theorem fibre_iff (hk : k % 2 = 1) {m : Selection k} (hm : Perfect m) (s : Word k) :
    (∃ w, fibre m w ∧ atStep sign4 w = s) ↔ occurs (signs (ports m)) s := by
  constructor
  · rintro ⟨w,⟨h,rfl⟩,rfl⟩; exact ⟨w,h,by rw [ports_edges],rfl⟩
  · rintro ⟨w,h,e,f⟩
    have g := decode m hk hm
    exact ⟨w,⟨h,(congrArg edges (signs_unique (doubled_legal h) g.1 e)).trans g.2⟩,f⟩

theorem theorem31 (hk : k % 2 = 1) {m : Selection k} (hm : Perfect m) (s : Word k) :
    (∃ w, fibre m w ∧ atStep sign4 w = s) ↔ contactCondition (signs (ports m)) s :=
  (fibre_iff hk hm s).trans ((closure _ _).trans (contact _ _))

theorem fibre_words (hk : k % 2 = 1) {m : Selection k} (hm : Perfect m) :
    (univ.filter (fun s => ∃ w, fibre m w ∧ atStep sign4 w = s)) =
      choicesFor true (signs (ports m)) := by
  ext s; simp [fibre_iff hk hm,choicesFor]

theorem fixed_direction (hk : k % 2 = 1) (s : Word k) :
    letI := Fintype.ofEquiv (Word k) (matchingWords k hk).symm
    (univ.filter (fun m : {m : Selection k // Perfect m} =>
      ∃ w, fibre m.val w ∧ atStep sign4 w = s)).card = (choicesFor false s).card := by
  let _ := Fintype.ofEquiv (Word k) (matchingWords k hk).symm
  refine card_bij (fun m _ => matchingWords k hk m) ?_ ?_ ?_
  · intro m h
    simp only [choicesFor,mem_filter,mem_univ,true_and,Bool.false_eq_true,↓reduceIte]
    exact (fibre_iff hk m.property s).mp (mem_filter.mp h).2
  · exact fun _ _ _ _ h => (matchingWords k hk).injective h
  · intro d hd
    obtain ⟨m,rfl⟩ := (matchingWords k hk).surjective d
    simp [choicesFor] at hd
    exact ⟨m,mem_filter.mpr ⟨mem_univ _,(fibre_iff hk m.property s).mpr hd⟩,rfl⟩

def missing (left : Bool) (x : Word k) := 2^k - (choicesFor left x).card

theorem missing_exact (left) (x : Word k) : missing left x =
    2^k - Four.count .ab (List.ofFn (control left x)) := by rw [missing,choices_card]

theorem alternating (left : Bool) (k : Nat) :
    ∃ x : Word k, missing left x = 2^k - Four.count .ab (Deficit.alt k) := by
  obtain ⟨x,hx⟩ := binary_list (Deficit.alt_length k)
  have e : control left (control left x) = x := by cases left <;> simp [control]
  exact ⟨control left x,by rw [missing_exact,e,hx]⟩

end
end SnarkCovers.Flower

/-! ## Sharp -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


open Deficit
theorem sharp_of_bounds (p : ℝ)
    (upper : ∀ w : List Bool, 1 ≤ w.length →
      ((2^w.length - Four.count .ab w : Nat) : ℝ) ≤ 26 * (w.length : ℝ) * p^w.length)
    (lower : ∀ n : Nat, n % 2 = 1 → 5 ≤ n →
      (n : ℝ) * p^n ≤ 36 * ((2^n - Four.count .ab (alt n) : Nat) : ℝ))
    (hk : k % 2 = 1) (h : 5 ≤ k) (left : Bool) :
    ∃ x : Word k, (∀ y : Word k, missing left y ≤ missing left x) ∧
       (k : ℝ) * p^k ≤ 36 * (missing left x : ℝ) ∧
       (missing left x : ℝ) ≤ 26 * (k : ℝ) * p^k := by
  obtain ⟨x,_,big⟩ := exists_max_image (univ : Finset (Word k)) (missing left) univ_nonempty
  refine ⟨x,fun y => big y (mem_univ _),?_,?_⟩
  · obtain ⟨y,e⟩ := alternating left k
    have b := lower k hk h
    rw [← e] at b
    exact b.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (big y (mem_univ _))) (by norm_num))
  · rw [missing_exact]
    simpa only [List.length_ofFn] using upper (List.ofFn (control left x))
      (by rw [List.length_ofFn];omega)

theorem theorem32_sharp (hk : k % 2 = 1) (h : 5 ≤ k) (left : Bool) :
    ∃ x : Word k, (∀ y : Word k, missing left y ≤ missing left x) ∧
       (k : ℝ) * phi^k ≤ 36 * (missing left x : ℝ) ∧
       (missing left x : ℝ) ≤ 26 * (k : ℝ) * phi^k :=
  sharp_of_bounds phi upper_phi lower_phi hk h left

end
end SnarkCovers.Flower

/-! ## Motion -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


-- Each link is represented by its endpoint at the incoming claw.
abbrev Edge (k : Nat) := Fin k × Bool × C
abbrev Vertex (k : Nat) := Fin k × Option C
def endpoints (e : Edge k) : Vertex k × Vertex k :=
  let i := e.1
  let u := e.2.2
  let leaf : Vertex k := (i,some u)
  if e.2.1 then (leaf,(i,none))
  else if i.val = 0 then (leaf,(⟨k-1,by have := i.isLt; omega⟩,some (-u)))
  else (leaf,(⟨i.val-1,by omega⟩,some u))
def touches (e f : Edge k) := (endpoints e).1 = (endpoints f).1 ∨
  (endpoints e).1 = (endpoints f).2 ∨ (endpoints e).2 = (endpoints f).1 ∨
  (endpoints e).2 = (endpoints f).2
def used (m : Selection k) (e : Edge k) :=
  if e.2.1 then m.spoke e.1 e.2.2 else m.link e.1.castSucc e.2.2
-- The difference of two perfect matchings has degree zero or two at
-- every vertex. One connected nonempty difference is one alternating cycle.
def oneCycle (m l : Selection k) :=
  let changed := fun e => used m e ≠ used l e
  (∃ e, changed e) ∧ ∀ e f, changed e → changed f →
    Relation.EqvGen (fun a b => changed a ∧ changed b ∧ touches a b) e f

def exchange (u v u' v' : Bool) := (u = u' ∧ v = v') ∨ (u = v' ∧ v = u')
def outside (s : Finset (Fin n)) (w v : Walk k n) := ∀ j ∉ s, col w j = col v j

def pair (w v : Walk k n) :=
  ∃ a b : Fin n, a ≠ b ∧ outside {a,b} w v ∧ oneCycle (layers w a) (layers v a) ∧
    (∀ i u, exchange ((layers w a).link i u) ((layers w b).link i u)
      ((layers v a).link i u) ((layers v b).link i u)) ∧
    ∀ i u, exchange ((layers w a).spoke i u) ((layers w b).spoke i u)
      ((layers v a).spoke i u) ((layers v b).spoke i u)
def flip (w v : Walk k 4) :=
  ∃ a, outside {a} w v ∧ oneCycle (layers w a) (layers v a)
def unionMove (w v : Walk k 4) := pair w v ∨ flip w v

theorem sum_mono_nat {α : Type} {f g : α → Nat} (s : Finset α) (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact Nat.add_le_add (h a (mem_insert_self _ _))
      (ih fun i hi => h i (mem_insert_of_mem hi))

theorem local_near {w v : Walk k n} {s : Finset (Fin n)} (h : outside s w v)
    (i : Fin k) : (atStep stats w i).near (atStep stats v i) s.card := by
  have aux (u z : Walk k n) (g : outside s u z) :
      (atStep stats u i).pos ≤ (atStep stats z i).pos + s.card := by
    unfold atStep
    rw [pos_count,pos_count]
    have f : ∑ j : Fin n, (if j ∈ s then 1 else 0) = s.card := by simp
    rw [← f,← sum_add_distrib]
    refine sum_mono_nat _ fun j _ => ?_
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj]; unfold hits; split_ifs <;> omega
    · have e (r) : u r j = z r j := congrFun (g j hj) r
      simp [hj,hits,e]
  exact ⟨aux w v h,aux v w (fun j hj => (h j hj).symm)⟩

theorem sum_swap (f g : Fin n → Bool) (a b : Fin n) (ne : a ≠ b)
    (e : exchange (f a) (f b) (g a) (g b))
    (h : ∀ j ∉ ({a,b} : Finset (Fin n)), f j = g j) :
    (∑ j, (f j).toNat) = ∑ j, (g j).toNat := by
  have hb : b ∈ (univ.erase a) := by simp [Ne.symm ne]
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ (mem_univ a),
    ← add_sum_erase _ _ hb,← add_sum_erase _ _ hb,← add_assoc,← add_assoc]
  congr 1
  · rcases e with ⟨e,g⟩|⟨e,g⟩
    · rw [e,g]
    · rw [e,g,add_comm]
  · refine sum_congr rfl fun j hj => ?_
    rw [h j (by simp at hj; simp [hj])]

theorem pair_mult {w v : Walk k n} (e : pair w v) :
    linkMultiplicity (layers w) = linkMultiplicity (layers v) ∧
    spokeMultiplicity (layers w) = spokeMultiplicity (layers v) := by
  obtain ⟨a,b,ne,h,_,p,q⟩ := e
  constructor
  · funext i u
    exact sum_swap (fun j => (layers w j).link i u) (fun j => (layers v j).link i u)
      a b ne (p i u) (fun j hj => by simp only [layers,h j hj])
  · funext i u
    exact sum_swap (fun j => (layers w j).spoke i u) (fun j => (layers v j).spoke i u)
      a b ne (q i u) (fun j hj => by simp only [layers,h j hj])

theorem pair_freq {w v : Walk k n} (e : pair w v) (i a) : freq (w i) a = freq (v i) a := by
  rw [← link_freq,← link_freq,(pair_mult e).1]

theorem pair_stats {w v : Walk k n} (h : cover w) (g : cover v) (e : pair w v) :
    atStep stats w = atStep stats v := by
  funext i
  apply Turns.pair_invariant
  · have a := rows _ _ (cover_step h i).2.2.1
    have b := rows _ _ (cover_step g i).2.2.1
    simp only [pair_freq e] at a
    unfold atStep Turns.sameMargins
    omega
  · obtain ⟨a,b,ne,h,_⟩ := e
    simpa [ne] using local_near h i

theorem lemma21_four {w v : Walk k 4} (h : cover w) (g : cover v) (e : unionMove w v) :
    atStep sign4 w = atStep sign4 v := by
  funext i
  have t : 3 ≤ (atStep stats w i).pos ↔ 3 ≤ (atStep stats v i).pos := by
    rcases e with p|⟨a,hv,_⟩
    · rw [pair_stats h g p]
    · exact Turns.flip_invariant _ _ (four_local (cover_step h i)) (four_local (cover_step g i))
        (by simpa using local_near hv i)
  exact decide_eq_decide.mpr t

theorem lemma21_six {w v : Walk k 6} (h : cover w) (g : cover v) (e : pair w v) :
    atStep kind6 w = atStep kind6 v := by
  funext i
  have a := congrFun (pair_stats h g e) i
  simp only [atStep] at a
  simp [atStep,kind6,a]

end
end SnarkCovers.Flower

/-! ## TurnsExact -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


def rotation4 (x y : Row 4) := ∀ u v : C, tally x y u v =
  (if v = turn u (sign4 x y) then 1 else 0) + (if u = dup x ∧ v = dup y then 1 else 0)
instance (x y : Row 4) : Decidable (rotation4 x y) := by unfold rotation4; infer_instance

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
theorem rotations4 : ∀ a b c d : C, good ![a,b,c,d] →
    (kids ![a,b,c,d]).all (fun y => decide (rotation4 ![a,b,c,d] y)) = true := by
  decide +kernel

theorem rotation_four {x y : Row 4} (h : step x y) : rotation4 x y := by
  have f := rotations4 (x 0) (x 1) (x 2) (x 3) (by rw [vector4]; exact h.1)
  rw [vector4] at f
  exact of_decide_eq_true (List.all_eq_true.mp f y ((step_kids x y).mpr h))

theorem diagonal {x y : Row n} (h : step x y) (u : C) : tally x y u u = 0 := by
  refine sum_eq_zero fun j _ => ite_eq_right ?_
  exact fun f => h.2.2.1 j (f.1.trans f.2.symm)

theorem rotation_six {x y : Row 6} (h : step x y) :
    ∃ p q : Nat, p + q = 2 ∧ (kind6 x y = if p = 0 then 2 else if p = 1 then 0 else 1) ∧
    ∀ u v : C, tally x y u v =
      (if v = turn u true then p else 0) + (if v = turn u false then q else 0) := by
  have r := six_local h
  have t := Turns.six_form _ r
  refine ⟨(stats x y).x,(stats x y).a,r.1,?_,?_⟩
  · unfold kind6; rw [t.2.2.2.2]; split_ifs <;> first | rfl | omega
  · have a : ∀ u : C, tally x y u (turn u true) = (stats x y).x := by
      intro u; fin_cases u
      · rfl
      · exact t.1.symm
      · exact (t.1.trans t.2.1).symm
    have b : ∀ u : C, tally x y u (turn u false) = (stats x y).a := by
      intro u; fin_cases u
      · rfl
      · exact t.2.2.1.symm
      · exact (t.2.2.1.trans t.2.2.2.1).symm
    intro u v
    have f : ∀ u v : C, v = u ∨ v = turn u true ∨ v = turn u false := by decide +kernel
    have g : ∀ u : C, u ≠ turn u true ∧ u ≠ turn u false ∧ turn u true ≠ turn u false := by decide +kernel
    rcases f u v with e|e|e
    · rw [e,diagonal h,ite_eq_right (g u).1,ite_eq_right (g u).2.1]
    · rw [e,a,ite_eq_left rfl,ite_eq_right (g u).2.2,add_zero]
    · rw [e,b,ite_eq_right (g u).2.2.symm,ite_eq_left rfl,zero_add]

end
end SnarkCovers.Flower

/-! ## Components -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


abbrev State (k n : Nat) := Finset (Walk k n)
abbrev Change (k n : Nat) := Walk k n → Walk k n → Prop
def adjacent (R : Change k n) (x y : State k n) :=
  x ≠ y ∧ ∃ w v, cover w ∧ cover v ∧ x = orbit w ∧ y = orbit v ∧ R w v
def component (R : Change k n) (x : State k n) := {y | Relation.EqvGen (adjacent R) x y}
def components (R : Change k n) (P : Walk k n → Prop) := (states P).image (component R)
def frozen (R : Change k n) (x : State k n) :=
  ∀ y, ¬ adjacent R x y ∧ ¬ adjacent R y x

variable {α : Type}
structure Invariant (R : Change k n) (f : Walk k n → α) : Prop where
  stable : ∀ w p, f (rename w p) = f w
  same : ∀ w v, cover w → cover v → R w v → f w = f v

theorem Invariant.orbit_image {R : Change k n} {f : Walk k n → α}
    (h : Invariant R f) (w : Walk k n) : (orbit w).image f = {f w} := by
  ext a
  simp only [orbit,mem_image,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩; exact h.stable _ _
  · rintro rfl; exact ⟨_,⟨Equiv.refl _,rfl⟩,h.stable _ _⟩

theorem Invariant.separates {R : Change k n} {f : Walk k n → α}
    (h : Invariant R f) {w v} (e : component R (orbit w) = component R (orbit v)) :
    f w = f v := by
  have aux {x y} (r : Relation.EqvGen (adjacent R) x y) : x.image f = y.image f := by
    induction r with
    | rel x y r =>
      obtain ⟨_,w,v,a,b,rfl,rfl,p⟩ := r
      rw [h.orbit_image,h.orbit_image,h.same w v a b p]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ a b => exact a.trans b
  have r : orbit v ∈ component R (orbit w) := by rw [e]; exact Relation.EqvGen.refl _
  simpa only [h.orbit_image,singleton_inj] using aux r

theorem Invariant.bound {R : Change k n} {f : Walk k n → α} (h : Invariant R f)
    (P : Walk k n → Prop) (s : Finset α) (hs : ∀ a ∈ s, ∃ w, P w ∧ f w = a) :
    s.card ≤ (components R P).card := by
  choose w hw using hs
  let g : ↥s → ↥(components R P) := fun a =>
    ⟨component R (orbit (w a a.property)),mem_image.mpr ⟨_,mem_image.mpr
      ⟨_,mem_filter.mpr ⟨mem_univ _,(hw a a.property).1⟩,rfl⟩,rfl⟩⟩
  refine card_le_card_of_injective (f:=g) fun a b e => Subtype.ext ?_
  exact (hw a a.property).2.symm.trans ((h.separates
    (w:=w a a.property) (v:=w b b.property) (congrArg Subtype.val e)).trans (hw b b.property).2)

theorem inv4 (k) : Invariant (k:=k) unionMove (atStep sign4) :=
  ⟨fun w p => by funext i; simp [atStep,rename,sign4],fun _ _ => lemma21_four⟩

theorem inv6 (k) : Invariant (k:=k) pair (atStep kind6) :=
  ⟨fun w p => by funext i; simp [atStep,rename,kind6],fun _ _ => lemma21_six⟩

def both (w : Walk k 4) := (signs (doubled w),atStep sign4 w)
theorem invPair (k) : Invariant (k:=k) pair both := by
  constructor
  · intro w p
    have e : doubled (rename w p) = doubled w := funext fun _ => dup_relabel _ _
    rw [both,both,e,(inv4 k).stable]
  · intro w v h g p
    have e : doubled w = doubled v := by funext i; simp [doubled,dup,pair_freq p]
    rw [both,both,e,lemma21_four h g (Or.inl p)]

theorem union_components (h : 5 ≤ k) :
    2^k ≤ (components (k:=k) unionMove cover).card := by
  rw [← word_card,← card_univ]
  apply (inv4 k).bound
  intro s _
  obtain ⟨d,p⟩ := every h false s
  simp only [Bool.false_eq_true,↓reduceIte] at p
  obtain ⟨w,g,_,e⟩ := p
  exact ⟨w,g,e⟩

theorem fibre_components (h : 5 ≤ k) (hk : k % 2 = 1) {m : Selection k} (hm : Perfect m) :
    5 * 2^(k-5) ≤ (components unionMove (fibre m)).card := by
  refine (many h true (signs (ports m))).trans ((inv4 k).bound _ _ ?_)
  intro s hs
  exact (fibre_iff hk hm s).mpr (by simpa [choicesFor] using hs)

theorem pair_components (h : 5 ≤ k) :
    5 * 2^(2*k-5) ≤ (components (k:=k) (n:=4) pair cover).card := by
  let s := univ.filter fun p : Word k × Word k => occurs p.1 p.2
  have ub : s.card ≤ (components (k:=k) (n:=4) pair cover).card := by
    refine (invPair k).bound _ s ?_
    rintro ⟨d,u⟩ hp
    obtain ⟨w,g,a,b⟩ := (mem_filter.mp hp).2
    exact ⟨w,g,Prod.ext a b⟩
  refine le_trans ?_ ub
  have e : s.card = ∑ d : Word k, (choicesFor true d).card := by
    unfold s
    rw [card_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun d _ => ?_
    simp [choicesFor]
  rw [e,show 2*k-5=k+(k-5) by omega,pow_add,← mul_assoc,mul_comm 5, mul_assoc,
    ← word_card k,← card_univ,← smul_eq_mul,← sum_const]
  exact sum_mono_nat _ fun d _ => many h true d

theorem six_components_lower (k) :
    (∑ r ∈ Icc 3 k, k.choose r * 2^(k-r)) ≤ (components (k:=k) (n:=6) pair cover).card
    ↔ (univ.filter (fun s : Fin k → C => 3 ≤ zeros s)).card ≤
      (components (k:=k) (n:=6) pair cover).card := by rw [eligible]

end
end SnarkCovers.Flower

/-! ## SixPaths -/
/-! Counting closed six-layer walks, first by prescribed word and then in total. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset Transfer
noncomputable section
open scoped Classical
variable {k : Nat}

def sixRule (s : Fin k → C) : Rule k 6 :=
  fun i x y => step x y ∧ kind6 x y = s i

theorem sixSound (s : Fin k → C) : Sound (sixRule s) := by
  refine ⟨fun _ _ _ h => h.1,?_,?_⟩
  · intro i p x y
    simp only [sixRule, step_relabel, kind6, stats_relabel]
  · intro i a x y _ _
    simp only [sixRule, step_shift, kind_shift]

theorem sixClosed (s : Fin k → C) (w : Walk k 6) :
    closed (sixRule s) w ↔ cover w ∧ atStep kind6 w = s := by
  constructor
  · intro h
    exact ⟨closed_cover (sixSound s) h, funext fun i => (h.2.2 i).2⟩
  · rintro ⟨h,rfl⟩
    exact ⟨h.1,h.2.1 _,fun i => ⟨cover_step h i,rfl⟩⟩

theorem start6_good : good start6 := by decide +kernel

theorem normal6 : normalized start6 := by
  refine ⟨start6_good,fun y h => ?_⟩
  have a : ∀ i, freq y i = 2 := h
  have b : ∀ i, freq start6 i = 2 := start6_good
  obtain ⟨p,hp⟩ := perm_of_freq y start6 (fun i => (a i).trans (b i).symm)
  exact ⟨p,0,by rw [hp]; funext j; simp [shift]⟩

private theorem pure_sum (x : Row 6) (hx : good x) (a : C) (ha : a ≠ 0) (v : V) :
    (∑ y : Row 6, if step x y ∧ kind6 x y = a then Six.atClass v (sixClass y) else 0) =
      Six.atClass v (sixClass x) := by
  rw [sum_eq_single (shift a x)]
  · rw [ite_eq_left ((six_pure x _ a hx ha).mpr rfl), six_shift x a hx]
  · intro y _ h
    exact ite_eq_right (fun q => h ((six_pure x y a hx ha).mp q))
  · simp

private theorem all_sum (x : Row 6) (hx : good x) (v : V) :
    (∑ y : Row 6, if step x y then Six.atClass v (sixClass y) else 0) =
      Six.atClass (step6 2 v) (sixClass x) := by
  let f (a : C) (y : Row 6) :=
    if step x y ∧ kind6 x y = a then Six.atClass v (sixClass y) else 0
  have split (y : Row 6) :
      (if step x y then Six.atClass v (sixClass y) else 0) = f 0 y + f 1 y + f 2 y := by
    by_cases hy : step x y
    · unfold f
      generalize kind6 x y = a
      fin_cases a <;> simp [hy]
    · simp [hy,f]
  have merge (i : Nat) :
      Six.atClass (step6 0 v) i + Six.atClass v i + Six.atClass v i = Six.atClass (step6 2 v) i := by
    match i with
    | 0 | 1 | 2 | 3 | _+4 => simp only [Six.atClass, step6]; omega
  simp only [split, sum_add_distrib]
  unfold f
  rw [six_mixed_sum x hx, pure_sum x hx 1 (by decide), pure_sum x hx 2 (by decide)]
  exact merge _

private theorem init6 (x : Row 6) (hx : good x) :
    (if terminalAt start6 x then 1 else 0) = Six.atClass terminal (sixClass x) := by
  have eq : terminalAt start6 x ↔ sixClass x = 0 := (six_terminal x hx).symm
  simp only [eq]
  generalize sixClass x = i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

/-- A pure position leaves the class unchanged. Each mixed position
contributes one application of the reduced matrix. -/
theorem dp6_word (s : Fin k → C) (x : Row 6) (hx : good x) :
    pathsTo (sixRule s) x (terminalAt start6) =
      Six.atClass (paths (step6 0) (zeros s)) (sixClass x) := by
  induction k generalizing x with
  | zero =>
    have h : zeros s = 0 := Nat.eq_zero_of_le_zero (zeros_le s)
    rw [paths_zero,h,paths]
    exact init6 x hx
  | succ k ih =>
    let t : Fin k → C := fun i => s i.succ
    let v := paths (step6 0) (zeros t)
    rw [paths_succ, zeros_succ]
    calc
      _ = ∑ y, if step x y ∧ kind6 x y = s 0 then Six.atClass v (sixClass y) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        by_cases h : step x y ∧ kind6 x y = s 0
        · rw [ite_eq_left (show sixRule s 0 x y from h), ite_eq_left h]
          exact ih t y h.1.2.1
        · rw [ite_eq_right (show ¬ sixRule s 0 x y from h), ite_eq_right h]
      _ = _ := by
        by_cases h : s 0 = 0
        · simp only [h, ↓reduceIte, Nat.one_add, paths]
          exact six_mixed_sum x hx v
        · rw [ite_eq_right h, zero_add]
          exact pure_sum x hx _ h v

/-- Summing over the three possible letters adds twice the identity
to the mixed transition matrix. -/
theorem dp6 (k : Nat) (x : Row 6) (hx : good x) :
    pathsTo (k := k) (fun _ => step) x (terminalAt start6) =
      Six.atClass (paths (step6 2) k) (sixClass x) := by
  induction k generalizing x with
  | zero => rw [paths_zero,paths]; exact init6 x hx
  | succ k ih =>
    rw [paths_succ, paths]
    refine Eq.trans ?_ (all_sum x hx (paths (step6 2) k))
    refine sum_congr rfl fun y _ => ?_
    by_cases h : step x y
    · rw [ite_eq_left h,ite_eq_left h]
      exact ih y h.2.1
    · rw [ite_eq_right h,ite_eq_right h]

private theorem remove_labels (r : Rule k 6) (hr : Sound r) (v : V)
    (h : pathsTo r start6 (terminalAt start6) = Six.atClass v (sixClass start6)) :
    (states (closed r)).card * 24 = v.e := by
  have a := normalization hr (by decide) normal6
  rw [starts6,ways,h,unlabel hr (by decide),show Nat.factorial 6 = 720 by decide,
    show Six.atClass v (sixClass start6) = v.e by rfl] at a
  omega

theorem six_word_count (s : Fin k → C) :
    (states (closed (sixRule s))).card * 24 = (paths (step6 0) (zeros s)).e :=
  remove_labels _ (sixSound s) _ (dp6_word _ _ start6_good)

theorem six_word_formula (s : Fin k → C) :
    720 * ((states (closed (sixRule s))).card : Int) =
      8^(zeros s) - 5*(-4)^(zeros s) - 5*2^(zeros s) + 9*(-2)^(zeros s) := by
  have h := six_word_count s
  have q := Transfer.mixed_count (zeros s)
  omega

theorem six_count (hk : 1 ≤ k) :
    720 * ((states (k:=k) (n:=6) cover).card : Int) = 10^k - 5*(-2)^k - 5*4^k := by
  have a := remove_labels _ (plain k 6) _ (dp6 k _ start6_good)
  have b := Transfer.six_count k hk
  rw [show (@cover k 6) = closed (fun _ => step) from funext fun w => propext (cover_iff w)]
  omega

end
end SnarkCovers.Flower

/-! ## SixResults -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


theorem six_possible (s : Fin k → C) :
    (∃ w : Walk k 6, cover w ∧ atStep kind6 w = s) ↔ 3 ≤ zeros s := by
  have a := six_word_count s
  have b := Transfer.mixed_criterion (zeros s)
  have c : 0 < (states (closed (sixRule s))).card ↔ 3 ≤ zeros s := by omega
  rw [← c,card_pos]
  simp only [states,Finset.Nonempty,mem_image,mem_filter,mem_univ,true_and,sixClosed]
  constructor
  · rintro ⟨w,h⟩; exact ⟨_,w,h,rfl⟩
  · rintro ⟨_,w,h,_⟩; exact ⟨w,h⟩

theorem six_components (k : Nat) :
    (∑ r ∈ Icc 3 k, k.choose r * 2^(k-r)) ≤ (components (k:=k) (n:=6) pair cover).card :=
  (six_components_lower k).mpr ((inv6 k).bound _ _
    (fun s hs => (six_possible s).mpr (mem_filter.mp hs).2))

theorem singleton_frozen (s : Fin k → C) (hs : zeros s = 3) :
    ∃ x, states (closed (sixRule s)) = {x} ∧ frozen pair x := by
  have a := six_word_count s
  rw [hs,show (Transfer.paths (Transfer.step6 0) 3).e = 24 by decide] at a
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (states (closed (sixRule s))).card = 1 by omega)
  have hw : x ∈ states (closed (sixRule s)) := by simp [hx]
  obtain ⟨w,goodw,rfl⟩ := mem_image.mp hw
  have ew := ((sixClosed s w).mp (mem_filter.mp goodw).2).2
  have aux {v} (g : cover v) (e : atStep kind6 v = atStep kind6 w) : orbit v = orbit w := by
    have hv : orbit v ∈ states (closed (sixRule s)) :=
      mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(sixClosed s v).mpr ⟨g,e.trans ew⟩⟩,rfl⟩
    simpa only [hx,mem_singleton] using hv
  have same {v : Walk k 6} (e : orbit w = orbit v) : atStep kind6 w = atStep kind6 v :=
    (inv6 k).separates (congrArg (component pair) e)
  refine ⟨orbit w,hx,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨ne,u,v,hu,hv,hu',rfl,p⟩
    exact ne (aux hv (((same hu').trans (lemma21_six hu hv p)).symm)).symm
  · rintro ⟨ne,u,v,hu,hv,rfl,hv',p⟩
    exact ne (aux hu ((lemma21_six hu hv p).trans (same hv').symm))

end
end SnarkCovers.Flower

/-! ## Incidence -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


theorem layers_injective : Function.Injective (@layers k n) := by
  intro w v e
  funext i j
  have h := congrArg ports (congrFun e j)
  simp only [layers,ports_edges] at h
  exact congrFun h i

-- M is an ordered family of actual edge incidence functions.
abbrev Family (k n : Nat) := Fin n → Selection k
def familyOrbit (m : Family k n) : Finset (Family k n) :=
  univ.image (fun p : Equiv.Perm (Fin n) => m ∘ p)
def toFamilies (s : State k n) := s.image layers
def rawStates (P : Family k n → Prop) := {t | ∃ m, P m ∧ familyOrbit m = t}

theorem family_orbit (w : Walk k n) : familyOrbit (layers w) = toFamilies (orbit w) := by
  unfold familyOrbit toFamilies orbit
  rw [image_image]; rfl

theorem in_states (P : Walk k n → Prop) (s : State k n) :
    s ∈ states P ↔ ∃ w, P w ∧ orbit w = s := by
  simp [states]

theorem convert_states (hk : k % 2 = 1) (p : Family k n → Prop) :
    ∀ t, t ∈ rawStates (fun m => graphCover m ∧ p m) ↔
      t ∈ (states (fun w => cover w ∧ p (layers w))).image toFamilies := by
  intro t
  constructor
  · rintro ⟨m,⟨g,h⟩,rfl⟩
    obtain ⟨w,hw,rfl⟩ := (graph_iff hk m).mp g
    exact mem_image.mpr ⟨orbit w,(in_states _ _).mpr
      ⟨w,⟨hw,h⟩,rfl⟩,(family_orbit w).symm⟩
  · intro e
    obtain ⟨s,hs,rfl⟩ := mem_image.mp e
    obtain ⟨w,⟨g,h⟩,rfl⟩ := (in_states _ _).mp hs
    exact ⟨layers w,⟨(graph_iff hk _).mpr ⟨_,g,rfl⟩,h⟩,family_orbit w⟩

def rawCovers (k n : Nat) := (states (k:=k) (n:=n) cover).image toFamilies

theorem raw_iff (hk : k % 2 = 1) (t : Finset (Family k n)) :
    t ∈ rawCovers k n ↔ ∃ m, graphCover m ∧ familyOrbit m = t := by
  have g := convert_states (n:=n) hk (fun _ => True) t
  simpa [rawStates,rawCovers] using g.symm

theorem raw_card (k n : Nat) : (rawCovers k n).card = (states (k:=k) (n:=n) cover).card := by
  rw [rawCovers]
  exact card_image_of_injective _ (Finset.image_injective layers_injective)

theorem theorem41 (hk : k % 2 = 1) (_h : 5 ≤ k) :
    24 * ((rawCovers k 4).card : Int) = 6^k - 3*4^k + 3*2^k := by
  rw [raw_card]; exact four_count (by omega)
theorem theorem42_total (hk : k % 2 = 1) (_h : 5 ≤ k) :
    720 * ((rawCovers k 6).card : Int) = 10^k - 5*(-2)^k - 5*4^k := by
  rw [raw_card]; exact six_count (by omega)

theorem nondisjoint (hk : k % 2 = 1) {m l : Selection k} (h : Perfect m) (g : Perfect l) :
    (∃ i a, m.link i a = true ∧ l.link i a = true) ∨
    ∃ i a, m.spoke i a = true ∧ l.spoke i a = true := by
  obtain ⟨u,hu,eu⟩ : ∃ u, legal u ∧ edges u = m := ⟨_,decode m hk h⟩
  obtain ⟨v,hv,ev⟩ : ∃ v, legal v ∧ edges v = l := ⟨_,decode l hk g⟩
  subst m l
  by_contra! hx
  refine intersect u v hu hv ?_ ?_
  · intro i e
    have t := hx.1 i (u i) (by simp [edges,pulse])
    simp [edges,pulse,e] at t
  · intro i e
    have t := hx.2 i (third (u i.castSucc) (u i.succ)) (by simp [edges,pulse])
    simp [edges,pulse,e] at t

end
end SnarkCovers.Flower

/-! ## Checks -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


theorem flip_changes {w v : Walk k 4} (h : flip w v) :
    linkMultiplicity (layers w) ≠ linkMultiplicity (layers v) ∨
    spokeMultiplicity (layers w) ≠ spokeMultiplicity (layers v) := by
  obtain ⟨a,p,⟨e,he⟩,_⟩ := h
  have outsideEq (j : Fin 4) (hj : j ≠ a) : layers w j = layers v j :=
    congrArg edges (p j (by simpa))
  have q (f : Fin 4 → Bool) (g : Fin 4 → Bool) (eq : ∀ j, j ≠ a → f j = g j)
      (hs : (∑ j, (f j).toNat) = ∑ j, (g j).toNat) : f a = g a := by
    rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ (mem_univ a)] at hs
    have t : (∑ j ∈ univ.erase a, (f j).toNat) = ∑ j ∈ univ.erase a, (g j).toNat :=
      sum_congr rfl fun j hj => congrArg Bool.toNat (eq j (mem_erase.mp hj).1)
    rw [t] at hs
    exact (show ∀ u v : Bool, u.toNat = v.toNat → u = v by decide) _ _ (Nat.add_right_cancel hs)
  by_contra! h
  apply he
  unfold used
  split
  · exact q (fun j => (layers w j).spoke e.1 e.2.2) (fun j => (layers v j).spoke e.1 e.2.2)
      (fun j hj => by rw [outsideEq j hj]) (congrFun (congrFun h.2 _) _)
  · exact q (fun j => (layers w j).link e.1.castSucc e.2.2)
      (fun j => (layers v j).link e.1.castSucc e.2.2)
      (fun j hj => by rw [outsideEq j hj]) (congrFun (congrFun h.1 _) _)

def exampleWalk : Walk 5 4 :=
  ![![0,0,2,1],![1,2,1,0],![2,0,0,1],![1,1,2,0],![2,2,0,1],![0,0,1,2]]

theorem example5 : cover exampleWalk ∧ doubled exampleWalk = ![0,1,0,1,2,0] ∧
    signs (doubled exampleWalk) = ![true,false,true,true,true] ∧
    atStep sign4 exampleWalk = ![false,true,false,true,true] ∧
    contactCondition (signs (doubled exampleWalk)) (atStep sign4 exampleWalk) := by
  have h : cover exampleWalk := by unfold cover; decide +kernel
  refine ⟨h,?_,?_,?_,(contact _ _).mp ((closure _ _).mp ⟨_,h,rfl,rfl⟩)⟩ <;> decide +kernel

end
end SnarkCovers.Flower
