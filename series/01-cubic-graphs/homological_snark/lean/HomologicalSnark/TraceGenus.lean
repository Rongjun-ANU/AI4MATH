import HomologicalSnark.RotationGenus
import HomologicalSnark.RotationSingular

/-! The genus of the traced orientable rotations. The vertex and face counts
are derived from the cycles of the turn and face permutations.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open Equiv Equiv.Perm
open scoped Classical
noncomputable section
namespace HomologicalSnark.TraceGenus
open Rotations RotationCensus Singular.OrientedPolygons Singular.Rotation
open RotationGenus (Orbits faceTurn genus walks)

abbrev Flag := Fin 27 × Fin 2
abbrev Vertex := Fin 18
abbrev Turn := Equiv.Perm Flag

def rev := reverseDart (Fin 27)

theorem rev_at (s : Flag) : rev s = (s.1, 1 - s.2) := by
  obtain ⟨e,i⟩ := s
  fin_cases i <;> rfl

@[simp] theorem rev_rev (s : Flag) : rev (rev s) = s := by
  obtain ⟨e,i⟩ := s
  fin_cases i <;> rfl


theorem invariant {D F : Type} [Fintype D] {t : Perm D} {f : D → F}
    (step : ∀ x, f (t x) = f x) {x y} (same : t.SameCycle x y) : f x = f y := by
  obtain ⟨n,_,rfl⟩ := same.exists_pow_eq'
  clear same
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,step]
    exact ih (by omega)

theorem count {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] (t : Perm D)
    (f : D → F) (onto : Function.Surjective f) (step : ∀ s, f (t s) = f s)
    (all : ∀ x y, f x = f y → t.SameCycle x y) :
    Fintype.card (Orbits t) = Fintype.card F := by
  choose p hp using onto
  let u (i) := RotationGenus.label t (p i)
  have inj : Function.Injective u := by
    intro i j eq
    have h := invariant step ((RotationGenus.label_iff t _ _).mp eq)
    rw [hp,hp] at h
    exact h
  have sur : Function.Surjective u := by
    intro i
    obtain ⟨x,rfl⟩ := RotationGenus.label_surjective t i
    exact ⟨f x,(RotationGenus.label_iff t _ _).mpr (all _ _ (hp _))⟩
  exact (Fintype.card_congr (Equiv.ofBijective u ⟨inj,sur⟩)).symm

theorem same_face_cycle {F : Type} (S : SideLists (Fin 27) F) (x y)
    (eq : Singular.OrientedPolygons.label S x = Singular.OrientedPolygons.label S y) : (successor S).SameCycle x y := by
  have go (f) (i j : Fin (S.length f)) :
      (successor S).SameCycle (S.side ⟨f,i⟩) (S.side ⟨f,j⟩) := by
    have h (k : Fin (S.length f)) :
        (successor S).SameCycle (S.side ⟨f,⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩⟩)
          (S.side ⟨f,k⟩) := by
      obtain ⟨n,hn⟩ := k
      induction n with
      | zero => exact SameCycle.rfl
      | succ n ih =>
        let v : Fin (S.length f) := ⟨n,by omega⟩
        have step : successor S (S.side ⟨f,v⟩) = S.side ⟨f,⟨n+1,hn⟩⟩ := by
          have a : finRotate _ v = ⟨n+1,hn⟩ := by
            apply Fin.ext
            let _ := v.neZero
            rw [finRotate_apply]
            simp [v,Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt hn]
          simp [successor,a]
        rw [← step]
        exact sameCycle_apply_right.mpr (ih v.isLt)
    exact (h i).symm.trans (h j)
  obtain ⟨⟨f,i⟩,rfl⟩ := S.side.surjective x
  obtain ⟨⟨g,j⟩,rfl⟩ := S.side.surjective y
  simp only [Singular.OrientedPolygons.label,Equiv.symm_apply_apply] at eq
  subst g
  exact go _ i j

def turns (w : Rotations.Rotation) {es} (len : es.length = 27) (h : w.Traces es) : Turn :=
  successor (scheme w len h) * rev

theorem face_count (w : Rotations.Rotation) {es} (len : es.length = 27) (h : w.Traces es) :
    Fintype.card (Orbits (faceTurn (turns w len h))) = w.faces.length := by
  let S := scheme w len h
  have eq : faceTurn (turns w len h) = successor S := by
    ext s : 1
    change successor S (rev (rev s)) = successor S s
    rw [rev_rev]
  rw [eq]
  refine Eq.trans ?_ (Fintype.card_fin w.faces.length)
  apply count _ (Singular.OrientedPolygons.label S) _ (same_face S) (same_face_cycle S)
  intro i
  have pos : 0 < S.length i := by
    have cl := h.2.2.2 _ (List.getElem_mem i.isLt)
    change 0 < w.faces[i.val].length
    by_contra! hz
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
    rw [he] at cl
    contradiction
  exact ⟨S.side ⟨i,⟨0,pos⟩⟩,by simp [Singular.OrientedPolygons.label]⟩

def firstAt (s : Flag) : Vertex := firstIncidence.ends s.1 s.2
def secondAt (s : Flag) : Vertex := secondIncidence.ends s.1 s.2

def level : Vertex → ℕ := ![0,4,3,2,1,1,3,2,2,2,3,2,1,4,3,3,3,2]

def rootPaths (atV : Flag → Vertex) (edge : Vertex → Fin 27) : Prop :=
  ∀ v : Vertex, v ≠ 0 → ∃ i : Fin 2,
    atV (edge v,i) = v ∧ level (atV (rev (edge v,i))) < level v

def triples (atV : Flag → Vertex) := ∀ v, (Finset.univ.filter fun s => atV s = v).card = 3

theorem first_frame : triples firstAt ∧ ∃ e, rootPaths firstAt e := by
  refine ⟨?_,![0,0,1,2,3,8,5,4,7,12,13,14,23,15,17,16,21,22],?_⟩
  · unfold triples; decide +kernel
  · unfold rootPaths; decide +kernel

theorem second_frame : triples secondAt ∧ ∃ e, rootPaths secondAt e := by
  refine ⟨?_,![0,0,10,1,2,8,5,3,7,12,13,14,23,15,17,16,21,22],?_⟩
  · unfold triples; decide +kernel
  · unfold rootPaths; decide +kernel


def Cubic (atV : Flag → Vertex) (t : Turn) : Prop :=
  (∀ s, atV (t s) = atV s) ∧ ∀ s, t s ≠ s

theorem all_three {atV : Flag → Vertex} (size : triples atV) {t : Turn}
    (c : Cubic atV t) {x y : Flag} (eq : atV x = atV y) :
    x = y ∨ t x = y ∨ t y = x := by
  by_contra! h
  let T := Finset.univ.filter fun s => atV s = atV x
  have sub : ({x,y,t x,t y} : Finset Flag) ⊆ T := by
    simp [T,Finset.insert_subset_iff,c.1,eq]
  have card : ({x,y,t x,t y} : Finset Flag).card = 4 := by
    have neq := c.2 x
    have other := c.2 y
    have d := t.injective.ne h.1
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp only [Finset.mem_insert,Finset.mem_singleton] <;> grind
  have count := Finset.card_le_card sub
  have s : T.card = 3 := size _
  omega

theorem at_cycle {atV : Flag → Vertex} (size : triples atV) {t : Turn}
    (c : Cubic atV t) (x y : Flag) (eq : atV x = atV y) : t.SameCycle x y := by
  rcases all_three size c eq with rfl|h|h
  · exact SameCycle.rfl
  · rw [← h]; exact sameCycle_apply_right.mpr SameCycle.rfl
  · rw [← h]; exact sameCycle_apply_left.mpr SameCycle.rfl

theorem onto_vertices {atV : Flag → Vertex} (size : triples atV) : Function.Surjective atV := by
  intro v
  obtain ⟨s,hs⟩ := Finset.card_pos.mp ((show 0 < 3 by decide).trans_eq (size v).symm)
  exact ⟨s,(Finset.mem_filter.mp hs).2⟩

theorem connected {atV : Flag → Vertex} (frame : triples atV ∧ ∃ e, rootPaths atV e)
    {t : Turn} (c : Cubic atV t) : RotationGenus.Connected t := by
  obtain ⟨size,edge,tree⟩ := frame
  obtain ⟨s,hs⟩ := onto_vertices size 0
  intro u ht hr a b
  have same (x y) (he : atV x = atV y) := invariant ht (at_cycle size c x y he)
  have root (n : ℕ) (x : Flag) (le : level (atV x) ≤ n) : u x = u s := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases h : atV x = 0
      · exact same _ _ (h.trans hs.symm)
      obtain ⟨i,hv,down⟩ := tree (atV x) h
      let y := (edge (atV x),i)
      exact (same x y hv.symm).trans ((hr y).symm.trans
        (ih _ (down.trans_le le) (rev y) le_rfl))
  exact (root _ a le_rfl).trans (root _ b le_rfl).symm

theorem census_equation {atV : Flag → Vertex} (frame : triples atV ∧ ∃ e, rootPaths atV e)
    (w : Rotations.Rotation) {es} (len : es.length = 27) (h : w.Traces es)
    (c : Cubic atV (turns w len h)) :
    2 * genus (turns w len h) + w.faces.length = 11 ∧
    Module.finrank CellularBetti.K (walks (turns w len h)).H₁ = 2 * genus (turns w len h) := by
  have vert := count _ _ (onto_vertices frame.1) c.1 (at_cycle frame.1 c)
  obtain ⟨beta,eq⟩ := RotationGenus.genus_count _ (connected frame c)
  rw [vert,face_count,Fintype.card_fin,Fintype.card_fin] at eq
  exact ⟨by omega,beta.symm⟩

def localRule (es : Edges) (atV : Flag → Vertex) (s : Flag) :=
  let d := dartCode (rev s)
  target es[d/2]! d = (atV s).val ∧
    nextDart es 0 d ≠ some (dartCode s) ∧
    nextDart es (BitVec.allOnes 17) d ≠ some (dartCode s) ∧
    (atV s ≠ 0 → nextDart es 0 d ≠ nextDart es (BitVec.allOnes 17) d)

private instance (es atV s) : Decidable (localRule es atV s) := by
  unfold localRule
  dsimp only
  infer_instance

set_option maxHeartbeats 1000000 in
theorem first_rule : ∀ s, localRule (blanusaEdges 7 9) firstAt s := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem second_rule : ∀ s, localRule (blanusaEdges 2 3) secondAt s := by decide +kernel

theorem chosen {es : Edges} {atV} (rule : ∀ s, localRule es atV s)
    (w : Rotations.Rotation) (len : es.length = 27) (h : w.Traces es) (s : Flag) :
    some (dartCode (turns w len h s)) =
      if reversed w.bits (atV s).val then nextDart es (BitVec.allOnes 17) (dartCode (rev s))
      else nextDart es 0 (dartCode (rev s)) := by
  let d := dartCode (rev s)
  have small : d < 2 * es.length := by
    rw [len]
    have := (rev s).1.isLt
    have := (rev s).2.isLt
    unfold d dartCode
    omega
  have bound : d/2 < es.length := by omega
  have entry : (moves es)[d]? =
      some ⟨target es[d/2]! d,nextDart es 0 d,nextDart es (BitVec.allOnes 17) d⟩ := by
    simp [moves,small]
  change some (dartCode (successor (scheme w len h) (rev s))) = _
  rw [← successor_follows_trace,← advance_correct es w.bits small]
  have loc : target es[d/2]! d = (atV s).val := (rule s).1
  simp only [advance,entry,bind,Option.bind,loc]
  rfl

theorem is_cubic {es : Edges} {atV} (rule : ∀ s, localRule es atV s)
    (w : Rotations.Rotation) (len : es.length = 27) (h : w.Traces es)
    (corners : ∀ s, atV (successor (scheme w len h) s) = atV (rev s)) :
    Cubic atV (turns w len h) := by
  refine ⟨fun s => (corners (rev s)).trans (congrArg atV (rev_rev _)),fun s eq => ?_⟩
  have check := chosen rule w len h s
  rw [eq] at check
  split at check
  · exact (rule s).2.2.1 check.symm
  · exact (rule s).2.1 check.symm

theorem first_cubic (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 7 9)) :
    Cubic firstAt (turns w rfl h) := by
  apply is_cubic first_rule
  intro s
  rw [rev_at]
  exact first_corners w h s

theorem second_cubic (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 2 3)) :
    Cubic secondAt (turns w rfl h) := by
  apply is_cubic second_rule
  intro s
  rw [rev_at]
  exact second_corners w h s


theorem first_count (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 7 9)) :
    2 * genus (turns w rfl h) + w.faces.length = 11 ∧
    Module.finrank CellularBetti.K (walks (turns w rfl h)).H₁ = 2 * genus (turns w rfl h) :=
  census_equation first_frame w rfl h (first_cubic w h)

theorem second_count (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 2 3)) :
    2 * genus (turns w rfl h) + w.faces.length = 11 ∧
    Module.finrank CellularBetti.K (walks (turns w rfl h)).H₁ = 2 * genus (turns w rfl h) :=
  census_equation second_frame w rfl h (second_cubic w h)

theorem explicit_genera :
    genus (turns first rfl first_rotation.1) = 3 ∧ genus (turns second rfl second_rotation.1) = 4 := by
  have a := (first_count first first_rotation.1).1
  have b := (second_count second second_rotation.1).1
  have := first_rotation.2.1
  have hs := second_rotation.2.1
  omega

theorem no_two {atV} (size : triples atV) {t} (c : Cubic atV t) (x) : t (t x) ≠ x := by
  have small : ({x,t x} : Finset Flag).card < (Finset.univ.filter fun v => atV v = atV x).card := by
    rw [size]
    have := Finset.card_insert_le x {t x}
    rw [Finset.card_singleton] at this
    omega
  obtain ⟨y,hy,out⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
  intro two
  rcases all_three size c (Finset.mem_filter.mp hy).2 with h|h|h
  · exact out.1 h
  · exact out.2 (t.injective (h.trans two.symm))
  · exact out.2 h.symm

theorem turn_agree {atV} (size : triples atV) {t u} (c : Cubic atV t) (d : Cubic atV u)
    {x y} (agree : t x = u x) (same : atV x = atV y) : t y = u y := by
  have step (a) (ea : t a = u a) : t (t a) = u (t a) := by
    rcases all_three size c ((d.1 (t a)).symm) with h|h|h
    · exact False.elim (d.2 _ h.symm)
    · exact h
    · have ha : u (t a) = a := t.injective h
      exact False.elim (no_two size d a (by rwa [← ea]))
  rcases all_three size c same with h|h|h
  · exact h ▸ agree
  · exact h ▸ step _ agree
  · have b := step _ agree
    have eq : t (t x) = y := by
      rcases all_three size c ((c.1 x).trans same) with a|a|a
      · exact False.elim (no_two size c x ((congrArg t a).trans h))
      · exact a
      · exact False.elim (c.2 x (a.symm.trans h))
    exact eq ▸ step _ b

theorem inverse_cubic {atV} {t} (c : Cubic atV t) : Cubic atV t⁻¹ := by
  constructor
  · intro s
    simpa using (c.1 (t⁻¹ s)).symm
  intro s eq
  exact c.2 s (by simpa using congrArg t eq.symm)

theorem trace_bits (ms) (b) : (trace ms b).bits = b := rfl

/-- Encode the sign at every vertex except vertex zero, where the reference
orientation is fixed. -/
def pack (f : Vertex → Bool) : Bits :=
  BitVec.cast (by simp) (BitVec.ofBoolListLE (List.ofFn fun i : Fin 17 => f i.succ))

theorem packed (f : Vertex → Bool) (zero : f 0 = false) (v : Vertex) :
    reversed (pack f) v.val = f v := by
  cases v using Fin.cases with
  | zero => simp [reversed,zero]
  | succ i =>
    have h : i.val < (List.ofFn fun j : Fin 17 => f j.succ).length := by simp
    simp only [reversed,Fin.val_succ,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
      pack,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h,Option.getD_some,List.getElem_ofFn]

variable {es : Edges} {atV : Flag → Vertex}

def tabTurn (len : es.length = 27) (valid : ∀ b, (trace (moves es) b).Traces es) (b : Bits) :=
  turns (trace (moves es) b) len (valid b)

theorem sign_test (rule : ∀ s, localRule es atV s)
    (len : es.length = 27) (valid : ∀ b, (trace (moves es) b).Traces es) (b : Bits) (s) :
    tabTurn len valid b s = tabTurn len valid 0 s ↔ reversed b (atV s).val = false := by
  have hb := chosen rule _ len (valid b) s
  have zero := chosen rule _ len (valid 0) s
  rw [trace_bits] at hb zero
  have zero' : reversed 0 (atV s).val = false := by simp [reversed]
  simp only [zero',Bool.false_eq_true,if_false] at zero
  by_cases h : reversed b (atV s).val = true
  · rw [if_pos h] at hb
    have nz : atV s ≠ 0 := by intro eq; simp [eq,reversed] at h
    refine ⟨fun eq => False.elim ((rule s).2.2.2 nz ?_),by simp [h]⟩
    exact (zero.symm.trans (congrArg (fun v => some (dartCode v)) eq.symm)).trans hb
  · rw [if_neg h] at hb
    have he := Option.some.inj (hb.trans zero.symm)
    exact ⟨fun _ => Bool.eq_false_iff.mpr h,fun _ => by
      simpa only [decode_code,tabTurn] using! congrArg dartOfCode he⟩

theorem sign_injective (size : triples atV) (vis : Bits → Turn)
    (sgn : ∀ b s, vis b s = vis 0 s ↔ reversed b (atV s).val = false) :
    Function.Injective vis := by
  intro b c eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨s,hs⟩ := onto_vertices size (Fin.succ ⟨i,hi⟩)
  have p := (sgn b s).symm
  rw [eq,sgn,hs] at p
  simp [reversed] at p
  exact p

theorem representative (size : triples atV) (vis : Bits → Turn)
    (sgn : ∀ b s, vis b s = vis 0 s ↔ reversed b (atV s).val = false)
    (ok : ∀ b, Cubic atV (vis b)) (t : Turn) (c : Cubic atV t) :
    ∃! b, vis b = t ∨ vis b = t⁻¹ := by
  choose p hp using onto_vertices size
  let r := vis 0
  have forced (b) : vis b (p 0) = r (p 0) := by
    apply (sgn _ _).mpr
    simp [hp,reversed]
  have normalize (a : Turn) (ha : Cubic atV a) (h : a (p 0) = r (p 0)) :
      ∃ b, vis b = a := by
    let f (v : Vertex) := decide (a (p v) ≠ r (p v))
    have hz : f 0 = false := by simp [f,h]
    refine ⟨pack f,?_⟩
    ext s : 1
    let x := p (atV s)
    apply turn_agree size (ok _) ha (x := x) _ (hp _)
    have eq : vis (pack f) x = r x ↔ a x = r x := by
      rw [sgn,packed f hz]
      simp [f,x,hp,r]
    by_cases h' : a x = r x
    · exact (eq.mpr h').trans h'.symm
    have other (u : Turn) (cu : Cubic atV u) (ne : u x ≠ r x) : r (u x) = x := by
      rcases all_three size (ok 0) (cu.1 x).symm with e|e|e
      · exact False.elim (cu.2 x e.symm)
      · exact False.elim (ne e.symm)
      exact e
    exact r.injective ((other _ (ok _) (mt eq.mp h')).trans (other _ ha h').symm)
  have found : ∃ b, vis b = t ∨ vis b = t⁻¹ := by
    rcases all_three size c ((ok 0).1 (p 0)).symm with e|e|e
    · exact False.elim ((ok 0).2 _ e.symm)
    · obtain ⟨b,hb⟩ := normalize _ c e
      exact ⟨b,.inl hb⟩
    · obtain ⟨b,hb⟩ := normalize _ (inverse_cubic c) (by simpa [r] using congrArg (fun s => t⁻¹ s) e.symm)
      exact ⟨b,.inr hb⟩
  obtain ⟨b,hb⟩ := found
  refine ⟨b,hb,?_⟩
  intro i hi
  apply sign_injective size _ sgn
  have no (i b) (a : vis i = t) (d : vis b = t⁻¹) : False := by
    have e := (forced i).trans (forced b).symm
    rw [a,d] at e
    apply no_two size c (p 0)
    rw [e]; simp
  rcases hi with h|h <;> rcases hb with k|k
  · exact h.trans k.symm
  · exact (no _ _ h k).elim
  · exact (no _ _ k h).elim
  · exact h.trans k.symm

theorem tab_injective (rule : ∀ s, localRule es atV s) (size : triples atV)
    (len : es.length = 27) (valid : ∀ b, (trace (moves es) b).Traces es) :
    Function.Injective (tabTurn len valid) :=
  sign_injective size _ (sign_test rule len valid)

theorem exhaust (rule : ∀ s, localRule es atV s) (size : triples atV)
    (len : es.length = 27) (valid : ∀ b, (trace (moves es) b).Traces es)
    (ok : ∀ b, Cubic atV (tabTurn len valid b)) (t : Turn) (c : Cubic atV t) :
    ∃! b, tabTurn len valid b = t ∨ tabTurn len valid b = t⁻¹ :=
  representative size _ (sign_test rule len valid) ok t c

theorem first_exhaust (valid : ∀ b, (trace (moves (blanusaEdges 7 9)) b).Traces (blanusaEdges 7 9))
    (t : Turn) (c : Cubic firstAt t) :
    ∃! b, tabTurn rfl valid b = t ∨ tabTurn rfl valid b = t⁻¹ :=
  exhaust first_rule first_frame.1 rfl valid (fun b => first_cubic _ (valid b)) t c

theorem second_exhaust (valid : ∀ b, (trace (moves (blanusaEdges 2 3)) b).Traces (blanusaEdges 2 3))
    (t : Turn) (c : Cubic secondAt t) :
    ∃! b, tabTurn rfl valid b = t ∨ tabTurn rfl valid b = t⁻¹ :=
  exhaust second_rule second_frame.1 rfl valid (fun b => second_cubic _ (valid b)) t c

theorem face_inverse (t : Turn) :
    Fintype.card (Orbits (faceTurn t⁻¹)) = Fintype.card (Orbits (faceTurn t)) := by
  have step (u : Turn) (x : Flag) :
      RotationGenus.label (faceTurn u) (rev (faceTurn u⁻¹ x)) =
        RotationGenus.label (faceTurn u) (rev x) := by
    apply (RotationGenus.label_iff _ _ _).mpr
    apply sameCycle_apply_left.mp
    have h : faceTurn u (rev (faceTurn u⁻¹ x)) = rev x := by
      change u (rev (rev (u⁻¹ (rev x)))) = _
      simp
    rw [h]
  apply count _ (fun x => RotationGenus.label (faceTurn t) (rev x)) _ (step t)
  · intro x y eq
    have s (z : Flag) :
        RotationGenus.label (faceTurn t⁻¹) (rev (faceTurn t z)) =
          RotationGenus.label (faceTurn t⁻¹) (rev z) := by simpa only [inv_inv] using step t⁻¹ z
    apply (RotationGenus.label_iff _ _ _).mp
    simpa only [rev_rev] using invariant (f := fun z => RotationGenus.label (faceTurn t⁻¹) (rev z))
      s ((RotationGenus.label_iff _ _ _).mp eq)
  · intro z
    obtain ⟨x,rfl⟩ := RotationGenus.label_surjective _ z
    exact ⟨rev x, by simp⟩

theorem genus_inverse (frame : triples atV ∧ ∃ e, rootPaths atV e)
    {t : Turn} (c : Cubic atV t) : genus t⁻¹ = genus t := by
  have vert := count _ _ (onto_vertices frame.1) c.1 (at_cycle frame.1 c)
  have ci := inverse_cubic c
  have vert' := count _ _ (onto_vertices frame.1) ci.1 (at_cycle frame.1 ci)
  have eq := (RotationGenus.genus_count _ (connected frame c)).2
  have eq' := (RotationGenus.genus_count _ (connected frame ci)).2
  rw [face_inverse,vert'] at eq'
  rw [vert] at eq
  omega

variable {G : Presentation 27} (J : Singular.Incidence G) (len : es.length = 27)
  (valid : ∀ b, (trace (moves es) b).Traces es)

/-- The count uses the genus of the turn permutation and the singular classes
of the actual graph drawing in the glued polygons. -/
def atGenus (g i : Nat) : Bool :=
  decide (genus (tabTurn len valid (BitVec.ofNat 17 i)) = g)

def goodGenus (g i : Nat) : Bool :=
  decide (genus (tabTurn len valid (BitVec.ofNat 17 i)) = g ∧
    SumFree J _ len (valid (BitVec.ofNat 17 i)))

def realized (g : Nat) : Prop :=
  ∃ b, genus (tabTurn len valid b) = g ∧ SumFree J _ len (valid b)

variable (euler : ∀ b, 2 * genus (tabTurn len valid b) + (trace (moves es) b).faces.length = 11)

include euler in
theorem genus_row (g f : Nat) (eq : 2*g + f = 11) :
    ((assignments 17).countP (atGenus len valid g), (assignments 17).countP (goodGenus J len valid g)) =
    ((assignments 17).countP (atFaces (moves es) f), (assignments 17).countP (successAt J es len valid f)) := by
  have same (b) : genus (tabTurn len valid b) = g ↔ (trace (moves es) b).faces.length = f := by
    have := euler b
    omega
  have card : atGenus len valid g = atFaces (moves es) f := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [atGenus,atFaces,decide_eq_true_eq,same]
  have sf : goodGenus J len valid g = successAt J es len valid f := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [goodGenus,successAt,decide_eq_true_eq,same]
  rw [card,sf]

include euler in
theorem genus_iff (g : Nat) : realized J len valid g ↔
    ∃ f, 2*g+f = 11 ∧ SupportsFaces J es len valid f := by
  constructor
  · rintro ⟨b,rfl,sf⟩
    exact ⟨_,euler b,b,rfl,sf⟩
  · rintro ⟨f,eq,b,rfl,sf⟩
    have := euler b
    exact ⟨b,by omega,sf⟩

open Presentation Singular

/-- A dual cut is an edge vector obtained from a Boolean value constant
along each cycle of the face permutation. -/
def DartCut (t : Turn) (x : BitVec 27) :=
  ∃ u : Flag → Bool, (∀ s, u (faceTurn t s) = u s) ∧
    ∀ e : Fin 27, x.getLsbD e.val = (u (e,0) ^^ u (e,1))

theorem cut_inverse (t : Turn) (x) : DartCut t⁻¹ x ↔ DartCut t x := by
  have go (a : Turn) : DartCut a x → DartCut a⁻¹ x := by
    rintro ⟨u,h,hu⟩
    refine ⟨fun s => u (rev s),?_,?_⟩
    · intro s
      have eq : faceTurn a (rev (faceTurn a⁻¹ s)) = rev s := by
        change a (rev (rev (a⁻¹ (rev s)))) = rev s
        simp
      exact (h _).symm.trans (congrArg u eq)
    · intro e
      change _ = (u (e,1) ^^ u (e,0))
      rw [hu,Bool.xor_comm]
  exact ⟨by simpa only [inv_inv] using go t⁻¹,go t⟩

theorem dart_kernel (w : Rotations.Rotation) (h : w.Traces es) (x : G.Cycle) :
    factorClass (drawing J (scheme w len h)) x = 0 ↔ DartCut (turns w len h) x.val := by
  rw [kernel_iff_cut]
  let S := scheme w len h
  have eq : faceTurn (turns w len h) = successor S := by
    ext s : 1
    change successor S (rev (rev s)) = successor S s
    rw [rev_rev]
  unfold DartCut
  rw [eq]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨fun s => u (OrientedPolygons.label S s),fun s => congrArg u (same_face S s),hu⟩
  · rintro ⟨u,step,hu⟩
    let f := OrientedPolygons.label S
    let v (i) := decide (∃ s, f s = i ∧ u s = true)
    have agree (s) : v (f s) = u s := by
      apply Bool.eq_iff_iff.mpr
      simp only [v,decide_eq_true_eq]
      exact ⟨fun ⟨t,eq,ht⟩ => (invariant step (same_face_cycle S _ _ eq)).symm.trans ht,
        fun hs => ⟨s,rfl,hs⟩⟩
    refine ⟨v,fun e => ?_⟩
    change _ = (v (f (e,0)) ^^ v (f (e,1)))
    rw [agree,agree]
    exact hu e

/-- The property tested on an arbitrary permutation of the labelled darts. -/
def TurnFree (H : Presentation 27) (t : Turn) :=
  ∀ a b c : H.Cycle, H.Factor a.val → H.Factor b.val → H.Factor c.val →
    ¬ DartCut t (cycleSum (cycleSum a b) c).val

theorem free_inverse (H : Presentation 27) (t : Turn) : TurnFree H t⁻¹ ↔ TurnFree H t := by
  simp only [TurnFree,cut_inverse]

theorem free_iff (w : Rotations.Rotation) (h : w.Traces es) :
    TurnFree G (turns w len h) ↔ SumFree J w len h := by
  let P := drawing J (scheme w len h)
  have eq (a b c : G.Cycle) :
      DartCut (turns w len h) (cycleSum (cycleSum a b) c).val ↔
        factorClass P a + factorClass P b = factorClass P c := by
    rw [← dart_kernel J len w h, factorClass_add, factorClass_add]
    exact ⟨fun h => (eq_neg_of_add_eq_zero_left h).trans (neg_eq_of_add_eq_zero_left (add_self_mod_two _)),
      fun h => h ▸ add_self_mod_two _⟩
  unfold TurnFree SumFree
  simp only [eq,P,ne_eq]

def SupportsRotation (H : Presentation 27) (atV : Flag → Vertex) (g : Nat) :=
  ∃ t : Turn, Cubic atV t ∧ genus t = g ∧ TurnFree H t

theorem all_iff (frame : triples atV ∧ ∃ e, rootPaths atV e)
    (rule : ∀ s, localRule es atV s) (ok : ∀ b, Cubic atV (tabTurn len valid b)) (g : Nat) :
    SupportsRotation G atV g ↔ realized J len valid g := by
  constructor
  · rintro ⟨t,c,hg,sf⟩
    obtain ⟨b,h,_⟩ := exhaust rule frame.1 len valid ok t c
    refine ⟨b,?_,(free_iff J len _ (valid b)).mp ?_⟩
    · rcases h with h|h
      · rw [h,hg]
      rw [h,genus_inverse frame c,hg]
    · change TurnFree G (tabTurn len valid b)
      rcases h with h|h
      · rwa [h]
      rwa [h,free_inverse]
  · rintro ⟨b,hg,sf⟩
    exact ⟨_,ok b,hg,(free_iff J len _ (valid b)).mpr sf⟩

theorem explicit_rotations :
    SupportsRotation blanusaOne firstAt 3 ∧ SupportsRotation blanusaTwo secondAt 4 :=
  ⟨⟨_,first_cubic _ first_rotation.1,explicit_genera.1,
      (free_iff firstIncidence rfl _ first_rotation.1).mpr first_sum_free⟩,
    ⟨_,second_cubic _ second_rotation.1,explicit_genera.2,
      (free_iff secondIncidence rfl _ second_rotation.1).mpr second_sum_free⟩⟩

end HomologicalSnark.TraceGenus
end
