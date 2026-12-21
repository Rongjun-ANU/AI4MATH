import HomologicalSnark.Rotations
import HomologicalSnark.DualWalks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-! Extension of the dart-boundary calculation to traces with an arbitrary
positive edge count, including the fifteen-edge Petersen graph.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.TraceBoundaries
open Rotations (Rotation)
open Presentation BinarySubspaces DualWalks

variable {m : Nat}

def masks (m : Nat) (w : Rotation) : List (BitVec m) :=
  w.faces.map fun face => face.foldl (fun x d => x ^^^ BitVec.twoPow m (d/2)) 0

abbrev Dart (m : Nat) := Fin m × Fin 2
def dartCode (s : Dart m) := 2*s.1.val+s.2.val
def dartOfCode [NeZero m] (d : Nat) : Dart m := (Fin.ofNat m (d/2),Fin.ofNat 2 d)

theorem decode_code [NeZero m] (s : Dart m) : dartOfCode (dartCode s) = s := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := s
  have e : (2*a+b)/2 = a := by omega
  apply Prod.ext <;> apply Fin.ext <;>
    simp [dartCode,dartOfCode,Fin.ofNat,e,Nat.mod_eq_of_lt ha]
  omega

private theorem code_decode [NeZero m] {d : Nat} (hd : d < (2*m)) : dartCode (dartOfCode (m := m) d) = d := by
  simp [dartCode,dartOfCode,Fin.ofNat,Nat.mod_eq_of_lt (show d/2 < m by omega)]
  omega

abbrev Position (w : Rotation) := Σ i : Fin w.faces.length, Fin w.faces[i.val].length
def readDart (w : Rotation) (p : Position w) : Nat := w.faces[p.1.val][p.2.val]

/-- Each face position is one of the darts. This equivalence retains
the cyclic order in each recorded walk. -/
noncomputable def positionEquiv [NeZero m] (w : Rotation) {es} (length : es.length = m) (h : w.Traces es) :
    Position w ≃ Dart m := by
  let atPos (p : Position w) := dartOfCode (m := m) (readDart w p)
  apply Equiv.ofBijective atPos
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro s
    have bound : dartCode s < 2*es.length := by
      rw [length]; unfold dartCode; have := s.1.isLt; have := s.2.isLt; omega
    obtain ⟨f,hf,hd⟩ := List.mem_flatten.mp (h.2.2.1 _ (List.mem_range.mpr bound))
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hd
    exact ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,(congrArg (dartOfCode (m := m)) eq).trans (decode_code s)⟩
  · have counts : w.faces.flatten.toFinset = Finset.range (2*m) := by
      ext d
      simp only [List.mem_toFinset,Finset.mem_range]
      rw [← show 2*es.length = (2*m) by rw [length]]
      exact ⟨h.2.1 d,fun hd => h.2.2.1 d (List.mem_range.mpr hd)⟩
    have size := congrArg Finset.card counts
    rw [List.toFinset_card_of_nodup h.1,Finset.card_range,List.length_flatten] at size
    have listing : (List.finRange w.faces.length).map (fun f => w.faces[f.val].length) =
        w.faces.map List.length := by apply List.ext_getElem <;> simp
    rw [Fintype.card_sigma,Fintype.card_prod]
    simpa only [Fintype.card_fin,Fin.sum_univ_def,listing,Nat.mul_comm m 2] using size

noncomputable def label [NeZero m] (w : Rotation) {es} (len : es.length = m) (h : w.Traces es) (s : Dart m) :=
  ((positionEquiv w len h).symm s).1

theorem code_at_position [NeZero m] (w : Rotation) {es} (len : es.length = m) (h : w.Traces es)
    (p : Position w) : dartCode (positionEquiv w len h p) = readDart w p := by
  apply code_decode
  have hd := h.2.1 (readDart w p) (List.mem_flatten.mpr
    ⟨w.faces[p.1.val],List.getElem_mem p.1.isLt,List.getElem_mem p.2.isLt⟩)
  simpa only [len] using hd

private theorem label_iff [NeZero m] (w : Rotation) {es} (len : es.length = m) (h : w.Traces es)
    (s : Dart m) (f : Fin w.faces.length) : label w len h s = f ↔ dartCode s ∈ w.faces[f.val] := by
  let e := positionEquiv w len h
  constructor
  · intro eq
    let p := e.symm s
    have hs : dartCode s = readDart w p :=
      (congrArg dartCode (e.apply_symm_apply s)).symm.trans (code_at_position w len h p)
    rw [hs,← eq]
    exact List.getElem_mem ..
  · intro mem
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
    let p : Position w := ⟨f,⟨j,hj⟩⟩
    have hs : e p = s := (congrArg (dartOfCode (m := m)) eq).trans (decode_code s)
    exact congrArg Sigma.fst ((e.symm_apply_eq.mpr hs.symm))

private theorem edge_bit (d : Nat) (e : Fin m) : (BitVec.twoPow m (d/2)).getLsbD e.val =
    (decide (d = dartCode (e,0)) ^^ decide (d = dartCode (e,1))) := by
  simp only [BitVec.getLsbD_twoPow,dartCode,Fin.val_zero,Fin.val_one,Nat.add_zero]
  by_cases a : d = 2*e.val <;> by_cases b : d = 2*e.val+1 <;>
    by_cases c : d/2 = e.val <;> by_cases low : d/2 < m <;>
    simp [a,b,c,low] <;> have := e.isLt <;> omega

private theorem face_bit (ds : List Nat) (nd : ds.Nodup) (e : Fin m) (x : BitVec m) :
    (ds.foldl (fun mask d => mask ^^^ BitVec.twoPow m (d/2)) x).getLsbD e.val =
    (x.getLsbD e.val ^^ decide (dartCode (e,0) ∈ ds) ^^ decide (dartCode (e,1) ∈ ds)) := by
  induction ds generalizing x with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have bit (a : Nat) : decide (a ∈ d::ds) = (decide (d=a) ^^ decide (a∈ds)) := by
      by_cases eq : d = a
      · subst a; simp [fresh]
      · simp [eq,Ne.symm eq]
    rw [List.foldl_cons,ih nd,BitVec.getLsbD_xor,edge_bit,bit,bit]
    exact (show ∀ a b c t u : Bool, (a ^^ (b ^^ c) ^^ t ^^ u) =
      (a ^^ (b ^^ t) ^^ (c ^^ u)) by decide) _ _ _ _ _

private def cutMask (l r : Fin m → F) (u : F → Bool) : BitVec m :=
  (BitVec.ofBoolListLE (List.ofFn fun e => u (l e) ^^ u (r e))).cast (by simp)

private theorem cut_bit (l r : Fin m → F) (u : F → Bool) (e : Fin m) :
    (cutMask l r u).getLsbD e.val = (u (l e) ^^ u (r e)) := by
  simp only [cutMask,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dite_eq_left e.isLt,Option.getD_some]

private theorem cut_xor (l r : Fin m → F) (u v : F → Bool) :
    cutMask l r (fun f => u f ^^ v f) = cutMask l r u ^^^ cutMask l r v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let e : Fin m := ⟨i,hi⟩
  change (cutMask ..).getLsbD e.val = (cutMask l r u ^^^ cutMask l r v).getLsbD e.val
  rw [BitVec.getLsbD_xor,cut_bit,cut_bit,cut_bit]
  exact (show ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) by decide) _ _ _ _

private theorem span_iff_cut [DecidableEq F] (l r : Fin m → F) (fs : List F) (nd : fs.Nodup)
    (z : BitVec m) : z ∈ sums (fs.map (fun f => cutMask l r (fun a => decide (a=f)))) ↔
      ∃ u : F → Bool, (∀ a, a ∉ fs → u a = false) ∧ z = cutMask l r u := by
  have zero : cutMask l r (fun _ => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simpa using cut_bit l r (fun _ => false) ⟨i,hi⟩
  induction fs generalizing z with
  | nil =>
    simp only [List.map_nil,sums,List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨_,fun _ _ => rfl,zero.symm⟩
    · rintro ⟨u,h,rfl⟩
      exact (congrArg (cutMask l r) (funext (fun a => h a (by simp)))).trans zero
  | cons f fs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    let single (a : F) := decide (a=f)
    simp only [List.map_cons,sums,List.mem_append,List.mem_map]
    constructor
    · rintro (p|⟨y,p,rfl⟩)
      · obtain ⟨u,supp,eq⟩ := (ih nd _).mp p
        exact ⟨u,fun a h => supp a (fun mem => h (List.mem_cons_of_mem _ mem)),eq⟩
      · obtain ⟨u,supp,rfl⟩ := (ih nd _).mp p
        refine ⟨fun a => single a ^^ u a,fun a h => ?_,(cut_xor l r single u).symm⟩
        simp only [List.mem_cons,not_or] at h
        simp [single,h.1,supp _ h.2]
    · rintro ⟨u,supp,rfl⟩
      have off (a : F) (ne : a ≠ f) (outside : a ∉ fs) : u a = false := supp a (by simp [ne,outside])
      cases h : u f
      · exact .inl ((ih nd _).mpr ⟨u,fun a ha => by by_cases eq : a=f; simpa [eq] using h; exact off a eq ha,rfl⟩)
      · let v (a : F) := single a ^^ u a
        have supv (a : F) (outside : a ∉ fs) : v a = false := by
          by_cases eq : a=f
          · simp [v,single,eq,h]
          · simp [v,single,eq,off a eq outside]
        refine .inr ⟨cutMask l r v,(ih nd _).mpr ⟨v,supv,rfl⟩,?_⟩
        rw [← cut_xor l r single v]
        congr 1; funext a; simp [v]

/-- Equivalence for the very lists of face masks enumerated by the census. -/
theorem boundary_span_iff_cut [NeZero m] (w : Rotation) {es} (len : es.length = m) (h : w.Traces es)
    (z : BitVec m) : z ∈ sums (masks m w) ↔
      IsCut (fun e => label w len h (e,0)) (fun e => label w len h (e,1)) (fun e => z.getLsbD e.val) := by
  let l (e : Fin m) := label w len h (e,0)
  let r (e : Fin m) := label w len h (e,1)
  have mask_eq : (masks m w) = (List.finRange w.faces.length).map (fun f => cutMask l r (fun a => decide (a=f))) := by
    apply List.ext_getElem
    · simp [masks]
    · intro i hi hj
      have hi' : i < w.faces.length := by simpa [masks] using hi
      let f : Fin w.faces.length := ⟨i,hi'⟩
      apply BitVec.eq_of_getLsbD_eq
      intro j hj'
      let e : Fin m := ⟨j,hj'⟩
      have nd := h.1.sublist (List.sublist_flatten_of_mem (List.getElem_mem hi'))
      simp only [masks,List.getElem_map,List.getElem_finRange]
      change _ = (cutMask l r (fun a => decide (a=f))).getLsbD e.val
      rw [cut_bit]
      simpa only [l,r,label_iff w len h,show (0 : BitVec m).getLsbD e.val = false by simp,Bool.false_xor] using
        face_bit w.faces[i] nd e 0
  rw [mask_eq,span_iff_cut l r _ (List.nodup_finRange _)]
  constructor
  · rintro ⟨u,_,rfl⟩; exact ⟨u,cut_bit l r u⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,fun _ no => False.elim (no (List.mem_finRange _)),BitVec.eq_of_getLsbD_eq
      (fun i hi => (hu ⟨i,hi⟩).trans (cut_bit l r u ⟨i,hi⟩).symm)⟩

end HomologicalSnark.TraceBoundaries
