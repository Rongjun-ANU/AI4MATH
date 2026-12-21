import HomologicalSnark.NamedExamples
import HomologicalSnark.PackedXor

/-! Independent edge coordinates on the even cycle spaces in Table 1.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.NamedExamples
open Presentation PackedXor

def Count {α : Type} (p : α → Prop) (n : Nat) :=
  ∃ xs : List α, xs.Nodup ∧ xs.length = n ∧ ∀ x, x ∈ xs ↔ p x

variable {m d : Nat} {G : Presentation m}

private theorem count_image (p : BitVec m → Prop) (f : BitVec m → BitVec d)
    (inj : ∀ x y, p x → p y → f x = f y → x = y)
    (us : List (BitVec d)) (nd : us.Nodup)
    (mem : ∀ u, u ∈ us ↔ ∃ x, p x ∧ f x = u) :
    Count p us.length := by
  classical
  let g (u : BitVec d) := if h : ∃ x, p x ∧ f x = u then Classical.choose h else 0
  have right (u : BitVec d) (hu : u ∈ us) : p (g u) ∧ f (g u) = u := by
    have h := (mem u).mp hu
    rw [show g u = Classical.choose h by simp [g,h]]
    exact Classical.choose_spec h
  refine ⟨us.map g,List.pairwise_map.mpr ?_,List.length_map _,?_⟩
  · apply nd.imp_of_mem
    intro a b ha hb ne e
    exact ne ((right a ha).2.symm.trans ((congrArg f e).trans (right b hb).2))
  intro x
  constructor
  · intro hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact (right u hu).1
  intro hx
  have h := (mem _).mpr ⟨x,hx,rfl⟩
  exact List.mem_map.mpr ⟨f x,h,inj _ _ (right _ h).1 hx (right _ h).2⟩

def EvenCycle (G : Presentation m) (x : BitVec m) := G.IsCycle x ∧ evenSupport x

theorem EvenCycle.add {x y : BitVec m} (a : EvenCycle G x) (b : EvenCycle G y) :
    EvenCycle G (x ^^^ y) := by
  refine ⟨xor_isCycle a.1 b.1,?_⟩
  unfold evenSupport
  rw [parity_xor,show parity _ x = false from a.2,show parity _ y = false from b.2]
  rfl

private theorem even_zero (G : Presentation m) : EvenCycle G 0 := by
  refine ⟨G.zero_isCycle,?_⟩
  have h := parity_xor (List.finRange m) (0 : BitVec m) 0
  unfold evenSupport
  simpa using h

/-- One coordinate for each dimension of the even cycle space. The extra
edge distinguishes an odd cycle whose projection onto the others is zero. -/
structure EdgeChart (m d : Nat) where
  pick : Fin d → Fin m
  rows : List (BitVec m)
  extra : Fin m
  odd : BitVec m
  order : List (Star m)

namespace EdgeChart

variable (C : EdgeChart m d)

def project (x : BitVec m) := restrictEdges C.pick x

theorem project_add (x y : BitVec m) :
    C.project (x ^^^ y) = C.project x ^^^ C.project y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin d := ⟨j,hj⟩
  simp only [project,show j = i.val from rfl,BitVec.getLsbD_xor,restrict_bit]

theorem project_zero : C.project 0 = 0 := by
  have h := C.project_add 0 0
  simpa using h

private def flags : List (Fin m) → BitVec m
  | [] => 0
  | e :: es => Star.bit e ||| flags es

private def passes (G : Presentation m) : List (Star m) → BitVec m → Bool
  | [], a => a == BitVec.allOnes m
  | s :: ss, a => G.stars.contains s && (s.pairs.all fun y => y &&& a != 0) &&
    passes G ss (a ||| s.mask)

private theorem passes_sound {ss : List (Star m)} {a : BitVec m}
    (test : passes G ss a = true) {x : BitVec m} (hx : G.IsCycle x)
    (zero : x &&& a = 0) : x = 0 := by
  induction ss generalizing a with
  | nil =>
    have eq : a = BitVec.allOnes m := beq_iff_eq.mp test
    simpa only [eq,BitVec.and_allOnes] using zero
  | cons s ss ih =>
    simp only [passes,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,bne_iff_ne] at test
    have here : x &&& s.mask = 0 := by
      rcases List.mem_cons.mp (hx s test.1.1) with h|h
      · exact h
      apply False.elim (test.1.2 _ h _)
      rw [BitVec.and_assoc,BitVec.and_comm s.mask,← BitVec.and_assoc,zero]
      simp
    apply ih test.2
    rw [BitVec.and_or_distrib_left,zero,here]
    simp

private theorem flags_zero {es : List (Fin m)} {x : BitVec m}
    (h : ∀ e ∈ es, x.getLsbD e.val = false) : x &&& flags es = 0 := by
  induction es with
  | nil => simp [flags]
  | cons e es ih =>
    have eq : x &&& Star.bit e = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have be : (Star.bit e).getLsbD i = decide (e.val = i) := bitAt e ⟨i,hi⟩
      rw [BitVec.getLsbD_and,be]
      by_cases b : e.val = i
      · subst i; rw [h _ List.mem_cons_self]; simp
      simp [b]
    rw [flags,BitVec.and_or_distrib_left,eq,ih (fun _ he => h _ (List.mem_cons_of_mem _ he))]
    simp

def valid (G : Presentation m) : Bool :=
  passes G C.order (flags (C.extra :: (List.finRange d).map C.pick)) &&
  decide (G.IsCycle C.odd) && parity (List.finRange m) C.odd &&
  C.odd.getLsbD C.extra.val && C.project C.odd == 0 &&
  (C.rows.all fun x => decide (G.IsCycle x) && !parity (List.finRange m) x) &&
  (C.rows.map C.project == (List.finRange d).map fun i => BitVec.twoPow d i.val)

structure Valid (G : Presentation m) : Prop where
  unique : ∀ x, EvenCycle G x → C.project x = 0 → x = 0
  units : ∀ i : Fin d, ∃ x, EvenCycle G x ∧ C.project x = BitVec.twoPow d i.val

theorem valid_sound (test : C.valid G = true) : C.Valid G := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    Bool.not_eq_true'] at test
  obtain ⟨⟨⟨⟨⟨⟨checked,hodd⟩,par⟩,flag⟩,zero⟩,cycles⟩,units⟩ := test
  have clear (x : BitVec m) (hx : G.IsCycle x) (p : C.project x = 0)
      (e : x.getLsbD C.extra.val = false) : x = 0 := by
    apply passes_sound checked hx (flags_zero _)
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    rw [← restrict_bit C.pick x i]
    change (C.project x).getLsbD i.val = false
    rw [p]
    simp
  constructor
  · intro x hx p
    cases h : x.getLsbD C.extra.val with
    | false => exact clear x hx.1 p h
    | true =>
      have eq := clear (x ^^^ C.odd) (xor_isCycle hx.1 hodd)
        (by rw [project_add,p,zero]; simp) (by rw [BitVec.getLsbD_xor,h,flag]; rfl)
      have e := BitVec.xor_eq_zero_iff.mp eq
      have even := hx.2
      unfold evenSupport at even
      rw [e,par] at even
      contradiction
  · intro i
    have mem : BitVec.twoPow d i.val ∈ C.rows.map C.project := by
      rw [units]
      exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
    exact ⟨x,cycles x hx,eq⟩

theorem injective (ok : C.Valid G) (x y : BitVec m) (a : EvenCycle G x)
    (b : EvenCycle G y) (eq : C.project x = C.project y) : x = y := by
  exact BitVec.xor_eq_zero_iff.mp (ok.unique _ (a.add b)
    (by rw [project_add,eq,BitVec.xor_self]; rfl))

private theorem realize (ok : C.Valid G) (u : BitVec d) (is : List (Fin d)) (nd : is.Nodup) :
    ∃ x, EvenCycle G x ∧ ∀ i : Fin d,
      (C.project x).getLsbD i.val = (decide (i ∈ is) && u.getLsbD i.val) := by
  induction is with
  | nil => exact ⟨0,even_zero _,fun _ => by rw [C.project_zero]; simp⟩
  | cons e es ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨y,hy,bits⟩ := ih tail
    cases bit : u.getLsbD e.val with
    | false =>
      refine ⟨y,hy,fun i => ?_⟩
      rw [bits]
      by_cases eq : i = e
      · subst i; rw [bit]; simp
      simp [eq]
    | true =>
      obtain ⟨x,hx,p⟩ := ok.units e
      refine ⟨x ^^^ y,hx.add hy,fun i => ?_⟩
      rw [project_add,BitVec.getLsbD_xor,p,BitVec.getLsbD_twoPow,bits]
      by_cases eq : i = e
      · subst i
        simp only [fresh,decide_false,Bool.false_and,bit,e.isLt,decide_true,List.mem_cons_self]
        rfl
      have ne : e.val ≠ i.val := fun h => eq (Fin.ext h.symm)
      simp [ne,eq]

theorem surjective (ok : C.Valid G) (u : BitVec d) : ∃ x, EvenCycle G x ∧ C.project x = u := by
  obtain ⟨x,hx,bits⟩ := C.realize ok u (List.finRange d) (List.nodup_finRange _)
  refine ⟨x,hx,BitVec.eq_of_getLsbD_eq (fun i hi => ?_)⟩
  simpa only [List.mem_finRange,decide_true,Bool.true_and] using bits ⟨i,hi⟩

theorem count_even (ok : C.Valid G) :
    Count (fun x => G.IsCycle x ∧ x ≠ 0 ∧ evenSupport x) (2^d - 1) := by
  have len : ((vectors d).erase 0).length = 2^d-1 := by
    rw [List.length_erase_of_mem (mem_vectors _)]
    simp [vectors]
  rw [← len]
  refine count_image _ C.project (fun x y hx hy => C.injective ok x y
    ⟨hx.1,hx.2.2⟩ ⟨hy.1,hy.2.2⟩) _ ((vectors_nodup _).erase 0) (fun u => ?_)
  rw [(vectors_nodup _).mem_erase_iff]
  constructor
  · rintro ⟨ne,_⟩
    obtain ⟨x,hx,rfl⟩ := C.surjective ok u
    exact ⟨x,⟨hx.1,fun e => ne (e.symm ▸ C.project_zero),hx.2⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨fun h => hx.2.1 (ok.unique _ ⟨hx.1,hx.2.2⟩ h),mem_vectors _⟩

def tableCheck (G : Presentation m) (fs : List (BitVec m)) (us : List (BitVec d)) : Bool :=
  C.valid G && (fs.all fun x => !parity (List.finRange m) x) && fs.map C.project == us

theorem table_count {n : Nat} {fs : List (BitVec m)} (h : ExactFactors G fs n)
    (us : List (BitVec d)) (check : C.tableCheck G fs us = true) {r : Nat}
    (num : (points d (packed us)).length = r) :
    Count G.Forbidden r ∧ Count (fun x => G.IsCycle x ∧ x ≠ 0 ∧ evenSupport x) (2^d-1) := by
  simp only [tableCheck,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',beq_iff_eq] at check
  obtain ⟨⟨test,even⟩,rfl⟩ := check
  have ok := C.valid_sound test
  have ev {x} (hx : G.Factor x) : EvenCycle G x :=
    ⟨hx.isCycle,even x ((h.1 x).mpr hx)⟩
  have good (x) (hx : G.Forbidden x) : EvenCycle G x := by
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := hx
    exact ((ev ha).add (ev hb)).add (ev hc)
  rw [← num]
  refine ⟨count_image _ C.project (fun x y hx hy => C.injective ok x y
    (good _ hx) (good _ hy)) _ (nodup_points _ _) (fun u => ?_),C.count_even ok⟩
  rw [mem_points,packed_bit]
  constructor
  · rintro ⟨a,ma,b,mb,c,mc,eq⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ma
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mc
    exact ⟨a ^^^ b ^^^ c,⟨a,b,c,(h.1 _).mp ha,(h.1 _).mp hb,(h.1 _).mp hc,rfl⟩,
      by rw [project_add,project_add,eq]⟩
  · rintro ⟨z,⟨a,b,c,ha,hb,hc,rfl⟩,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨_,(h.1 _).mpr ha,rfl⟩,
      _,List.mem_map.mpr ⟨_,(h.1 _).mpr hb,rfl⟩,
      _,List.mem_map.mpr ⟨_,(h.1 _).mpr hc,rfl⟩,by rw [project_add,project_add]⟩

end EdgeChart

def TableRatio (G : Presentation m) (a b : Nat) :=
  Count G.Forbidden a ∧ Count (fun x => G.IsCycle x ∧ x ≠ 0 ∧ evenSupport x) b

end HomologicalSnark.NamedExamples
