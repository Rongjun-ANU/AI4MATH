import HomologicalSnark.TightPotential
import HomologicalSnark.PetersenParity

/-! The signed expansion of the Petersen graph and its integral parity test.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

abbrev Site := Bool × Fin 5
instance fiveAdjDecidable (p q : Site) : Decidable (fiveAdj p q) := by
  unfold fiveAdj; infer_instance

theorem five_ne : ∀ p q : Site, fiveAdj p q → p ≠ q := by decide
theorem five_rev : ∀ p q : Site, fiveAdj p q → fiveAdj q p := by decide

def bag (π : V → Site) (p : Site) := Finset.univ.filter fun v => π v = p

@[simp] theorem in_bag (π : V → Site) (p : Site) (v : V) : v ∈ bag π p ↔ π v = p := by
  simp [bag]

def AtSites (π : V → Site) (e : E) (p q : Site) :=
  (π (H.left e) = p ∧ π (H.right e) = q) ∨ (π (H.left e) = q ∧ π (H.right e) = p)

structure Expansion (π : V → Site) (s : V → ℤ) : Prop where
  onto : Function.Surjective π
  unit : ∀ v, s v = 1 ∨ s v = -1
  same : ∀ e, π (H.left e) = π (H.right e) → s (H.left e) + s (H.right e) = 0
  diff : ∀ e, π (H.left e) ≠ π (H.right e) →
    fiveAdj (π (H.left e)) (π (H.right e)) ∧ s (H.left e) = 1 ∧ s (H.right e) = 1
  link : ∀ p q, fiveAdj p q → ∃ e, AtSites H π e p q
  once : ∀ M p, M ∈ onCut H (bag π p)

def ParityTest (π : V → Site) :=
  ∀ z, castZ z ∈ realSpace H → Even (fiveSum H π z) → z ∈ integralSpace H

def PetersenDefect := ∃ π s, Expansion H π s ∧ ParityTest H π

theorem singleton_once (v : V) (M : H.Matching) : M ∈ onCut H {v} := by
  rw [one_port]
  have iff (e) : H.Crosses {v} e ↔ H.Incident v e := by
    have := H.loopless e
    simp only [Crosses,Incident,Finset.mem_singleton]
    grind
  simp_rw [iff]
  exact M.property v

theorem defect_of_shape (covered : Covered H) (shape : PetersenShape H) : PetersenDefect H := by
  obtain ⟨π,shape⟩ := shape
  refine ⟨π,fun _ => 1,⟨π.surjective,fun _ => .inl rfl,?_,?_,?_,?_⟩,
    petersen_parity H covered π shape⟩
  · exact fun e h => False.elim (H.loopless e (π.injective h))
  · exact fun e h => ⟨(shape _ _).mp ⟨H.loopless e,e,.inl rfl,.inr rfl⟩,rfl,rfl⟩
  · intro p q adj
    obtain ⟨v,rfl⟩ := π.surjective p
    obtain ⟨w,rfl⟩ := π.surjective q
    obtain ⟨ne,e,a,b⟩ := (shape _ _).mpr adj
    refine ⟨e,?_⟩
    unfold Incident at a b
    unfold AtSites
    grind
  · intro M p
    have eq : bag π p = {π.symm p} := by ext; simp [Equiv.eq_symm_apply]
    rw [eq]
    exact singleton_once H _ _

theorem polar_count {A} {s} (pol : Polar H A s) (M : H.Matching) :
    ∑ v ∈ A, s v = ((M.val ∩ H.cut A).card : ℤ) := by
  have eq (e) :
      (if H.left e ∈ A then s (H.left e) else 0) + (if H.right e ∈ A then s (H.right e) else 0)
        = if e ∈ H.cut A then (1:ℤ) else 0 := by
    by_cases l : H.left e ∈ A <;> by_cases r : H.right e ∈ A
    · simp [l,r,Crosses,pol.inside e l r]
    · simp [l,r,Crosses,pol.left e l r]
    · simp [l,r,Crosses,pol.right e l r]
    · simp [l,r,Crosses]
  have h := sum_potential H M (fun v => if v ∈ A then s v else 0)
  simp only [eq,Finset.sum_boole,Finset.sum_ite_mem,Finset.univ_inter] at h
  exact h.symm

theorem polar_once {A} {s} (pol : Polar H A s) {N} (one : N ∈ onCut H A) (M) :
    M ∈ onCut H A := by
  rw [onCut_iff,cut_number,Nat.cast_eq_one] at one ⊢
  have eq := (polar_count H pol M).symm.trans (polar_count H pol N)
  exact (Int.ofNat_inj.mp eq).trans one

theorem Expansion.polar {H : LooplessGraph V E} {π s} (c : Expansion H π s) (p) :
    Polar H (bag π p) s := by
  refine ⟨c.unit,?_,?_,?_⟩ <;> simp only [in_bag]
  · exact fun e l r => c.same e (l.trans r.symm)
  · exact fun e l r => (c.diff e (fun h => r (h.symm.trans l))).2.1
  · exact fun e l r => (c.diff e (fun h => l (h.trans r))).2.2

theorem at_least_nine {π : V → Site} (onto : Function.Surjective π) (p) :
    9 ≤ (bag π p)ᶜ.card := by
  have h : Finset.univ.erase p ⊆ (bag π p)ᶜ.image π := by
    intro q h
    obtain ⟨v,rfl⟩ := onto q
    exact Finset.mem_image.mpr ⟨v,by simpa using (Finset.mem_erase.mp h).1,rfl⟩
  have count := (Finset.card_le_card h).trans Finset.card_image_le
  simpa [Finset.card_erase_of_mem,Fintype.card_prod] using count

theorem collapse_bag (no : ∀ S, ¬ InternalTight H S) (M : H.Matching)
    {π : V → Site} (onto : Function.Surjective π) {p} (all : ∀ N, N ∈ onCut H (bag π p))
    {v w} (hv : π v = p) (hw : π w = p) : v = w := by
  by_contra ne
  apply no (bag π p)
  have hit := all M
  rw [onCut_iff,cut_number,Nat.cast_eq_one] at hit
  obtain ⟨k,h⟩ := matching_cut_size H M (bag π p)
  have nine := at_least_nine onto p
  exact ⟨⟨k,by omega⟩,Finset.one_lt_card.mpr ⟨v,by simp [hv],w,by simp [hw],ne⟩,
    by omega,all⟩

theorem defect_order (fail : Failure H) (no : ∀ S, ¬ InternalTight H S)
    (d : PetersenDefect H) : Fintype.card V = 10 := by
  obtain ⟨π,s,c,_⟩ := d
  obtain ⟨e⟩ := fail.edges
  obtain ⟨M,_⟩ := fail.covered e
  have inj : Function.Injective π := fun v w h =>
    collapse_bag H no M c.onto (fun N => c.once N (π w)) h rfl
  exact (Fintype.card_congr (Equiv.ofBijective π ⟨inj,c.onto⟩)).trans (by decide)

end HomologicalSnark.ActiveEdmonds
end

/-! Transporting the Petersen obstruction along tight contractions.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

theorem side_surj {A : Finset V} (out : Aᶜ.Nonempty) : Function.Surjective (sideMap A) := by
  rintro (_|a)
  · obtain ⟨v,hv⟩ := out
    exact ⟨v,by simp [sideMap,Finset.mem_compl.mp hv]⟩
  · exact ⟨_,sideMap_some A a⟩

theorem shore_once {A} {π s} (c : Expansion (H.onSide A) π s)
    {M} (on : M ∈ onCut H A) (p) : M ∈ onCut H (bag (π ∘ sideMap A) p) := by
  obtain ⟨N,h⟩ := restrict_perfect H A M on
  have eq : (H.onSide A).indicator N = fun e => H.indicator M e.val := by
    funext d; simp [indicator,h]
  have sites : liftVertices A (bag π p) = bag (π ∘ sideMap A) p := by ext; simp
  have once := c.once N p
  rw [onCut_iff,eq,onSide_cutMass,sites] at once
  exact (onCut_iff _ _ _).mpr once

theorem shore_fiveSum (A : Finset V) (π : Option ↥A → Site) (z : E → ℤ) :
    fiveSum (H.onSide A) π (fun e => z e.val) = fiveSum H (π ∘ sideMap A) z := by
  let f (e) := if (π (sideMap A (H.left e))).1 = false ∧
      (π (sideMap A (H.right e))).1 = false ∧
      π (sideMap A (H.left e)) ≠ π (sideMap A (H.right e)) then z e else 0
  change (∑ e : Kept H A, f e.val) = ∑ e, f e
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => H.left e ∈ A ∨ H.right e ∈ A) f]
  suffices ∑ e : {e // ¬(H.left e ∈ A ∨ H.right e ∈ A)}, f e.val = 0 by rw [this,add_zero]
  apply Finset.sum_eq_zero
  rintro ⟨e,h⟩ _
  push Not at h
  simp [f,sideMap,h]

theorem lift_expansion {A} {π s} (c : Expansion (H.onSide A) π s)
    (all : ∀ M, M ∈ onCut H A) (out : Aᶜ.Nonempty) {t} (pol : Polar H Aᶜ t) :
    ∃ r, Expansion H (π ∘ sideMap A) r := by
  let r (v : V) := s (sideMap A v) * (if v ∈ A then 1 else t v)
  have left (e) (h : H.left e ∈ A ∨ H.right e ∈ A) :
      r (H.left e) = s (sideMap A (H.left e)) := by
    by_cases l : H.left e ∈ A
    · simp [r,l]
    · have one := pol.left e (Finset.mem_compl.mpr l) (by simpa using h.resolve_left l)
      simp [r,l,one]
  have right (e) (h : H.left e ∈ A ∨ H.right e ∈ A) :
      r (H.right e) = s (sideMap A (H.right e)) := by
    by_cases l : H.right e ∈ A
    · simp [r,l]
    · have one := pol.right e (by simpa using h.resolve_right l) (Finset.mem_compl.mpr l)
      simp [r,l,one]
  refine ⟨r,c.onto.comp (side_surj out),?_,?_,?_,?_,fun M => shore_once H c (all M)⟩
  · intro v
    rcases c.unit (sideMap A v) with a|a <;> rcases pol.unit v with b|b <;>
      by_cases h : v ∈ A <;> simp [r,a,b,h]
  · intro e eq
    by_cases h : H.left e ∈ A ∨ H.right e ∈ A
    · rw [left e h,right e h]
      exact c.same ⟨e,h⟩ eq
    push Not at h
    have sum := pol.inside e (Finset.mem_compl.mpr h.1) (Finset.mem_compl.mpr h.2)
    simp [r,sideMap,h,← mul_add,sum]
  · intro e ne
    have h : H.left e ∈ A ∨ H.right e ∈ A := by
      by_contra bad
      push Not at bad
      simp [sideMap,bad] at ne
    rw [left e h,right e h]
    exact c.diff ⟨e,h⟩ ne
  · intro p q adj
    obtain ⟨e,he⟩ := c.link p q adj
    exact ⟨e.val,he⟩

theorem cover_of_tight (covered : Covered H) {A} (all : ∀ M, M ∈ onCut H A) :
    ∀ e, ∃ M ∈ onCut H A, e ∈ M.val := by
  intro e
  obtain ⟨M,h⟩ := covered e
  exact ⟨M,all M,h⟩

theorem defect_of_tight (fail : Failure H) (conn : Joined H) (full : FullDirections H)
    {A} (tight : InternalTight H A) (bad : Failure (H.onSide A))
    (defect : PetersenDefect (H.onSide A)) : PetersenDefect H := by
  obtain ⟨π,s,c,test⟩ := defect
  obtain ⟨t,pol⟩ := polar_complement H fail conn full tight bad
  obtain ⟨_,_,b,all⟩ := tight
  have comp : ∀ M, M ∈ onCut H Aᶜ := by rw [on_comp]; exact all
  have sat := pol.bipartite (cover_of_tight H fail.covered comp)
  obtain ⟨r,h⟩ := lift_expansion H c all (Finset.card_pos.mp (by omega)) pol
  refine ⟨_,_,h,fun z mem even => ?_⟩
  apply cut_lattice_le H A
  apply glue_signed H (cover_of_tight H fail.covered all)
  · apply test
    · exact project_face H (span_in_tight H all mem)
    · rw [shore_fiveSum]
      exact even
  · exact sat _ (project_face H (span_in_tight H comp mem))

theorem tight_compl (even : Even (Fintype.card V)) {A} (t : InternalTight H A) :
    InternalTight H Aᶜ := by
  obtain ⟨⟨k,hk⟩,a,b,all⟩ := t
  obtain ⟨i,hi⟩ := even
  have := Finset.card_add_card_compl A
  exact ⟨⟨i-k-1,by omega⟩,b,by simpa using a,by rw [on_comp]; exact all⟩

end HomologicalSnark.ActiveEdmonds
end

/-! Removing the Petersen parity obstruction in a proper cut face.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

/-- The local six-cycle exchange needed when nine of the ten parts
are singletons. -/
def ExchangeAt (π : V → Site) (a : Site) := ∃ z ∈ integralSpace H,
    Odd (fiveSum H π z) ∧ (∀ e, π (H.left e) = a ∨ π (H.right e) = a → z e = 0) ∧
    degrees H (castZ z) = 0

def NineExchange : Prop := ∀ (π : V → Site) (a : Site), Function.Surjective π →
    (∀ v w, π v ≠ a → π v = π w → v = w) →
    (∀ e, π (H.left e) ≠ π (H.right e) → fiveAdj (π (H.left e)) (π (H.right e))) →
    (∀ p q, fiveAdj p q → ∃ e, AtSites H π e p q) → ExchangeAt H π a

theorem parity_shift (x y : ℤ) (o : Odd y) : Even (x - x * y) := by
  obtain ⟨k,h⟩ := o
  exact ⟨-x*k,by rw [h]; ring⟩

theorem odd_other (even : Even (Fintype.card V)) {A : Finset V} (o : Odd A.card) :
    Odd Aᶜ.card := by
  obtain ⟨k,h⟩ := o
  obtain ⟨j,t⟩ := even
  have := Finset.card_add_card_compl A
  exact ⟨j-k-1,by omega⟩

theorem comp_maximal (even : Even (Fintype.card V)) {A} (a : MaximalCut H A) :
    MaximalCut H Aᶜ := by
  refine ⟨⟨odd_other even a.odd,by rw [on_comp]; exact a.proper,
    by rw [on_comp]; exact a.covers⟩,?_⟩
  rw [on_comp]
  exact a.largest

theorem side_smaller (even : Even (Fintype.card V)) {A} (a : MaximalCut H A) :
    1 < Aᶜ.card ∧ Fintype.card (Option ↥A) < Fintype.card V := by
  obtain ⟨M,hm⟩ := a.proper
  obtain ⟨k,hk⟩ := odd_other even a.odd
  have ne : Aᶜ.card ≠ 1 := by
    intro eq
    obtain ⟨v,h⟩ := Finset.card_eq_one.mp eq
    apply hm
    rw [← on_comp H A,h]
    exact singleton_once _ _ _
  have := Finset.card_add_card_compl A
  rw [Fintype.card_option,Fintype.card_coe]
  omega

theorem side_bad (fail : Failure H) {A} (a : MaximalCut H A)
    (bad : ¬ Saturated (H.onSide A)) : Failure (H.onSide A) := by
  obtain ⟨e⟩ := fail.edges
  obtain ⟨M,on,_⟩ := a.covers e
  obtain ⟨N,_⟩ := restrict_perfect H A M on
  obtain ⟨k,hk⟩ := a.odd
  refine ⟨⟨H.boundaryEdge A N⟩,?_,covered_side H a.covers,bad⟩
  rw [Fintype.card_option,Fintype.card_coe]
  exact ⟨k+1,by omega⟩

theorem shore_single (fail : Failure H) (no : ∀ S, ¬ InternalTight H S)
    {A} (a : MaximalCut H A) {π s} (c : Expansion (H.onSide A) π s) :
    ∀ v w, (π ∘ sideMap A) v ≠ π none → (π ∘ sideMap A) v = (π ∘ sideMap A) w → v = w := by
  intro v w ne eq
  let p := (π ∘ sideMap A) v
  let r := s ∘ sideMap A
  have pol : Polar H (bag (π ∘ sideMap A) p) r := by
    have left (e) (h : (π ∘ sideMap A) (H.left e) = p) : H.left e ∈ A := by
      by_contra l
      exact ne (h.symm.trans (by simp [sideMap,l]))
    have right (e) (h : (π ∘ sideMap A) (H.right e) = p) : H.right e ∈ A := by
      by_contra l
      exact ne (h.symm.trans (by simp [sideMap,l]))
    refine ⟨fun t => c.unit _,?_,?_,?_⟩ <;> simp only [in_bag]
    · exact fun e l h => c.same ⟨e,.inl (left e l)⟩ (l.trans h.symm)
    · exact fun e l h => (c.diff ⟨e,.inl (left e l)⟩ (fun he => h (he.symm.trans l))).2.1
    · exact fun e l h => (c.diff ⟨e,.inr (right e h)⟩ (fun he => l (he.trans h))).2.2
  obtain ⟨e⟩ := fail.edges
  obtain ⟨M,hm,_⟩ := a.covers e
  have out := (side_smaller H fail.even a).1
  have onto := c.onto.comp (side_surj (A:=A) (Finset.card_pos.mp (by omega)))
  exact collapse_bag H no M onto (polar_once H pol (shore_once H c hm p)) rfl eq.symm

theorem shore_exchange (fail : Failure H) (no : ∀ S, ¬ InternalTight H S)
    (swap : NineExchange H) {A} (a : MaximalCut H A) {π s} (c : Expansion (H.onSide A) π s) :
    ∃ z ∈ integralSpace H, Odd (fiveSum H (π ∘ sideMap A) z) ∧
    (∀ e : Kept H Aᶜ, z e.val = 0) ∧ degrees H (castZ z) = 0 := by
  have out := (side_smaller H fail.even a).1
  have onto := c.onto.comp (side_surj (A:=A) (Finset.card_pos.mp (by omega)))
  have adj (e) (h : (π ∘ sideMap A) (H.left e) ≠ (π ∘ sideMap A) (H.right e)) :
      fiveAdj ((π ∘ sideMap A) (H.left e)) ((π ∘ sideMap A) (H.right e)) := by
    by_cases m : H.left e ∈ A ∨ H.right e ∈ A
    · exact (c.diff ⟨e,m⟩ h).1
    push Not at m
    simp [sideMap,m] at h
  have hit (p q) (h : fiveAdj p q) : ∃ e, AtSites H (π ∘ sideMap A) e p q := by
    obtain ⟨d,hd⟩ := c.link p q h
    exact ⟨d.val,hd⟩
  obtain ⟨z,mem,odd,zero,deg⟩ := swap _ _ onto (shore_single H fail no a c) adj hit
  refine ⟨z,mem,odd,?_,deg⟩
  rintro ⟨e,l|r⟩
  · exact zero e (.inl (by simp [sideMap,Finset.mem_compl.mp l]))
  · exact zero e (.inr (by simp [sideMap,Finset.mem_compl.mp r]))

def Repair (A : Finset V) := ∀ z : E → ℤ, castZ z ∈ faceSpace H A →
  ∃ w ∈ integralSpace H, (∀ d : Kept H Aᶜ, w d.val = 0) ∧
    (fun d : Kept H A => (z - w) d.val) ∈ integralSpace (H.onSide A)

theorem repair_side (fail : Failure H) (full : FullDirections H)
    (no : ∀ S, ¬ InternalTight H S) (swap : NineExchange H) {A} (a : MaximalCut H A)
    (ih : Failure (H.onSide A) → PetersenDefect (H.onSide A)) : Repair H A := by
  letI := fail.edges
  intro z hz
  by_cases sat : Saturated (H.onSide A)
  · exact ⟨0,Submodule.zero_mem _,fun _ => rfl,by rw [sub_zero]; exact sat _ (project_face H hz)⟩
  obtain ⟨π,s,c,test⟩ := ih (side_bad H fail a sat)
  obtain ⟨w,mem,odd,off,deg⟩ := shore_exchange H fail no swap a c
  have masszero : H.cutMass (castZ w) A = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have h : H.left e ∈ Aᶜ ∨ H.right e ∈ Aᶜ := by
      simp only [Finset.mem_compl]
      exact ((H.mem_cut _ _).mp he).elim (fun l => .inr l.2) (fun r => .inl r.1)
    exact (show (w e : ℝ) = 0 by rw [show w e = 0 from off ⟨e,h⟩,Int.cast_zero])
  have hw := face_full_maximal H fail.even full a _ (fun v => congrFun deg v) masszero
  let n := fiveSum H (π ∘ sideMap A) z
  refine ⟨n • w,Submodule.smul_mem _ _ mem,fun d => by simp [off],test _ ?_ ?_⟩
  · apply project_face H (A:=A) (x:=castZ (z - n • w))
    rw [castZ_sub,castZ_smul]
    exact Submodule.sub_mem _ hz (Submodule.smul_mem _ _ hw)
  · rw [shore_fiveSum,map_sub,map_smul,smul_eq_mul]
    exact parity_shift _ _ odd

theorem repair_both {A} (a : MaximalCut H A)
    (l : Repair H A) (r : Repair H Aᶜ) : FaceSaturated H A := by
  intro z hz
  obtain ⟨x,hx,x0,xl⟩ := l z hz
  obtain ⟨y,hy,y0,yr⟩ := r z (by unfold faceSpace; rw [on_comp]; exact hz)
  rw [compl_compl] at y0
  have m : z - (x+y) ∈ integralSpace H := by
    apply cut_lattice_le H A
    apply glue_signed H a.covers
    · simpa only [Pi.sub_apply,Pi.add_apply,y0,add_zero] using xl
    · simpa only [Pi.sub_apply,Pi.add_apply,x0,zero_add] using yr
  simpa only [sub_add_cancel] using (integralSpace H).add_mem m ((integralSpace H).add_mem hx hy)

end HomologicalSnark.ActiveEdmonds
end
