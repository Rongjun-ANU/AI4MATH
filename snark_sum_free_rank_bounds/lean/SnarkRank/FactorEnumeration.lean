import SnarkRank.Instances
/-! Factor enumeration certificates for Table 1.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Census
open HomologicalSnark Presentation
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 25000000

/-- A local check at each star suffices to establish correctness and
absence of duplicates for the entire factor enumeration. -/
def localOK (G : Presentation m) : Bool :=
  support G.stars == BitVec.allOnes m && G.stars.all fun s =>
    decide s.pairs.Nodup && s.pairs.all fun p => p &&& s.mask == p

private theorem absorb (x y : BitVec m) : x &&& y ||| x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem within {t : Star m} {ss : List (Star m)} (h : t ∈ ss) :
    t.mask &&& support ss = t.mask := by
  induction ss with
  | nil => simp at h
  | cons s ss ih =>
    rw [support, BitVec.and_or_distrib_left]
    rcases List.mem_cons.mp h with rfl | ht
    · rw [BitVec.and_self, BitVec.or_comm, absorb]
    · rw [ih ht, absorb]

private def extend (s : Star m) (k x : BitVec m) :=
  (s.pairs.filter fun y => x &&& s.mask == y &&& k).map fun y => y ||| x

private theorem extendSpec {s : Star m} {k x z : BitVec m}
    (hx : x &&& k = x) (hs : ∀ y ∈ s.pairs, y &&& s.mask = y)
    (hz : z ∈ extend s k x) :
    z &&& k = x ∧ z &&& s.mask ∈ s.pairs ∧ z &&& (s.mask ||| k) = z := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hp,hc⟩ := List.mem_filter.mp hy
  have hc' := beq_iff_eq.mp hc
  have hk : (y ||| x) &&& k = x := by
    rw [BitVec.and_or_distrib_right, hx, ← hc', absorb]
  have hm : (y ||| x) &&& s.mask = y := by
    rw [BitVec.and_or_distrib_right, hs y hp, hc', BitVec.or_comm, absorb]
  exact ⟨hk, hm.symm ▸ hp, by rw [BitVec.and_or_distrib_left, hk, hm]⟩

private theorem extendUnique {s : Star m} (k x : BitVec m)
    (hn : s.pairs.Nodup) (hs : ∀ y ∈ s.pairs, y &&& s.mask = y) :
    (extend s k x).Nodup := by
  unfold extend List.Nodup
  apply List.pairwise_map.mpr
  have restore (y : BitVec m) (hy : y ∈ s.pairs.filter (fun y => x &&& s.mask == y &&& k)) :
      (y ||| x) &&& s.mask = y := by
    obtain ⟨hp,hc⟩ := List.mem_filter.mp hy
    rw [BitVec.and_or_distrib_right, hs y hp, beq_iff_eq.mp hc, BitVec.or_comm, absorb]
  refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ hn)
  intro a b ha hb ne e
  exact ne ((restore a ha).symm.trans ((congrArg (· &&& s.mask) e).trans (restore b hb)))

private theorem enumSpec (ss : List (Star m))
    (h : ∀ s ∈ ss, s.pairs.Nodup ∧ ∀ p ∈ s.pairs, p &&& s.mask = p) :
    (enumerateFactors ss).Nodup ∧ ∀ x ∈ enumerateFactors ss,
      x &&& support ss = x ∧ ∀ t ∈ ss, x &&& t.mask ∈ t.pairs := by
  induction ss with
  | nil => simp [enumerateFactors, enumerateChoices, support]
  | cons s ss ih =>
    obtain ⟨hn,hs⟩ := h s (by simp)
    obtain ⟨hnu,hu⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have ret (x : BitVec m) (hx : x ∈ enumerateFactors ss) (z : BitVec m)
        (hz : z ∈ extend s (support ss) x) := extendSpec (hu x hx).1 hs hz
    change ((enumerateFactors ss).flatMap (extend s (support ss))).Nodup ∧
      ∀ z ∈ (enumerateFactors ss).flatMap (extend s (support ss)), _
    constructor
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun x _ => extendUnique _ _ hn hs, List.Pairwise.imp_of_mem ?_ hnu⟩
      intro a b ha hb ne x hx y hy e
      subst y
      exact ne ((ret a ha x hx).1.symm.trans (ret b hb x hy).1)
    · intro z hz
      obtain ⟨x,hx,hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨hk,hm,hz⟩ := ret x hx z hz
      refine ⟨hz, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hm
      · have eq : z &&& t.mask = x &&& t.mask := by
          rw [← hk, BitVec.and_assoc, BitVec.and_comm (support ss), within ht]
        rw [eq]
        exact (hu x hx).2 _ ht

theorem factorsOK_of_localOK (G : Presentation m) (h : localOK G) : factorsOK G := by
  simp only [localOK, factorsOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem] at h ⊢
  obtain ⟨hn,hs⟩ := enumSpec G.stars h.2
  exact ⟨⟨h.1,hn⟩,fun x hx => (hs x hx).2⟩

theorem factorsOKP10 : factorsOK P10 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKJ3 : factorsOK J3 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKJ5 : factorsOK J5 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKB12 : factorsOK B12 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKB13 : factorsOK B13 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKB14 : factorsOK B14 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKB15 : factorsOK B15 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKB22 : factorsOK B22 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKB23 : factorsOK B23 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKB24 : factorsOK B24 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKB25 : factorsOK B25 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKLou1 : factorsOK Lou1 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKLou2 : factorsOK Lou2 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKG3 : factorsOK G3 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKTG3 : factorsOK TG3 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKF1 : factorsOK F1 := factorsOK_of_localOK _ (by decide +kernel)
theorem factorsOKF2 : factorsOK F2 := factorsOK_of_localOK _ (by decide +kernel)

end SnarkRank.Census
