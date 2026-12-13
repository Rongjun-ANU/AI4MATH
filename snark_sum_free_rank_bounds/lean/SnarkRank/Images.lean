import SnarkRank.Blanusa
/-! Section 3.2. Complete local images, periods, maximality, and caps.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Bl
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 15000000

def FullImage {r} (I : BitVec r → Bool) :=
  (List.ofFn fun i : Fin (2^r) => BitVec.ofFin i).filter I

def Maximal {r} (I : BitVec r → Bool) : Prop :=
  ∀ x, I x = true ∨ ∃ a, I a = true ∧ I (x ^^^ a) = true

def Aperiodic {r} (I : BitVec r → Bool) : Prop :=
  ∀ v, v ≠ 0 → ∃ x, I x = true ∧ I (x ^^^ v) = false

def state (x : Pole) : Nat := 15 ^^^ (x.toNat >>> 25)
def counts (xs : List Pole) := (List.range 16).map fun n => (xs.map state).count n

/-- Bit e is the added edge pq. -/
def cap (x : Pole) (e : Bool) : Bool :=
  star true x[25] x[26] e && star true x[27] x[28] e
def capped (xs : List Pole) :=
  xs.flatMap fun x => ([false,true].filter (cap x)).map fun e => (x,e)

theorem cap_exact {xs : List Pole} {s} (exactF : ∀ x, valid s true x = true ↔ x ∈ xs) (x e) :
    (x,e) ∈ capped xs ↔ valid s true x = true ∧ cap x e = true := by
  cases e <;> simp [capped,exactF,List.mem_flatMap]

theorem localImage1 (v : BitVec 5) :
    I1 v = true ↔ ∃ x, valid false true x = true ∧ phi1 x = v := by
  constructor
  · have h : ∀ y : BitVec 5, I1 y = true → fs1.any (fun x => phi1 x == y) = true := by decide +kernel
    intro hv
    obtain ⟨x,hx,e⟩ := List.any_eq_true.mp (h v hv)
    exact ⟨x,(complete1 _).mpr hx,beq_iff_eq.mp e⟩
  · rintro ⟨x,hx,rfl⟩
    exact phi1_image _ hx

theorem extremal1 : (FullImage I1).length = 9 ∧ Maximal I1 ∧ Aperiodic I1 := by
  unfold Maximal Aperiodic
  decide +kernel

theorem boundary1 : fs1.Nodup ∧ fs1.length = 38 ∧
    counts fs1 = [8,0,0,4,0,4,4,0,0,4,4,0,6,0,0,4] := by decide +kernel

private theorem sortedStates (xs : List Nat)
    (nd : xs.Nodup) (l : ∀ x ∈ xs, x ∈ [0,5,6,9,10])
    (r : ∀ x ∈ [0,5,6,9,10], x ∈ xs) : xs.mergeSort = [0,5,6,9,10] := by
  have p := (List.perm_ext_iff_of_nodup nd (by decide : [0,5,6,9,10].Nodup)).mpr
    (fun x => ⟨l x,r x⟩)
  let le := fun x y : Nat => decide (x ≤ y)
  have h : (xs.mergeSort le).Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort (le:=le) (by simp [le]; omega) (by simp [le]; omega) xs
  exact List.Perm.eq_of_pairwise (fun a b _ _ => by simp [le]; omega) h
    (by decide) ((List.mergeSort_perm xs le).trans p)

theorem strict1 : (capped fs1).length = 24 ∧
    (((capped fs1).map (fun p => state p.1)).eraseDups.mergeSort) = [0,5,6,9,10] ∧
    ((capped fs1).map (fun p => phi1 p.1)).eraseDups.length = 5 ∧
    ((capped fs1).map (fun p => phi1 p.1)).eraseDups.length < (FullImage I1).length := by
  refine ⟨by decide +kernel,sortedStates _ ?_ ?_ ?_,by decide +kernel⟩
  all_goals decide +kernel

theorem globalImage1 {m} {ss : List (Star m)} (e : Fin 29 → Fin m)
    (copy : ∀ a ∈ localStars false, relabel e a ∈ ss)
    (x : BitVec m) (h : (ambient ss).factor x) :
    I1 (phi1 (restrictTo e x)) :=
  phi1_image _ (restriction ss false true e copy _ h)

theorem localImage2 (v : BitVec 6) :
    I2 v = true ↔ ∃ x, valid true true x = true ∧ phi2 x = v := by
  constructor
  · have h : ∀ y : BitVec 6, I2 y = true → fs2.any (fun x => phi2 x == y) = true := by decide +kernel
    intro hv
    obtain ⟨x,hx,e⟩ := List.any_eq_true.mp (h v hv)
    exact ⟨x,(complete2 _).mpr hx,beq_iff_eq.mp e⟩
  · rintro ⟨x,hx,rfl⟩
    exact phi2_image _ hx

theorem extremal2 : (FullImage I2).length = 17 ∧ Maximal I2 ∧ Aperiodic I2 := by
  unfold Maximal Aperiodic
  decide +kernel

theorem boundary2 : fs2.Nodup ∧ fs2.length = 38 ∧
    counts fs2 = [8,0,0,4,0,4,4,0,0,4,4,0,7,0,0,3] := by decide +kernel

theorem strict2 : (capped fs2).length = 24 ∧
    (((capped fs2).map (fun p => state p.1)).eraseDups.mergeSort) = [0,5,6,9,10] ∧
    ((capped fs2).map (fun p => phi2 p.1)).eraseDups.length = 9 ∧
    ((capped fs2).map (fun p => phi2 p.1)).eraseDups.length < (FullImage I2).length := by
  refine ⟨by decide +kernel,sortedStates _ ?_ ?_ ?_,by decide +kernel⟩
  all_goals decide +kernel

theorem globalImage2 {m} {ss : List (Star m)} (e : Fin 29 → Fin m)
    (copy : ∀ a ∈ localStars true, relabel e a ∈ ss)
    (x : BitVec m) (h : (ambient ss).factor x) :
    I2 (phi2 (restrictTo e x)) :=
  phi2_image _ (restriction ss true true e copy _ h)

def cylinder (x : BitVec 6) := ([1,2,4,8,15] : List Nat).contains (x.toNat % 16)
def puncture (x : BitVec 6) := cylinder x && x != 1

theorem example19 : (FullImage puncture).length = 19 ∧ Aperiodic puncture ∧
    (∀ x, puncture x → cylinder x = true) ∧ puncture 1 = false ∧ cylinder 1 = true ∧
    (∀ x y, cylinder x → cylinder y → cylinder (x ^^^ y) = false) := by
  unfold Aperiodic
  decide +kernel
end SnarkRank.Bl
