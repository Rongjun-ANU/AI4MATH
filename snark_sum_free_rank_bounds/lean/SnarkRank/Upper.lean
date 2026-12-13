import SnarkRank.Local
/-! Section 3.2. Explicit linear maps and witnesses for strict containment.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Bl
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def phi1 (x : Pole) : BitVec 5 :=
  BitVec.ofBool (x[9]) ++
  BitVec.ofBool (x[24] ^^ x[12] ^^ x[10] ^^ x[8]) ++
  BitVec.ofBool (x[28] ^^ x[24] ^^ x[20]) ++
  BitVec.ofBool (x[28] ^^ x[27]) ++
  BitVec.ofBool (x[28] ^^ x[22] ^^ x[24] ^^ x[21])

def I1 (x : BitVec 5) : Bool := x == 9 || x == 12 || x == 13 || x == 19 || x == 24 || x == 25 || x == 27 || x == 28 || x == 29
def J1 (x : BitVec 4) : Bool := x == 6 || x == 9 || x == 12 || x == 13 || x == 14

theorem phi1_add (x y) : phi1 (x ^^^ y) = phi1 x ^^^ phi1 y := by
  unfold phi1
  repeat rw [BitVec.xor_append]
  simp only [BitVec.getElem_xor,BitVec.ofBool_xor_ofBool]
  simp only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem phi1_image (x) (h : valid false true x) : I1 (phi1 x) := by
  have ok : fs1.all (fun y => I1 (phi1 y)) := by decide +kernel
  exact List.all_eq_true.mp ok x ((complete1 x).mp h)

theorem I1_free (a b c) (ha : I1 a) (hb : I1 b) (hc : I1 c) : a ^^^ b ^^^ c ≠ 0 := by
  have ok : ∀ x : BitVec 5, I1 x → ∀ y, I1 y → I1 (x ^^^ y) = false := by decide +kernel
  intro h
  have e : c = a ^^^ b := by
    have z := congrArg (· ^^^ c) h
    simpa [BitVec.xor_assoc] using z.symm
  rw [e,ok a ha b hb] at hc
  contradiction

theorem upper1 : (localModel false).Admits 5 :=
  ⟨phi1,fun x y _ _ => phi1_add x y,fun _ _ _ ha hb hc =>
    I1_free _ _ _ (phi1_image _ ha) (phi1_image _ hb) (phi1_image _ hc)⟩

def short1 (x : Vec) : BitVec 4 := (phi1 x.1).extractLsb' 1 4

theorem short1_image (x) (h : check false true 0 x) : J1 (short1 x) := by
  rcases x with ⟨x, _ | ⟨v,vs⟩⟩
  · simp only [check,List.length_nil,beq_self_eq_true,Bool.true_and,trail] at h
    have ok : fs1.all (fun y => !(L y == M y) || J1 (short1 (y,[]))) := by decide +kernel
    have t := List.all_eq_true.mp ok x ((complete1 x).mp (Bool.and_eq_true _ _ |>.mp h).1)
    simpa only [(Bool.and_eq_true _ _ |>.mp h).2,Bool.not_true,Bool.false_or] using t
  · simp [check] at h

theorem J1_free (a b c) (ha : J1 a) (hb : J1 b) (hc : J1 c) : a ^^^ b ^^^ c ≠ 0 := by
  have ok : ∀ x : BitVec 4, J1 x → ∀ y, J1 y → J1 (x ^^^ y) = false := by decide +kernel
  intro h
  have e : c = a ^^^ b := by
    have z := congrArg (· ^^^ c) h
    simpa [BitVec.xor_assoc] using z.symm
  rw [e,ok a ha b hb] at hc
  contradiction

theorem shortUpper1 : (graph false 0).Admits 4 := by
  refine ⟨short1, ?_,fun _ _ _ ha hb hc =>
    J1_free _ _ _ (short1_image _ ha) (short1_image _ hb) (short1_image _ hc)⟩
  intro x y _ _
  change short1 (plus x y) = _
  simp only [short1,plus,phi1_add,BitVec.extractLsb'_xor]

def phi2 (x : Pole) : BitVec 6 :=
  BitVec.ofBool (x[12] ^^ x[24] ^^ x[10]) ++
  BitVec.ofBool (x[28] ^^ x[24] ^^ x[20]) ++
  BitVec.ofBool (x[12] ^^ x[11] ^^ x[24] ^^ x[8]) ++
  BitVec.ofBool (x[28] ^^ x[27]) ++
  BitVec.ofBool (x[12] ^^ x[24] ^^ x[26]) ++
  BitVec.ofBool (x[28] ^^ x[22] ^^ x[24] ^^ x[21])

def I2 (x : BitVec 6) : Bool := x == 9 || x == 11 || x == 13 || x == 24 || x == 25 || x == 26 || x == 27 || x == 32 || x == 33 || x == 35 || x == 37 || x == 39 || x == 47 || x == 48 || x == 49 || x == 50 || x == 51
def J2 (x : BitVec 5) : Bool := x == 6 || x == 12 || x == 13 || x == 16 || x == 18 || x == 19 || x == 23 || x == 24 || x == 25

theorem phi2_add (x y) : phi2 (x ^^^ y) = phi2 x ^^^ phi2 y := by
  unfold phi2
  repeat rw [BitVec.xor_append]
  simp only [BitVec.getElem_xor,BitVec.ofBool_xor_ofBool]
  simp only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem phi2_image (x) (h : valid true true x) : I2 (phi2 x) := by
  have ok : fs2.all (fun y => I2 (phi2 y)) := by decide +kernel
  exact List.all_eq_true.mp ok x ((complete2 x).mp h)

theorem I2_free (a b c) (ha : I2 a) (hb : I2 b) (hc : I2 c) : a ^^^ b ^^^ c ≠ 0 := by
  have ok : ∀ x : BitVec 6, I2 x → ∀ y, I2 y → I2 (x ^^^ y) = false := by decide +kernel
  intro h
  have e : c = a ^^^ b := by
    have z := congrArg (· ^^^ c) h
    simpa [BitVec.xor_assoc] using z.symm
  rw [e,ok a ha b hb] at hc
  contradiction

theorem upper2 : (localModel true).Admits 6 :=
  ⟨phi2,fun x y _ _ => phi2_add x y,fun _ _ _ ha hb hc =>
    I2_free _ _ _ (phi2_image _ ha) (phi2_image _ hb) (phi2_image _ hc)⟩

def short2 (x : Vec) : BitVec 5 := (phi2 x.1).extractLsb' 1 5

theorem short2_image (x) (h : check true true 0 x) : J2 (short2 x) := by
  rcases x with ⟨x, _ | ⟨v,vs⟩⟩
  · simp only [check,List.length_nil,beq_self_eq_true,Bool.true_and,trail] at h
    have ok : fs2.all (fun y => !(L y == M y) || J2 (short2 (y,[]))) := by decide +kernel
    have t := List.all_eq_true.mp ok x ((complete2 x).mp (Bool.and_eq_true _ _ |>.mp h).1)
    simpa only [(Bool.and_eq_true _ _ |>.mp h).2,Bool.not_true,Bool.false_or] using t
  · simp [check] at h

theorem J2_free (a b c) (ha : J2 a) (hb : J2 b) (hc : J2 c) : a ^^^ b ^^^ c ≠ 0 := by
  have ok : ∀ x : BitVec 5, J2 x → ∀ y, J2 y → J2 (x ^^^ y) = false := by decide +kernel
  intro h
  have e : c = a ^^^ b := by
    have z := congrArg (· ^^^ c) h
    simpa [BitVec.xor_assoc] using z.symm
  rw [e,ok a ha b hb] at hc
  contradiction

theorem shortUpper2 : (graph true 0).Admits 5 := by
  refine ⟨short2, ?_,fun _ _ _ ha hb hc =>
    J2_free _ _ _ (short2_image _ ha) (short2_image _ hb) (short2_image _ hc)⟩
  intro x y _ _
  change short2 (plus x y) = _
  simp only [short2,plus,phi2_add,BitVec.extractLsb'_xor]

end SnarkRank.Bl
