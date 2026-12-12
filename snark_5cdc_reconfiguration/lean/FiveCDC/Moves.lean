-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Catalogue
namespace FiveCDC.P
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def diffM (x : Index) (i j : Col) : M := val x i ^^^ val x j
def changeM (x : Index) (i j : Col) (c : M) (k : Col) :=
  if k = i ∨ k = j then val x k ^^^ c else val x k

def HasRows (f g : Col → M) := ∀ k : Col, ∃ l : Col, f k = g l
instance (f g : Col → M) : Decidable (HasRows f g) := by unfold HasRows; infer_instance
def Jumps (x : Index) (i j : Col) (c : M) (y : Index) :=
  HasRows (val y) (changeM x i j c)
instance (x : Index) (i j : Col) (c : M) (y : Index) : Decidable (Jumps x i j c y) := by
  unfold Jumps; infer_instance

def Proper (t c : M) := c ≠ 0 ∧ c ≠ t ∧ c &&& t = c
instance (t c : M) : Decidable (Proper t c) := by unfold Proper; infer_instance

def left (t : M) : M :=
  match t.toNat with
  | 15261 => 6661
  | 15603 => 4336
  | 22443 => 5672
  | 23902 => 4422
  | 26485 => 10048
  | 27374 => 8238
  | _ => 0
def right (t : M) := t ^^^ left t

theorem options : ∀ a b : Bool, ∀ r : Fin 16, ∀ u v : Bool, ∀ s : Fin 16,
    let t := row a b r
    let c := row u v s
    Proper t c → left t ≠ 0 ∧ (c = left t ∨ c = right t) := by decide +kernel

theorem sub_iff (a b : M) : Sub (bits a) (bits b) ↔ a &&& b = a := by
  constructor
  · intro h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [BitVec.getElem_and]
    exact (show ∀ x y : Bool, (x = true → y = true) → (x && y) = x by decide)
      _ _ (h ⟨i,hi⟩)
  · intro e i h
    have k := congrFun (congrArg bits e) i
    simpa [bits,show a[i.val] = true from h] using k

def Atom (c : M) :=
  evenTest c ∧ c ≠ 0 ∧ ∀ a b : Bool, ∀ r : Fin 16, ¬ Proper c (row a b r)
instance (c : M) : Decidable (Atom c) := by unfold Atom; infer_instance

theorem circuit_of_atom {c : M} (h : Atom c) : Circuit petersen (bits c) := by
  refine ⟨h.1, fun z => h.2.1 (bits_inj (z.trans bits_zero.symm)),?_⟩
  intro y e sub nz
  obtain ⟨r,eq⟩ := encode _ e
  by_contra n
  exact h.2.2 (y 0) (y 1) r ⟨fun z => nz (eq.trans ((congrArg bits z).trans bits_zero)),
    fun z => n (eq.trans (congrArg bits z)), (sub_iff _ _).mp (eq ▸ sub)⟩

def incidenceB (u v : Fin 25) : Bool :=
  let e : E := ⟨(max u.val v.val - 10) % 15,Nat.mod_lt _ (by decide)⟩
  decide (min u.val v.val < 10 ∧ 10 ≤ max u.val v.val ∧
    ((ends e).1.val = min u.val v.val ∨ (ends e).2.val = min u.val v.val))

def AdjP (x y : Index) := x.1 = y.1 ∧ incidenceB x.2 y.2 = true
instance (x y : Index) : Decidable (AdjP x y) := by unfold AdjP; infer_instance

theorem unique_test : ∀ b d : Bool, ∀ u v : Fin 25,
    HasRows (val (b,u)) (val (d,v)) → (b,u) = (d,v) := by decide +kernel

theorem sound_test : ∀ b : Bool, ∀ u : Fin 25, ∀ i j : Col,
    let t := diffM (b,u) i j
    left t ≠ 0 → ∃ v : Fin 25, incidenceB u v = true ∧
      Jumps (b,u) i j (left t) (b,v) ∧ Jumps (b,u) i j (right t) (b,v) := by decide +kernel

theorem complete_test : ∀ b : Bool, ∀ u v : Fin 25, incidenceB u v = true →
    ∃ i j : Col, let t := diffM (b,u) i j
                 left t ≠ 0 ∧ left t &&& t = left t ∧ Atom (left t) ∧
                 Jumps (b,u) i j (left t) (b,v) := by decide +kernel

theorem sep {x y : Index} (h : Same (rep x) (rep y)) : x = y := by
  obtain ⟨σ,h⟩ := h
  exact (unique_test y.1 x.1 y.2 x.2 (fun i => ⟨σ i,bits_inj (h i)⟩)).symm

theorem jumps_same {x y : Index} {i j : Col} {c : M}
    (m : Move petersen (rep x) i j (bits c)) (q : Jumps x i j c y) :
    Same (flip (rep x) i j (bits c)) (rep y) := by
  choose f hf using q
  have eq (k : Col) : rep y k = flip (rep x) i j (bits c) (f k) := by
    unfold rep
    rw [hf,changeM]
    split
    · next h =>
      rcases h with h | h
      · rw [h,bits_xor]; exact (flip_first m.2).symm
      · rw [h,bits_xor]; exact (flip_second m.2).symm
    · next h => exact (flip_other (A := rep x) (x := bits c) (fun r => h (.inl r)) (fun r => h (.inr r))).symm
  have inj : Function.Injective f := by
    intro a b hab
    apply free covered noFour (good y)
    rw [eq,eq,hab]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩),eq⟩

end FiveCDC.P
