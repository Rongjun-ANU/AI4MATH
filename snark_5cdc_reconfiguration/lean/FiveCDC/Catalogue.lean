-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Petersen

namespace FiveCDC.P
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def val (x : Index) (i : Col) : M :=
  pick (match i.val with
    | 0 => 2499601726646754411501745553625543777661625405135679199451184753574521496040306501705057628021362663284280466191237772452776994858631547776546015148918080524963581754060591275710789130459653748167861400121124233286133696897070
    | 1 => 2970886363728473347276983530177884435397711186936156909298587249647588573782692226198603423609845864614339294053520181457493138110849810957931405803990808376103876254439637744981991315007857522295039167300264709541477270854149
    | 2 => 629568748558956382188094917314850017765689954359388509035394517557102903448482175164016256461455102550071003046846641861713394756574254936472390735791139235438962677358566100712814752574683372331832528256222016342660552442243
    | 3 => 2286007662747721589242334606314075287544822762586058714274399157406982532457189425727214490767809039959058392523665634495525359250098065248277416502406076603383286903095768003146579946451063853715338838038715349883078558877400
    | _ => 3458708541383805750114476405861885947396187808877435686030125774038924677730625984154314811465504486807275645035644329716099969561587519745966613934147047262097406180735759030830097847691177880635794454175187276997773325270384) (x.2.val + if x.1 then 25 else 0)
def rep (x : Index) : Lab E := fun i => bits (val x i)

def wt (a b c d e : Bool) := a.toNat + b.toNat + c.toNat + d.toNat + e.toNat = 2
instance (a b c d e : Bool) : Decidable (wt a b c d e) := by unfold wt; infer_instance
def check (x : Index) := (∀ i : Col, evenTest (val x i) ∧ val x i ≠ 0) ∧
  ∀ e : E, wt (rep x 0 e) (rep x 1 e) (rep x 2 e) (rep x 3 e) (rep x 4 e)
instance (x : Index) : Decidable (check x) := by unfold check; infer_instance

theorem checked : ∀ b : Bool, ∀ u : Fin 25, check (b,u) := by decide +kernel
theorem good (x : Index) : Valid petersen (rep x) :=
  ⟨fun i => ((checked x.1 x.2).1 i).1, fun e => two_eq.mpr ((checked x.1 x.2).2 e)⟩

-- Weight two on every edge implies parity and determines slot 4.
def parity (a b c d : M) := a ^^^ b ^^^ c ^^^ d
def trial (a b c d : M) :=
  a &&& b &&& c = 0 ∧ (d ||| parity a b c d) = ~~~((a &&& b) ||| (b &&& c) ||| (a &&& c))
instance (a b c d : M) : Decidable (trial a b c d) := by unfold trial; infer_instance

theorem needed {a b c d e : M}
    (h : ∀ t : E, wt (bits a t) (bits b t) (bits c t) (bits d t) (bits e t)) :
    trial a b c d ∧ e = parity a b c d := by
  have test : ∀ a b c d e : Bool, wt a b c d e →
      (a && b && c) = false ∧ (d || (a ^^ b ^^ c ^^ d)) = !((a && b) || (b && c) || (a && c)) ∧
      e = (a ^^ b ^^ c ^^ d) := by decide
  have t (i : ℕ) (hi : i < 15) := test _ _ _ _ _ (h ⟨i,hi⟩)
  refine ⟨⟨?_,?_⟩,?_⟩ <;> apply BitVec.eq_of_getElem_eq <;> intro i hi
  · simpa [bits] using (t i hi).1
  · simpa [bits,parity] using (t i hi).2.1
  · simpa [bits,parity] using (t i hi).2.2

def matchesRow (a b c d : M) (x : Index) :=
  a = val x 0 ∧ b = val x 1 ∧ c = val x 2 ∧
    ((d = val x 3 ∧ parity a b c d = val x 4) ∨
     (d = val x 4 ∧ parity a b c d = val x 3))
instance (a b c d : M) (x : Index) : Decidable (matchesRow a b c d x) := by
  unfold matchesRow; infer_instance

def listed (i j k l : Fin 16) : Prop :=
  let a := row false true i
  let b := row true false j
  let c := row true true k
  let d := row false false l
  trial a b c d → ∃ q : Bool, ∃ n : Fin 25, matchesRow a b c d (q,n)
instance (i j k l : Fin 16) : Decidable (listed i j k l) := by unfold listed; dsimp only; infer_instance

theorem catalogue : ∀ i j k l : Fin 16, listed i j k l := by decide +kernel

theorem exhaustive (A : Lab E) (v : Valid petersen A) : ∃ x, Same (rep x) A := by
  obtain ⟨σ,h⟩ := frame_exists (isStar 0) v
  have at0 (i : Col) : A (σ i) 0 = patternB i 0 := h i 0
  have at1 (i : Col) : A (σ i) 1 = patternB i 1 := h i 1
  have r (i : Col) : ∃ j, A (σ i) = bits (row (patternB i 0) (patternB i 1) j) := by
    simpa only [at0,at1] using encode _ (v.1 (σ i))
  obtain ⟨i,hi⟩ := r 0
  obtain ⟨j,hj⟩ := r 1
  obtain ⟨k,hk⟩ := r 2
  obtain ⟨l,hl⟩ := r 3
  obtain ⟨m,hm⟩ := r 4
  let a := row false true i
  let b := row true false j
  let c := row true true k
  let d := row false false l
  let e := row false false m
  have ht (z : E) : wt (bits a z) (bits b z) (bits c z) (bits d z) (bits e z) := by
    have h' := two_eq.mp ((v.2 z).perm σ)
    simp only [weight5, hi,hj,hk,hl,hm] at h'
    exact h'
  obtain ⟨t,eq⟩ := needed ht
  obtain ⟨q,n,ra,rb,rc,rest⟩ := catalogue i j k l t
  let x : Index := (q,n)
  have h0 : A (σ 0) = rep x 0 := hi.trans (congrArg bits ra)
  have h1 : A (σ 1) = rep x 1 := hj.trans (congrArg bits rb)
  have h2 : A (σ 2) = rep x 2 := hk.trans (congrArg bits rc)
  have r1 : Same A (A ∘ σ) := ⟨σ,fun _ => rfl⟩
  refine ⟨x,Same.trans ?_ r1.symm⟩
  rcases rest with ⟨u,w⟩ | ⟨u,w⟩
  · have h3 : A (σ 3) = rep x 3 := hl.trans (congrArg bits u)
    have h4 : A (σ 4) = rep x 4 := hm.trans (congrArg bits (eq.trans w))
    refine ⟨Equiv.refl _,fun z => ?_⟩
    fin_cases z <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
  · have h3 : A (σ 3) = rep x 4 := hl.trans (congrArg bits u)
    have h4 : A (σ 4) = rep x 3 := hm.trans (congrArg bits (eq.trans w))
    refine ⟨Equiv.swap 3 4,fun z => ?_⟩
    fin_cases z <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4

theorem noFour : NoFour petersen := by
  intro A v i z
  obtain ⟨x,σ,h⟩ := exhaustive A v
  exact ((checked x.1 x.2).1 (σ i)).2 (bits_inj ((h i).symm.trans (z.trans bits_zero.symm)))

end FiveCDC.P
