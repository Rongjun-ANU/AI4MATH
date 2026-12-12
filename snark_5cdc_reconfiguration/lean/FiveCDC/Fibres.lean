-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Triples
namespace FiveCDC.Parallel
variable {m : Nat} {G : Code (Fin m)} {x y p q : Bits (Fin m)}

theorem pieces {z : Bits (Fin m)} (h : G.even z) (u : z ≠ zeroB) (v : ¬Circuit G z) :
    ∃ p, G.even p ∧ Sub p z ∧ (∃ i, p i = true) ∧ (∃ i, p i = false ∧ z i = true) := by
  obtain ⟨p,k,r⟩ := subcircuit h u
  refine ⟨p,k.1,r,witness k.2.1,?_⟩
  by_contra! d
  have b : Sub z p := fun i t => Bool.eq_true_of_not_eq_false (fun e => d i e t)
  exact v ((r.antisymm b) ▸ k)

def mix {E : Type} (x p q : Bits E) (i : Col) : Bits E :=
  match i.val with
  | 0 => zeroB
  | 1 => x
  | 2 => p
  | 3 => q
  | _ => addB p q

theorem five {A : Cover G} (u : G.even x) (v : G.even y)
    (f : ∀ e, (x e && y e) = false)
    (g : ∀ e, (x e || y e) = diff A.val 3 4 e)
    (nx : x ≠ zeroB) (ny : y ≠ zeroB) (hx : ¬Circuit G x) (hy : ¬Circuit G y) :
    ∃ z : Col → State G, Function.Injective z ∧ ∀ i, Under (z i) (fun b => A.val (front b)) := by
  obtain ⟨p,a,b,⟨i,c⟩,⟨j,d,e⟩⟩ := pieces u nx hx
  obtain ⟨q,r,s,⟨l,t⟩,⟨o,w,k⟩⟩ := pieces v ny hy
  have n (i) (a : x i = true) : q i = false := by
    apply Bool.eq_false_iff.mpr
    intro b
    have z := f i
    rw [a,s _ b] at z; contradiction
  have n' (i) (a : y i = true) : x i = false ∧ p i = false := by
    have h := f i
    rw [a,Bool.and_true] at h
    exact ⟨h,Bool.eq_false_iff.mpr (fun u => by rw [b _ u] at h; contradiction)⟩
  have ev (i) : G.even (mix x p q i) := by
    fin_cases i
    · exact G.nil
    · exact u
    · exact a
    · exact r
    · exact G.plus a r
  have sub (i) : Sub (mix x p q i) (diff A.val 3 4) := by
    intro z h
    rw [← g]
    by_contra! t
    have cx : x z = false := by cases he : x z <;> simp_all only [Bool.true_or]
    have cy : y z = false := by simpa [cx] using t
    have cp : p z = false := Bool.eq_false_iff.mpr (fun l => by rw [b _ l] at cx; contradiction)
    have cq : q z = false := Bool.eq_false_iff.mpr (fun l => by rw [s _ l] at cy; contradiction)
    fin_cases i <;> simp [mix,zeroB,addB,cx,cp,cq] at h
  let B := fun i => flip A.val 3 4 (mix x p q i)
  have good (i) : Valid G (B i) := by
    constructor
    · intro z
      unfold B
      by_cases h : z = 3
      · rw [h,flip_first (sub i)]; exact G.plus (A.property.1 _) (ev i)
      by_cases h' : z = 4
      · rw [h',flip_second (sub i)]; exact G.plus (A.property.1 _) (ev i)
      rw [flip_other h h']; exact A.property.1 _
    intro e
    unfold B
    cases h : mix x p q i e
    · simpa only [flip,h,Bool.false_eq_true,↓reduceIte] using A.property.2 e
    · simpa only [flip,h,↓reduceIte] using (A.property.2 e).perm (Equiv.swap 3 4)
  have fix (i a) (h : a ≠ 3) (z : a ≠ 4) : B i a = A.val a := flip_other h z
  have off (i) : mix x p q i o = false := by
    fin_cases i <;> simp [mix,zeroB,addB,(n' o k).1,(n' o k).2,w]
  let lit (x p q : Bool) (a : Col) := (mix (fun _ : Unit => x) (fun _ => p) (fun _ => q) a ())
  have inject : ∀ a b : Col,
      lit true true false a = lit true true false b →
      lit true false false a = lit true false false b →
      lit false false true a = lit false false true b → a = b := by decide +kernel
  let R (i) : Cover G := ⟨B i,good i⟩
  refine ⟨fun i => state (R i),?_,fun i => ⟨R i,rfl,fun j => fix _ _ ?_ ?_⟩⟩
  · intro h z eq
    have p' : Same (B h) (B z) := state_eq.mp eq
    rcases cancel_slots p' (show (3 : Col) ≠ 4 by decide)
      (fun a t w => (fix z a t w).trans (fix h a t w).symm) with zz|zz
    · unfold B at zz
      rw [flip_first (sub h),flip_first (sub z)] at zz
      have l' (a) : mix x p q h a = mix x p q z a :=
        (show ∀ a b c : Bool, (a ^^ c) = (a ^^ b) → b = c by decide) _ _ _ (congrFun zz a)
      have test (a) : lit (x a) (p a) (q a) h = lit (x a) (p a) (q a) z := by
        have y (j) : lit (x a) (p a) (q a) j = mix x p q j a := by fin_cases j <;> rfl
        rw [y,y,l']
      exact inject _ _ (by simpa only [b i c,c,n i (b i c)] using test i)
        (by simpa only [e,d,n j e] using test j) (by simpa only [(n' l (s l t)).1,(n' l (s l t)).2,t] using test l)
    · have y := congrFun zz o
      have v := g o
      simp [B,flip,off] at y
      simp [diff,addB,k,y] at v
  · exact (show ∀ b, front b ≠ 3 by decide) _
  · exact (show ∀ b, front b ≠ 4 by decide) _
end FiveCDC.Parallel
