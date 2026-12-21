-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.BaselineCuts
import FiveCDC.FlowerSnark
import FiveCDC.Faces
namespace FiveCDC.Graph
variable {n m k : Nat} {L : Stars (Fin n) (Fin m)} {ends : Fin m → Fin n × Fin n}
-- A traversal records true when leaving the first endpoint. Every
-- incident vertex has one outgoing edge of the face.
def leaveAt (L : Stars (Fin n) (Fin m)) (ends : Fin m → Fin n × Fin n)
    (x y : Bits (Fin m)) (v : Fin n) (i : Port) :=
  let e := L v i
  x e && (y e == decide ((ends e).1 = v))
def Directed (L : Stars (Fin n) (Fin m)) (ends : Fin m → Fin n × Fin n)
    (x y : Bits (Fin m)) := (∀ e, y e = true → x e = true) ∧
    ∀ v, (leaveAt L ends x y v 0).toNat + (leaveAt L ends x y v 1).toNat +
      (leaveAt L ends x y v 2).toNat =
        (x (L v 0) || x (L v 1) || x (L v 2)).toNat
instance (L : Stars (Fin n) (Fin m)) (ends : Fin m → Fin n × Fin n)
    (x y : Bits (Fin m)) : Decidable (Directed L ends x y) := by unfold Directed; infer_instance

def Compatible (L : Stars (Fin n) (Fin m)) (ends : Fin m → Fin n × Fin n)
    (T : Fin k → Bits (Fin m)) :=
  ∃ d : Fin k → Bits (Fin m), (∀ i, Directed L ends (T i) (d i)) ∧
    ∀ i j, i ≠ j → ∀ e, T i e = true → T j e = true → d i e ≠ d j e
theorem either_way {x a b : Bits (Fin m)} (c : Circuit (code L) x)
    (p : Directed L ends x a) (q : Directed L ends x b) : a = b ∨ a = addB x b := by
  have z (i) (v) : addB a b (L v i) =
      (leaveAt L ends x a v i ^^ leaveAt L ends x b v i) :=
    (show ∀ x a b t : Bool, (a = true → x = true) → (b = true → x = true) →
      (a ^^ b) = ((x && (a == t)) ^^ (x && (b == t))) by decide) _ _ _ _ (p.1 _) (q.1 _)
  have h : (code L).even (addB a b) := by
    intro v
    rw [z,z,z]
    exact (show ∀ r s t i j k : Bool, r.toNat + s.toNat + t.toNat = i.toNat + j.toNat + k.toNat →
        ((r ^^ i) ^^ (s ^^ j) ^^ (t ^^ k)) = false by decide)
        _ _ _ _ _ _ ((p.2 v).trans (q.2 v).symm)
  have s : Sub (addB a b) x := fun e =>
    (show ∀ x a b : Bool, (a = true → x = true) → (b = true → x = true) →
      (a ^^ b) = true → x = true by decide) _ _ _ (p.1 _) (q.1 _)
  by_cases w : addB a b = zeroB
  · exact .inl (funext fun i => (show ∀ u v : Bool, (u ^^ v) = false → u = v
      by decide) _ _ (congrFun w i))
  exact .inr (funext fun i => (show ∀ u v t : Bool, (u ^^ v) = t → u = (t ^^ v)
    by decide) _ _ _ (congrFun (c.2.2 _ h s w) i))

def reverseBy (T b : Fin k → Bits (Fin m)) (r : Fin (2^k)) (i : Fin k) :=
  if vectors k r i then addB (T i) (b i) else b i
theorem conflict {T : Fin k → Bits (Fin m)} (c : ∀ i, Circuit (code L) (T i))
    (b : Fin k → Bits (Fin m)) (h : ∀ i, Directed L ends (T i) (b i))
    (z : ∀ r, ∃ i j e, i ≠ j ∧ T i e = true ∧ T j e = true ∧
      reverseBy T b r i e = reverseBy T b r j e) : ¬Compatible L ends T := by
  rintro ⟨d,p,q⟩
  classical
  obtain ⟨r,t,w⟩ := Parallel.all_rows k (fun i => decide (d i ≠ b i))
  have eq (i) : reverseBy T b ⟨r,t⟩ i = d i := by
    have y := either_way (c i) (p i) (h i)
    simp only [reverseBy,vectors,w,decide_eq_true_eq]
    split
    · next a => exact (y.resolve_left a).symm
    · next a => exact (not_not.mp a).symm
  obtain ⟨i,j,e,u,v,s,g⟩ := z ⟨r,t⟩
  rw [eq,eq] at g; exact q i j u e v s g
end FiveCDC.Graph
namespace FiveCDC.J
open Graph
def arrowJ (s : Fin 4) (i : Col) : Bits E :=
  edgeSet ([328978,69244032,273752065,155713672,603996681,1081938,21054592,160432392,545931265,301998601,1122825,43024960,273154209,151005448,304123906,672265,71860800,151012488,546308369,289480706][5*s.val+i.val]?.getD 0)
theorem nonorientable (s : Fin 4) : ¬Compatible star ends (A s) :=
  conflict (fun i => (twelve s i).1) (arrowJ s)
    ((show ∀ s i, Directed star ends (A s i) (arrowJ s i) by decide +kernel) s)
    ((show ∀ s r, ∃ i j e, i ≠ j ∧ A s i e = true ∧ A s j e = true ∧
      reverseBy (A s) (arrowJ s) r i e = reverseBy (A s) (arrowJ s) r j e by decide +kernel) s)
end FiveCDC.J

namespace FiveCDC.P
open Graph
def arrowP (s : Bool) (i : Fin 6) : Bits E :=
  edgeSet ([4176,4609,34,9280,257,2056,4162,4616,8328,9217,33,2112][6*s.toNat+i.val]?.getD 0)
def six (s : Bool) (i : Fin 6) := bits (pent s i)
theorem nonorientable (s : Bool) : ¬Compatible star ends (six s) :=
  conflict (fun i => circuit_of_atom ((systems s).1 i).1) (arrowP s)
    ((show ∀ s i, Directed star ends (six s i) (arrowP s i) by decide +kernel) s)
    ((show ∀ s r, ∃ i j e, i ≠ j ∧ six s i e = true ∧ six s j e = true ∧
      reverseBy (six s) (arrowP s) r i e = reverseBy (six s) (arrowP s) r j e by decide +kernel) s)
end FiveCDC.P
