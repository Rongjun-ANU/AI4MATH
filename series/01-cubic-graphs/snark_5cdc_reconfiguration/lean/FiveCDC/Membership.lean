-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.EvenTable
namespace FiveCDC.Graph
variable {n m k : Nat} {L : Stars (Fin n) (Fin m)} {ends : Fin m → Fin n × Fin n}

def edgeSet (s : Nat) : Bits (Fin m) := fun e => s.testBit e.val
def CycleTest (L : Stars (Fin n) (Fin m)) (ends : Fin m → Fin n × Fin n)
    (x : Bits (Fin m)) (l : List (Fin m)) :=
  (∀ v, (x (L v 0) ^^ x (L v 1) ^^ x (L v 2)) = false) ∧ Trail ends x l
instance (L : Stars (Fin n) (Fin m)) (ends : Fin m → Fin n × Fin n)
    (x : Bits (Fin m)) (l : List (Fin m)) : Decidable (CycleTest L ends x l) :=
  by unfold CycleTest; infer_instance

theorem cut_witness (c : Inc L ends) (b : Bits (Fin n)) (t : Bool)
    (s : Nat) (l : List (Fin m)) (q : CycleTest L ends (edgeSet s) l)
    (a : ∀ e, edgeSet s e = true → b (ends e).1 = t ∧ b (ends e).2 = t) :
    containsCycle L b t := by
  refine ⟨_,c.circuit q.1 q.2,?_⟩
  intro e h v u
  rcases (c.incidence _ _).mp u with rfl|rfl
  · exact (a _ h).1
  · exact (a _ h).2

def Girth (L : Stars (Fin n) (Fin m)) (g : Nat) :=
  (∀ x, Circuit (code L) x → g ≤ number x) ∧ ∃ x, Circuit (code L) x ∧ number x = g

structure SnarkAt (L : Stars (Fin n) (Fin m)) (ends : Fin m → Fin n × Fin n) (k : Nat) : Prop where
  incidence : Inc L ends
  connected : Strong L
  girth : Girth L 5
  cyclic : Cyclic L ends k
  bound : 4 ≤ k
  chromatic : IndexFour L
  noFour : NoFour (code L)

-- Spanning complements are precisely the perfect matchings.
def Matching (L : Stars (Fin n) (Fin m)) (x : Bits (Fin m)) :=
  ∀ v, degree (L v) x = 1

theorem matching_iff (x : Bits (Fin m)) :
    Spanning L x ↔ Matching L (fun i => !(x i)) := by
  have a : ∀ x y z : Bool, ((x ^^ y ^^ z) = false ∧ (x || y || z) = true) ↔
      (!x).toNat + (!y).toNat + (!z).toNat = 1 := by decide
  constructor
  · exact fun h v => (a _ _ _).mp ⟨h.1 v,h.2 v⟩
  · intro h
    exact ⟨fun v => ((a _ _ _).mpr (h v)).1,fun v => ((a _ _ _).mpr (h v)).2⟩
def complementMatching (L : Stars (Fin n) (Fin m)) :
    {x // Spanning L x} ≃ {y // Matching L y} where
  toFun x := ⟨_,(matching_iff _).mp x.property⟩
  invFun y := ⟨fun e => !(y.val e),(matching_iff _).mpr (by simpa using y.property)⟩
  left_inv := fun _ => Subtype.ext (funext fun _ => Bool.not_not _)
  right_inv := fun _ => Subtype.ext (funext fun _ => Bool.not_not _)

theorem four_of_table (L : Stars (Fin n) (Fin m)) (x : Fin m → Fin 4)
    (h : ∀ v i j, x (L v i) = x (L v j) → i = j) : Colorable L 4 :=
  ⟨x,fun v _ _ => h v _ _⟩
end FiveCDC.Graph
