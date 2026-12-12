-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Incidence
namespace FiveCDC.Graph
variable {n m : Nat}
abbrev Neighbors (n : Nat) := Fin n → Port → Fin n

def neighbors (L : Stars (Fin n) (Fin m)) (ends : Fin m → Fin n × Fin n) : Neighbors n :=
  fun v i => let z := ends (L v i); if z.1 = v then z.2 else z.1

-- An isomorphism may independently reorder the three ports at each vertex.
def Iso (N M : Neighbors n) (f : Equiv.Perm (Fin n)) :=
  ∀ v, ∃ p : Equiv.Perm Port, ∀ i, f (N v i) = M (f v) (p i)
def Automorphisms (N : Neighbors n) := { f : Equiv.Perm (Fin n) // Iso N N f }

def addAll (g : Fin n → Nat) := ((List.finRange n).map g).sum

theorem sum_eq (g : Fin n → Nat) : addAll g = ∑ u, g u := by
  unfold addAll
  rw [← List.sum_toFinset g (List.nodup_finRange _),
    show (List.finRange n).toFinset = Finset.univ by ext i; simp]

theorem sum_invariant (f : Equiv.Perm (Fin n)) (g h : Fin n → Nat) (a : ∀ v, g v = h (f v)) :
    addAll g = addAll h := by
  rw [sum_eq,sum_eq,funext a]; exact Equiv.sum_comp f h

def walks (N : Neighbors n) : Nat → Fin n → Fin n → Nat
  | 0, u, v => if u = v then 1 else 0
  | k+1, u, v => addAll (fun i => walks N k (N u i) v)
def signature (N : Neighbors n) (u v : Fin n) :=
  (walks N 0 u v,walks N 1 u v,walks N 2 u v,walks N 3 u v)
def score (N : Neighbors n) (u v : Fin n) :=
  let (a,b,c,d) := signature N u v
  (if a+b+c+d = 0 then 128 else 0) + (if c = 1 ∧ d > 0 then 8 else 0) + (if d = 3 then 1 else 0)
def tag (N : Neighbors n) (u : Fin n) := addAll (score N u)
def fingerprint (N : Neighbors n) := addAll (tag N)
variable {N M : Neighbors n} {f : Equiv.Perm (Fin n)}

theorem Iso.walk (h : Iso N M f) (k : Nat) (u v) :
    walks N k u v = walks M k (f u) (f v) := by
  induction k generalizing u with
  | zero => simp [walks]
  | succ k ih =>
    obtain ⟨p,a⟩ := h u
    rw [walks, walks]
    exact sum_invariant p _ _ fun i => by rw [ih,a]

theorem Iso.sign (h : Iso N M f) (u v) : signature N u v = signature M (f u) (f v) := by
  simp only [signature,h.walk]
theorem Iso.tags (h : Iso N M f) (u) : tag N u = tag M (f u) :=
  sum_invariant f _ _ fun v => by unfold score; rw [h.sign]
theorem Iso.invariant (h : Iso N M f) : fingerprint N = fingerprint M :=
  sum_invariant f _ _ h.tags

-- A two-vertex base separates the vertices using walk counts.
def Base (N : Neighbors n) (a b : Fin n) := ∀ u v, tag N u = tag N v →
  signature N u a = signature N v a → signature N u b = signature N v b → u = v
instance (N : Neighbors n) (a b : Fin n) : Decidable (Base N a b) := by unfold Base; infer_instance

theorem Base.unique {a b} (d : Base N a b) {g : Equiv.Perm (Fin n)} (hf : Iso N N f)
    (hg : Iso N N g) (x : f a = g a) (y : f b = g b) : f = g := by
  apply Equiv.ext
  intro v
  apply g.injective
  let u := g.symm (f v)
  have q : g u = f v := g.apply_symm_apply _
  have e : u = v := d u v (by rw [hg.tags,q,← hf.tags])
    (by rw [hg.sign,q,← x,← hf.sign]) (by rw [hg.sign,q,← y,← hf.sign])
  rw [e] at q; exact congrArg g q.symm

def Test {k : Nat} (N : Neighbors n) (r : Fin k → Fin n → Fin n) (a b : Fin n) :=
  (∀ v i j, N v i = N v j → i = j) ∧
  (∀ t u v, r t u = r t v → u = v) ∧
  (∀ t v i, ∃ j, r t (N v i) = N (r t v) j) ∧
  (∀ s t, r s a = r t a → r s b = r t b → s = t) ∧ Base N a b ∧
  ∀ u v, tag N u = tag N a → tag N v = tag N b → signature N u v = signature N a b →
    ∃ t, u = r t a ∧ v = r t b
instance {k : Nat} (N : Neighbors n) (r : Fin k → Fin n → Fin n) (a b : Fin n) :
    Decidable (Test N r a b) := by unfold Test; infer_instance

noncomputable def permOf {α : Type} [Fintype α] (r : α → α) (h : Function.Injective r) : Equiv.Perm α :=
  Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨h,rfl⟩)
variable {k : Nat} {r : Fin k → Fin n → Fin n} {a b : Fin n}
noncomputable def Test.perm (d : Test N r a b) (t) := permOf (r t) (fun _ _ => d.2.1 t _ _)
theorem Test.iso (d : Test N r a b) (t) : Iso N N (d.perm t) := by
  intro v
  choose g e using d.2.2.1 t v
  have i : Function.Injective g := by
    intro x y h
    apply d.1 v
    apply d.2.1 t
    rw [e,e,h]
  exact ⟨permOf g i,e⟩
theorem Test.all (d : Test N r a b) (h : Iso N N f) : ∃ t, f = d.perm t := by
  obtain ⟨t,u,v⟩ := d.2.2.2.2.2 (f a) (f b) (h.tags a).symm (h.tags b).symm (h.sign a b).symm
  exact ⟨t,d.2.2.2.2.1.unique h (d.iso t) u v⟩
noncomputable def Test.equiv (d : Test N r a b) : Fin k ≃ Automorphisms N := by
  apply Equiv.ofBijective (fun t => ⟨d.perm t,d.iso t⟩)
  constructor
  · intro u v h
    have e : d.perm u = d.perm v := congrArg Subtype.val h
    exact d.2.2.2.1 u v (DFunLike.congr_fun e a) (DFunLike.congr_fun e b)
  · rintro ⟨g,h⟩
    obtain ⟨t,rfl⟩ := d.all h
    exact ⟨t,rfl⟩

end FiveCDC.Graph
