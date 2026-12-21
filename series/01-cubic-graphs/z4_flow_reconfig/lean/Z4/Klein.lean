-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Components
import Z4.Triangle
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Cyclic

noncomputable section

-- x.1 locates colour 1, the bit orders colours 2 and 3.
abbrev K := P × Bool
def second (x : K) : P :=
  if x.1 = 0 then (if x.2 then 1 else 2)
  else if x.1 = 1 then (if x.2 then 0 else 2) else (if x.2 then 0 else 1)
def kv (x : K) (i : P) : Int := if i = x.1 then 1 else if i = second x then 2 else 3
def KR : Rule K := ⟨kv,id⟩
theorem kleinBasis : (∀ x : K, ∀ i j, kv x i = kv x j → i = j) ∧
    (∀ p q : P, p ≠ q → ∃ x : K, x.1 = p ∧ second x = q) ∧
    (∀ x y : K, ∃ z : K, (∃ i, kv x i = kv z i) ∧ ∃ i, kv z i = kv y i) := by decide

variable {V : Type} {G : Net V}
def Painted (G : Net V) := ∀ v i, (G.link (v,i)).2 = i
def Unique (G : Net V) := Painted G ∧ ∀ f, Valid G KR f → ∃ x, f = fun _ => x

theorem solid (h : Unique G) {f : V → Z} (hf : Valid G ZR f) :
    ∃ p, ∀ v, (f v).1 = p := by
  obtain ⟨q,hq,nq⟩ := complement hf
  have k (v : V) := kleinBasis.2.1 _ _ (nq v).symm
  let c := fun v => Classical.choose (k v)
  have hc (v) : (c v).1 = (f v).1 ∧ second (c v) = q v := Classical.choose_spec (k v)
  have valid : Valid G KR c := by
    intro v i
    have h₁ := matching hf v i
    have h₂ := hq v i
    dsimp only at h₁ h₂
    simp only [KR,kv,id_eq,(hc _).1,(hc _).2,← h₁,← h₂]
  obtain ⟨x,hx⟩ := h.2 _ valid
  exact ⟨x.1,fun v => (hc v).1.symm.trans (congrArg Prod.fst (congrFun hx v))⟩

theorem triangleK : ∀ a b c : K, kv b 2 = kv a 2 → kv c 1 = kv a 1 →
    kv c 0 = kv b 0 → b = a ∧ c = a := by decide

theorem uniqueTri (u : Unique G) : Unique (tri G) := by
  constructor
  · rintro ⟨v,i⟩ j
    by_cases h : i = j
    · subst j; simp [tri,wire,u.1 v i]
    · simp [tri,wire,h]
  intro f hf
  let c := fun v => f (v,0)
  have same (v : V) (i : P) : f (v,i) = c v := by
    have r := triangleK (f (v,0)) (f (v,1)) (f (v,2))
      (hf (v,0) 2) (hf (v,0) 1) (hf (v,1) 0)
    fin_cases i
    · rfl
    · exact r.1
    · exact r.2
  have hc : Valid G KR c := by
    intro v i
    have e := hf (v,i) i
    simp only [tri,wire,ite_true,same] at e
    exact e
  obtain ⟨x,e⟩ := u.2 c hc
  exact ⟨x,funext fun a => (same a.1 a.2).trans (congrFun e a.1)⟩

variable [Fintype V]
theorem kleinZero (h : Unique G) : Exact G KR 0 := by
  intro b
  refine ⟨fun _ => Nat.zero_le _,fun _ f g hf hg => ?_⟩
  obtain ⟨x,rfl⟩ := h.2 f hf
  obtain ⟨y,rfl⟩ := h.2 g hg
  obtain ⟨z,⟨i,hi⟩,j,hj⟩ := kleinBasis.2.2 x y
  have hz : Valid G KR (fun _ => z) := fun v p => congrArg (kv z) (h.1 v p)
  refine .join (path_of_cost G KR hf hz ?_) (path_of_cost G KR hz hg ?_)
  · exact ((cost_zero KR).mpr (fun _ => ⟨i,hi⟩)).le.trans (Nat.zero_le _)
  · exact ((cost_zero KR).mpr (fun _ => ⟨j,hj⟩)).le.trans (Nat.zero_le _)

theorem compatibleUnique (h : Unique G) (b : Nat) : Compatible G b := by
  intro f g hf hg _
  obtain ⟨p,hp⟩ := solid h hf
  obtain ⟨q,hq⟩ := solid h hg
  have ex : ∀ p q : P, ∃ r : P, r ≠ p ∧ r ≠ q := by decide
  obtain ⟨r,l,t⟩ := ex p q
  exact ⟨fun _ => r, fun v i => by dsimp; rw [h.1 v i],
    fun v => by rw [hp]; exact l,fun v => by rw [hq]; exact t⟩

theorem allBudgets (h : Unique G) (b : Nat) :
    Connected G IR b ↔ Connected G ZR b := connectivity (.inr (compatibleUnique h b))

end
end Cyclic
