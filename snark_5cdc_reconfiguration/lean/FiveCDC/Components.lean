-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Graph
import FiveCDC.Quotients

namespace FiveCDC.Graph
variable {V E : Type} {L : Stars V E} {c h : Bits E} {A : Lab E}

-- A subset of an edge support is closed if it cannot be left via an incident
-- edge of that support. The atoms of this closure system are the components.
def Closed (L : Stars V E) (h c : Bits E) :=
  ∀ v i j, c (L v i) = true → h (L v j) = true → c (L v j) = true
def Component (L : Stars V E) (h c : Bits E) :=
  Sub c h ∧ Closed L h c ∧ c ≠ zeroB ∧
    ∀ y, Sub y c → Closed L h y → y ≠ zeroB → y = c

def degree (p : Port → E) (x : Bits E) :=
  (x (p 0)).toNat + (x (p 1)).toNat + (x (p 2)).toNat

theorem two_regular (ev : (code L).even h) (v : V) :
    degree (L v) h = 0 ∨ degree (L v) h = 2 := by
  exact (show ∀ a b c : Bool, (a ^^ b ^^ c) = false →
    a.toNat+b.toNat+c.toNat = 0 ∨ a.toNat+b.toNat+c.toNat = 2 by decide) _ _ _ (ev v)

theorem closed_iff (ev : (code L).even h) (le : Sub c h) :
    Closed L h c ↔ (code L).even c := by
  constructor
  · intro k v
    by_cases t : ∃ i, c (L v i) = true
    · obtain ⟨i,hi⟩ := t
      have eq (j : Port) : c (L v j) = h (L v j) :=
        Bool.eq_iff_iff.mpr ⟨le _,k v i j hi⟩
      rw [eq,eq,eq]; exact ev v
    · have eq (j : Port) : c (L v j) = false :=
        Bool.eq_false_iff.mpr fun hj => t ⟨j,hj⟩
      rw [eq,eq,eq]; rfl
  · intro ec v i j hi
    have t : touches (L v) c = true := by
      fin_cases i <;> simp_all [touches]
    have eq := same_ports (star L v) ec ev le t j
    rw [eq]; exact id

theorem component_iff (ev : (code L).even h) :
    Component L h c ↔ Circuit (code L) c ∧ Sub c h := by
  constructor
  · rintro ⟨le,k,n,m⟩
    exact ⟨⟨(closed_iff ev le).mp k,n,fun y ey ly ny =>
      m y ly ((closed_iff ev (ly.trans le)).mpr ey) ny⟩,le⟩
  · rintro ⟨⟨ec,n,m⟩,le⟩
    exact ⟨le,(closed_iff ev le).mpr ec,n,fun y ly ky ny =>
      m y ((closed_iff ev (ly.trans le)).mp ky) ly ny⟩

theorem theorem21a (v : Valid (code L) A) (i j : Col) :
    (∀ u, degree (L u) (diff A i j) = 0 ∨ degree (L u) (diff A i j) = 2) ∧
    ∀ x, Component L (diff A i j) x →
      Valid (code L) (flip A i j x) ∧ ∀ σ : Equiv.Perm Col,
        flip (A ∘ σ) (σ.symm i) (σ.symm j) x = flip A i j x ∘ σ := by
  have he : (code L).even (diff A i j) := (code L).plus (v.1 i) (v.1 j)
  refine ⟨two_regular he,fun x hx => ?_⟩
  have m : Move (code L) A i j x := (component_iff he).mp hx
  exact ⟨m.valid v,fun σ => (m.transport σ).2⟩

theorem isolated_iff {G : Code E} (v : Valid G A) :
    (∀ y, ¬ Adj (state ⟨A,v⟩) y) ↔ Frozen G A := by
  constructor
  · intro h i j x m
    by_contra hn
    apply h (state ⟨_,m.valid v⟩)
    exact (adj_state _ _).mpr ⟨hn,.inr ⟨i,j,x,m,Same.refl _⟩⟩
  · intro h y a
    have k := (adj_state (G := G) ⟨A,v⟩ y.out).mp (by
      rw [show state y.out = y from y.out_eq]; exact a)
    rcases k.2 with z|⟨i,j,x,m,f⟩
    · exact k.1 z
    exact k.1 ((h i j x m).trans f)

theorem theorem21b [Fintype E] (v : Valid (code L) A) :
    (∀ y, ¬ Adj (state ⟨A,v⟩) y) ↔
      ∀ i j, ∀ x y, Component L (diff A i j) x → Component L (diff A i j) y → x = y := by
  rw [isolated_iff v]
  have e (i j) : (code L).even (diff A i j) := (code L).plus (v.1 i) (v.1 j)
  constructor
  · intro h i j x y hx hy
    have m : Move (code L) A i j x := (component_iff (e i j)).mp hx
    have n : Move (code L) A i j y := (component_iff (e i j)).mp hy
    exact (m.trivial_iff.mp (h _ _ _ m)).trans (n.trivial_iff.mp (h _ _ _ n)).symm
  · intro h i j x m
    apply m.trivial_iff.mpr
    by_contra hn
    let z := addB (diff A i j) x
    have ez := (code L).plus (e i j) m.1.1
    have nz : z ≠ zeroB := by
      intro hz
      apply hn; funext a
      have q := congrFun hz a
      exact (show ∀ a b : Bool, (a ^^ b) = false → b = a by decide) _ _ q
    obtain ⟨y,k,hy⟩ := subcircuit ez nz
    have le : Sub z (diff A i j) := by
      intro u
      exact (show ∀ a b : Bool, (b = true → a = true) → (a ^^ b) = true → a = true
        by decide) _ _ (m.2 u)
    have eq := h i j x y ((component_iff (e i j)).mpr m)
      ((component_iff (e i j)).mpr ⟨k,hy.trans le⟩)
    obtain ⟨u,hu⟩ := witness m.1.2.1
    have q := hy u (eq ▸ hu)
    simp [addB,hu,m.2 u hu] at q
end FiveCDC.Graph
