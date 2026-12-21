/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Linear
import JFlat.Checks

namespace JFlat

def Corner (a b c u v h : ℕ) (A B : Bits) : Prop :=
  let x := decode b a A
  let y := decode c b B
  x.rank = u ∧ y.rank = v ∧ y*x = 0 ∧ homDim x y = h

theorem link_sound {a b c u v h : ℕ} {A B : Bits}
    (cert : linkOK a b c u v h A B = true) : Corner a b c u v h A B := by
  simp only [linkOK, Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨⟨⟨ra,rb⟩,z⟩,e⟩ := cert
  have ha := rank_sound ra
  have hb := rank_sound rb
  have hz := zero_sound z c
  refine ⟨ha,hb,hz,?_⟩
  rw [homDim_eq _ _ hz, ha, hb]
  omega

def Chain (s : Square) (n r h : Quad) : Prop :=
  Corner n.d n.a n.b r.d r.a h.a s.d[3]! s.d[0]! ∧
  Corner n.a n.b n.c r.a r.b h.b s.d[0]! s.d[1]! ∧
  Corner n.b n.c n.d r.b r.c h.c s.d[1]! s.d[2]! ∧
  Corner n.c n.d n.a r.c r.d h.d s.d[2]! s.d[3]!

def Closed (a b : ℕ) (g d p : Bits) : Prop :=
  (decode b b g).rank = b ∧ decode b b g * decode b a d = decode b a p

def Realizes (s : Square) (n : Quad) : Prop :=
  Closed n.a n.b s.g[1]! s.d[0]! s.p[0]! ∧
  Closed n.b n.c s.g[2]! s.d[1]! s.p[1]! ∧
  Closed n.c n.d s.g[3]! s.d[2]! s.p[2]! ∧
  Closed n.d n.a s.g[0]! s.d[3]! s.p[3]!

theorem gram_sound {a b : ℕ} {g d p : Bits} (h : gramOK a b g d p = true) :
    Closed a b g d p := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨rank_sound u, product_matrix v b⟩

theorem closed_sound {s : Square} {n : Quad} (h : s.closedOK n = true) : Realizes s n := by
  simp only [Square.closedOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_,u⟩,v⟩,w⟩,t⟩ := h
  exact ⟨gram_sound u,gram_sound v,gram_sound w,gram_sound t⟩

theorem chain_sound {s : Square} {n r h : Quad} (cert : s.ok n r h = true) :
    Chain s n r h := by
  simp only [Square.ok, Bool.and_eq_true] at cert
  obtain ⟨⟨⟨x,y⟩,z⟩,t⟩ := cert
  exact ⟨link_sound x,link_sound y,link_sound z,link_sound t⟩

/-- A commuting square of maps with invertible vertical arrows, expressed
by the resulting two factorizations. The spaces need not share bases. -/
def Related {m n p q : ℕ} (A : Mat m n) (B : Mat p q) : Prop :=
  (∃ L : Mat p m, ∃ R : Mat n q, B = L * A * R) ∧
  (∃ L : Mat m p, ∃ R : Mat q n, A = L * B * R)

theorem related_rank {m n p q : ℕ} {A : Mat m n} {B : Mat p q} (h : Related A B) :
    A.rank = B.rank := by
  obtain ⟨⟨L,R,u⟩,⟨S,T,v⟩⟩ := h
  apply Nat.le_antisymm
  · rw [v]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [u]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem homDim_invariant {a b c : ℕ} {A A' : Mat b a} {B B' : Mat c b}
    (ha : Related A A') (hb : Related B B') (z : B*A = 0) (z' : B'*A' = 0) :
    homDim A B = homDim A' B' := by
  rw [homDim_eq _ _ z, homDim_eq _ _ z', related_rank ha, related_rank hb]

def Opposite (s : Square) (n : Quad) : Prop :=
  homDim (decode n.a n.d s.d[3]!) (decode n.b n.a s.d[0]!) =
  homDim (decode n.c n.b s.d[1]!) (decode n.d n.c s.d[2]!)

/-- Exclusion of every based complex with the instanton opposite-corner
equality, including any choice of invertible changes of bases. -/
theorem obstruction {s : Square} {n r h : Quad}
    (hs : Chain s n r h) (ne : h.a ≠ h.c)
    (A : Mat n.a n.d) (B : Mat n.b n.a) (C : Mat n.c n.b) (D : Mat n.d n.c)
    (z : B*A = 0) (w : D*C = 0) (eq : homDim A B = homDim C D) :
    ¬ (Related (decode n.a n.d s.d[3]!) A ∧ Related (decode n.b n.a s.d[0]!) B ∧
       Related (decode n.c n.b s.d[1]!) C ∧ Related (decode n.d n.c s.d[2]!) D) := by
  rintro ⟨ha,hb,hc,hd⟩
  obtain ⟨⟨_,_,ab,u⟩,_,⟨_,_,cd,v⟩,_⟩ := hs
  apply ne
  exact u.symm.trans ((homDim_invariant ha hb ab z).trans
    (eq.trans ((homDim_invariant hc hd cd w).symm.trans v)))

end JFlat
