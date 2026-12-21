/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PathColor

/-! Derive the local signed Euler increments from the full pages and seams
in Cells.model. The answer records, for each omitted pigment, the change
relative to the incoming tangle. -/
namespace JFlat.Disk.Unbounded
open Exhaust Cells FaceDegree

variable {w : Web} {z : Patch} {b : Bool} {p : Path}
  {c : Paint} {q : Cell} {k : ℕ}

def keep (c : Paint) (k i : ℕ) : ℤ := if hue c i = k then 0 else 1
def kept (c : Paint) (k : ℕ) (xs : List ℕ) : ℤ := xs.countP fun i => hue c i != k

theorem kept_cons (c : Paint) (k i : ℕ) (xs : List ℕ) :
    kept c k (i::xs) = kept c k xs + keep c k i := by
  by_cases h : hue c i = k <;> simp [kept,keep,h]

theorem kept_nil (c : Paint) (k : ℕ) : kept c k [] = 0 := rfl

theorem two_kept (h : k < 3) {v : Web} (t : Tait v (hue c))
    {a b d : ℕ} (r : (a,b,d) ∈ v) :
    keep c k a + keep c k b + keep c k d = 2 := by
  have j := t _ r
  dsimp only at j
  unfold keep
  split_ifs <;> omega

/-- The four local rules in missing-color order. A square with unequal
legs has zero increment. For equal legs the plus sign is at the through
color, the minus sign at the parallel cap. -/
def rule (z : Patch) (c : Paint) (k : ℕ) : ℤ :=
  match z.r,z.x with
  | [e],[_,_,_,_] => if hue c e = k then -1 else 0
  | [_,_],[a,_] => if hue c a = k then 1 else 0
  | [_,_,_],[_,_,_] => 0
  | [e,_,_,_],[a,_,d,_] => if hue c a = hue c d then
       (if hue c a = k then 1 else 0) - (if hue c e = k then 1 else 0)
     else 0
  | _,_ => 0

theorem square_colors {a e f g d : ℕ}
    (t : Tait [(a,e,f),(d,g,f)] (hue c)) :
    (hue c a = hue c d → hue c e = hue c g) ∧
    (hue c a ≠ hue c d → hue c a = hue c g) := by
  simp [Tait] at t
  constructor <;> intro h <;> omega

theorem change_eq (m : model z = some q) (t : Tait q.tile.ridges (hue c))
    (h : k < 3) :
    q.change c k = kept c k (pages z).1 - (pages z).2 ∧
    q.change c k = rule z c k := by
  unfold model at m
  split at m
  · rename_i e a d i j r x
    cases Option.some.inj m
    change kept c k [a,i,e] - 1 + 0 - kept c k [a,i] = _ ∧
      kept c k [a,i,e] - 1 + 0 - kept c k [a,i] = _
    simp only [r,x,pages,rule,kept_cons,kept_nil]
    constructor
    · omega
    · unfold keep
      split_ifs <;> omega
  · rename_i e f a d r x
    cases Option.some.inj m
    change kept c k [e,f,a] - 1 + 0 - kept c k [a] = _ ∧
      kept c k [e,f,a] - 1 + 0 - kept c k [a] = _
    have T := two_kept h t (a:=e) (b:=f) (d:=a) (by simp [Tile.ridges])
    simp only [r,x,pages,rule,kept_cons,kept_nil]
    constructor
    · omega
    · unfold keep at *
      split_ifs at * <;> omega
  · rename_i e f g a d i r x
    cases Option.some.inj m
    change kept c k [a,d,i,e,f,g] - 4 + 1 - 1 = _ ∧
      kept c k [a,d,i,e,f,g] - 4 + 1 - 1 = _
    have t₀ := two_kept h t (a:=g) (b:=a) (d:=e) (by simp [Tile.ridges])
    have t₁ := two_kept h t (a:=e) (b:=d) (d:=f) (by simp [Tile.ridges])
    have t₂ := two_kept h t (a:=f) (b:=i) (d:=g) (by simp [Tile.ridges])
    have t₃ := two_kept h t (a:=a) (b:=d) (d:=i) (by simp [Tile.ridges])
    simp only [r,x,pages,rule,kept_cons,kept_nil]
    constructor <;> omega
  · rename_i e f g i a d j l r x
    cases Option.some.inj m
    change kept c k [a,e,f,g,j] - 2 + 0 - kept c k [a,j] = _ ∧
      kept c k [a,e,f,g,j] - 2 + 0 - kept c k [a,j] = _
    have t₀ := two_kept h t (a:=a) (b:=e) (d:=f) (by simp [Tile.ridges])
    have t₁ := square_colors (a:=a) (e:=e) (f:=f) (g:=g) (d:=j) t
    simp only [r,x,pages,rule,kept_cons,kept_nil]
    constructor
    · omega
    · split
      next eq =>
        have e₀ : keep c k e = keep c k g := by simp only [keep,t₁.1 eq]
        have e₁ : keep c k a = 1 - (if hue c a = k then 1 else 0) := by
          unfold keep
          split <;> omega
        have e₂ : keep c k e = 1 - (if hue c e = k then 1 else 0) := by
          unfold keep
          split <;> omega
        omega
      next ne =>
        have e₀ : keep c k a = keep c k g := by simp only [keep,t₁.2 ne]
        omega
  · contradiction

theorem increment_eq (m : model z = some q) (t : Tait q.tile.ridges (hue c))
    (h : k < 3) :
    delta z c k = q.change c k + kept c k (capLabels z) ∧
    delta z c k = rule z c k + kept c k (capLabels z) := by
  obtain ⟨u,v⟩ := change_eq m t h
  rw [← v,u]
  simp only [delta,kept,List.countP_append,Nat.cast_add]
  omega

def totalChange (z : Patch) (c : Paint) (k : ℕ) :=
  rule z c k + kept c k (capLabels z)

theorem Complete.euler_sum (a : Complete w b p) (t : Tait w (hue c))
    (u : Passes p (hue c)) (h : k < 3) :
    euler p c k = (p.map fun z => totalChange z c k).sum := by
  have on_path (z) (hz : z ∈ p) : delta z c k = totalChange z c k := by
    obtain ⟨q,m,tq⟩ := (a.propagate t u z hz).2
    exact (increment_eq m tq h).2
  suffices ∀ r : Path, r ⊆ p → euler r c k = (r.map fun z => totalChange z c k).sum from
    this _ (fun _ hx => hx)
  intro r
  induction r with
  | nil => exact fun _ => rfl
  | cons z r ih =>
    intro sub
    rw [euler_cons,on_path _ (sub (List.mem_cons_self ..)),
      ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)),List.map_cons,List.sum_cons]

theorem Complete.degree (a : Complete w b p) (t : Tait w (hue c)) (ds : List ℕ) :
    2 * (ds.sum : ℤ) - (euler p c 0 + euler p c 1 + euler p c 2) = (Word.mk p ds).deg ∧
      (p.flatMap dotLabels).length = (p.countP fun z => z.r.length == 2) + 1 := by
  have safe : FaceDegree.safe p c := fun z hz _ h => palette t (a.labels.2.1 z hz h)
  rw [total safe,dot_count,a.labels.2.2]
  unfold Word.deg
  dsimp only
  constructor <;> omega

end JFlat.Disk.Unbounded
