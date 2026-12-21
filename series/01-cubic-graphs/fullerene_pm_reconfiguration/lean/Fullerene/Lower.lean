-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Upper
import Fullerene.Barrier

namespace Fullerene
set_option maxHeartbeats 0
set_option maxRecDepth 8192
variable {p n q L : Nat} {u v : Word}

def initial (q : Nat) : Word → Nat
  | x::y::[] => if q = 6 then x.h else y.h
  | _::y::z::w => initial q (y::z::w)
  | _ => 0

def mark (q : Nat) (w : Word) := initial q w.tail

theorem Pref.ne_nil (h : Pref p n u) : u ≠ [] := by cases h <;> simp

theorem init_keep {x : Tile} (h : Pref p (n+1) u) :
    initial q (x::u) = initial q u := by
  cases h with
  | @add _ t a ht _ =>
    cases t
    · exact False.elim (ht.ne_nil rfl)
    · rfl

def localB (p q L : Nat) :=
  (prefixes p q 1).all fun w => (prefixes p q 1).all fun z =>
    initial q w == initial q z || L ≤ dist w z

theorem first_gap (hp : Width p) (test : localB p q L = true)
    (hu : Pref p (n+1) u) (hv : Pref p (n+1) v)
    (qu : pc (node u) = q) (qv : pc (node v) = q) (ne : initial q u ≠ initial q v) :
    L ≤ dist u v := by
  induction n generalizing u v with
  | zero =>
    have a := (mem_prefixes hp).mpr ⟨hu,qu⟩
    have b := (mem_prefixes hp).mpr ⟨hv,qv⟩
    have t := List.all_eq_true.mp (List.all_eq_true.mp test _ a) _ b
    simpa [ne] using t
  | succ n ih =>
    cases hu with
    | add hw hx =>
      cases hv with
      | add hz hy =>
        rw [init_keep hw,init_keep hz] at ne
        have prev := ih hw hz ((next_spec hp (hw.bound hp) hx).2.1.symm.trans qu)
          ((next_spec hp (hz.bound hp) hy).2.1.symm.trans qv) ne
        rw [dist]
        omega

def Gap {α : Type} (p q L : Nat) (f : Word → α) := ∀ ⦃n u v⦄, 1 ≤ n →
  Sec p n q u → Sec p n q v → f u ≠ f v → L ≤ dist u v

theorem init_gap (hp : Width p) (test : localB p q L = true) : Gap p q L (mark q) := by
  rintro (_|m) u v hn ⟨⟨x,w,rfl,hw,_,_⟩,qw⟩ ⟨⟨y,z,rfl,hz,_,_⟩,qz⟩ ne
  · omega
  · have t := first_gap hp test hw hz qw qz ne
    rw [dist]
    omega

def pad : Word → Word
  | [] => []
  | c::w => c::idle (node w)::w

theorem pad_mem (hp : Width p) (h : Sec p n q u) : Sec p (n+1) q (pad u) := by
  obtain ⟨⟨e,w,rfl,hw,he,eq⟩,hq⟩ := h
  exact ⟨⟨e,_,rfl,.add hw (idle_mem hp (hw.bound hp)),he,eq⟩,hq⟩

theorem pad_mark (h : Sec p n q u) (hn : 1 ≤ n) : mark q (pad u) = mark q u := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨⟨e,w,rfl,hw,_,_⟩,_⟩ := h
    exact init_keep hw

theorem pad_seam (w : Word) : seam (pad w) = seam w := by
  cases w with
  | nil => rfl
  | cons x t =>
    have h : oddEdge (idle (node t)) = false := by
      simp [oddEdge,idle,Nat.mul_mod]
    simp only [pad,seam,h,Bool.false_xor]

def separateB {α : Type} [BEq α] (p q m : Nat) (f : Word → α) :=
  (words p q m).any fun x => (words p q m).any fun y => f x != f y

theorem gap_lower {α : Type} [BEq α] [LawfulBEq α] {f : Word → α} {m K : Nat}
    (hp : Width p) (gap : Gap p q L f)
    (pad_ok : ∀ {t w}, Sec p t q w → 1 ≤ t → f (pad w) = f w)
    (sep : separateB p q m f = true) (hm : 1 ≤ m) (hn : m ≤ n)
    (c : Connected (PM p n) (Sec p n q) K) : L ≤ K := by
  have get : ∀ s, ∃ x y, Sec p (m+s) q x ∧ Sec p (m+s) q y ∧ f x ≠ f y := by
    intro s
    induction s with
    | zero =>
      obtain ⟨x,hx,t⟩ := List.any_eq_true.mp sep
      obtain ⟨y,hy,r⟩ := List.any_eq_true.mp t
      exact ⟨x,y,(mem_words hp).mp hx,(mem_words hp).mp hy,by simpa using r⟩
    | succ s ih =>
      obtain ⟨x,y,hx,hy,r⟩ := ih
      exact ⟨_,_,pad_mem hp hx,pad_mem hp hy,by
        rw [pad_ok hx (by omega),pad_ok hy (by omega)]; exact r⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨x,y,hx,hy,hxy⟩ := get s
  apply Classical.byContradiction
  intro t
  apply hxy
  refine (c hx hy).invariant f ?_
  intro a b ha hb d
  apply Classical.byContradiction
  intro h
  have hh := gap (by omega) ha hb h
  omega

theorem initial_lower {K} (hp : Width p) (test : localB p q L = true)
    (sep : separateB p q 1 (mark q) = true) (hn : 1 ≤ n)
    (c : Connected (PM p n) (Sec p n q) K) : L ≤ K :=
  gap_lower hp (init_gap hp test) (fun h => pad_mark h) sep (by decide) hn c

theorem seam_lower {K m} (hp : Width p) (barrier : Barrier p q L)
    (sep : separateB p q m seam = true) (hm : 1 ≤ m) (hn : m ≤ n)
    (c : Connected (PM p n) (Sec p n q) K) : L ≤ K :=
  gap_lower hp (f := seam) (fun _ _ _ _ a b => barrier a b)
    (fun _ _ => pad_seam _) sep hm hn c

theorem local52 {K} (hn : 1 ≤ n) (c : Connected (PM 5 n) (Sec 5 n 2) K) : 8 ≤ K := by
  apply initial_lower (by decide) _ _ hn c <;> decide +kernel

theorem local54 {K} (hn : 1 ≤ n) (c : Connected (PM 5 n) (Sec 5 n 4) K) : 8 ≤ K := by
  apply initial_lower (by decide) _ _ hn c <;> decide +kernel

theorem local62 {K} (hn : 1 ≤ n) (c : Connected (PM 6 n) (Sec 6 n 2) K) : 8 ≤ K := by
  apply initial_lower (by decide) _ _ hn c <;> decide +kernel

theorem local66 {K} (hn : 1 ≤ n) (c : Connected (PM 6 n) (Sec 6 n 6) K) : 12 ≤ K := by
  apply initial_lower (by decide) _ _ hn c <;> decide +kernel

end Fullerene
