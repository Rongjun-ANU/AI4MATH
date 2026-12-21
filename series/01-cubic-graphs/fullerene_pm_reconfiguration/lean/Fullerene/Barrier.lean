-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Model
namespace Fullerene

/-- The low bit is the seam edge, on a cap or in a belt row. -/
def oddEdge (x : Tile) : Bool := x.h % 2 == 1

def seam : Word → Bool
  | [] => false
  | x::xs => oddEdge x ^^ seam xs

def turn (x y : Tile) (s : Bool) := (oddEdge x ^^ oddEdge y) ^^ s

theorem turn_seam (x y : Tile) (u v : Word) :
    (seam (x::u) ^^ seam (y::v)) = turn x y (seam u ^^ seam v) := by
  simp only [seam,turn]
  cases oddEdge x <;> cases oddEdge y <;> cases seam u <;> cases seam v <;> rfl

abbrev Potential := Nat → Nat → Bool → Nat

/-- Packed five-bit labels, one pair per second cut mask. -/
def unpack (t : Nat → Nat) : Potential :=
  fun a b s => (t a >>> (10*b + if s then 5 else 0)) &&& 31

def startB (p q : Nat) (D : Potential) :=
  (ports p q).all fun x => (ports p q).all fun y =>
    D x.d y.d (oddEdge x ^^ oddEdge y) ≤ cost x y

def edgeB (p q : Nat) (D : Potential) :=
  (states p q).all fun a => (states p q).all fun b =>
    (next p a).all fun x => (next p b).all fun y => [false,true].all fun s =>
      D x.d y.d (turn x y s) ≤ D a b s + cost x y

def exitB (p q L : Nat) (D : Potential) :=
  (ports p q).all fun x => (ports p q).all fun y => [false,true].all fun s =>
    !(turn (foot x) (foot y) s) || L ≤ D x.d y.d s + cost (foot x) (foot y)

variable {p q n L : Nat} {u v : Word} {D : Potential}

theorem partial_bound (hp : Width p)
    (h₁ : startB p q D = true) (h₂ : edgeB p q D = true)
    (hu : Pref p n u) (hv : Pref p n v)
    (qu : pc (node u) = q) (qv : pc (node v) = q) :
    D (node u) (node v) (seam u ^^ seam v) ≤ dist u v := by
  induction hu generalizing v with
  | @top x hx =>
    cases hv with
    | @top y hy =>
      have ex : x ∈ ports p q := mem_ports.mpr ⟨hx,qu⟩
      have ey : y ∈ ports p q := mem_ports.mpr ⟨hy,qv⟩
      have h := List.all_eq_true.mp (List.all_eq_true.mp h₁ x ex) y ey
      simpa [dist,node,seam] using h
  | @add n w x hw hx ih =>
    cases hv with
    | @add _ z y hz hy =>
      have qw := (next_spec hp (hw.bound hp) hx).2.1.symm.trans qu
      have qz := (next_spec hp (hz.bound hp) hy).2.1.symm.trans qv
      have prev := ih hz qw qz
      have ax := mem_states.mpr ⟨hw.bound hp,qw⟩
      have ay := mem_states.mpr ⟨hz.bound hp,qz⟩
      have r := List.all_eq_true.mp (List.all_eq_true.mp h₂ _ ax) _ ay
      have t := List.all_eq_true.mp (List.all_eq_true.mp r _ hx) _ hy
      have s : (seam w ^^ seam z) ∈ [false,true] := by cases (seam w ^^ seam z) <;> simp
      have e := of_decide_eq_true (List.all_eq_true.mp t _ s)
      rw [turn_seam,dist,node,node]
      omega

def Barrier (p q L : Nat) := ∀ {n u v}, Sec p n q u → Sec p n q v →
    seam u ≠ seam v → L ≤ dist u v

theorem barrier_of (hp : Width p) (h₁ : startB p q D = true)
    (h₂ : edgeB p q D = true) (h₃ : exitB p q L D = true) : Barrier p q L := by
  intro n u v hu hv ne
  obtain ⟨⟨x,w,rfl,hw,hx,ex⟩,qw⟩ := hu
  obtain ⟨⟨y,z,rfl,hz,hy,ey⟩,qz⟩ := hv
  change pc (node w) = q at qw
  change pc (node z) = q at qz
  have bound := partial_bound hp h₁ h₂ hw hz qw qz
  have ax : x ∈ ports p q := mem_ports.mpr ⟨hx,by rw [ex,qw]⟩
  have ay : y ∈ ports p q := mem_ports.mpr ⟨hy,by rw [ey,qz]⟩
  have s : (seam w ^^ seam z) ∈ [false,true] := by cases (seam w ^^ seam z) <;> simp
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h₃ _ ax) _ ay) _ s
  have t1 : turn (foot x) (foot y) (seam w ^^ seam z) = true := by
    rw [← turn_seam]
    generalize seam (foot x :: w) = a at *
    generalize seam (foot y :: z) = b at *
    cases a <;> cases b <;> simp_all
  simp only [t1,Bool.not_true,Bool.false_or,decide_eq_true_eq,ex,ey] at t
  rw [dist]
  omega

end Fullerene
