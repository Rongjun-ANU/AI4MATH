-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Model

namespace Fullerene.Count
set_option maxHeartbeats 0
set_option maxRecDepth 8192
variable {p q n : Nat}

def ends (p a : Nat) := ((caps p).filter fun e => e.d == a).map foot

theorem extension_unique {l : List Word} {f : Word → List Tile}
    (h : l.Nodup) (hf : ∀ u ∈ l, (f u).Nodup) :
    (l.flatMap fun u => (f u).map (· :: u)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
  constructor
  · intro w hw
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).1) (hf w hw)
  · refine List.Pairwise.imp ?_ h
    intro a b ne x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact fun eq => ne (List.cons.inj eq).2

theorem distinct_pref (hp : Width p) : (prefixes p q n).Nodup := by
  induction n with
  | zero =>
    have t : (caps p).Nodup := by rcases hp with rfl|rfl <;> decide +kernel
    rw [prefixes,List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).1)
      (List.Pairwise.filter _ t)
  | succ n ih =>
    have test : (masks p).all (fun a => decide (next p a).Nodup) = true := by
      rcases hp with rfl|rfl <;> decide +kernel
    apply extension_unique ih
    intro w hw
    have b := ((mem_prefixes hp).mp hw).1.bound hp
    exact of_decide_eq_true (List.all_eq_true.mp test _ (List.mem_range.mpr b))

theorem distinct (hp : Width p) : (words p q n).Nodup := by
  have test : (masks p).all (fun a => decide (ends p a).Nodup) = true := by
    rcases hp with rfl|rfl <;> decide +kernel
  have h := extension_unique (f := fun u => ends p (node u))
    (distinct_pref (q:=q) (n:=n) hp) (fun w hw => of_decide_eq_true
      (List.all_eq_true.mp test _ (List.mem_range.mpr (((mem_prefixes hp).mp hw).1.bound hp))))
  simpa only [ends,List.map_map,Function.comp_def,words] using h

/-- Backwards counts, including the bottom boundary condition. -/
def tails (p : Nat) : Nat → Nat → Nat
  | 0,a => (ends p a).length
  | n+1,a => ((next p a).map fun x => tails p n x.d).sum

theorem sum_expand {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem tail_sum (m n : Nat) :
    ((prefixes p q n).map fun w => tails p m (node w)).sum =
      ((ports p q).map fun x => tails p (m+n) x.d).sum := by
  induction n generalizing m with
  | zero => simp only [prefixes,List.map_map,Function.comp_def,node,Nat.add_zero]
  | succ n ih =>
    rw [prefixes,sum_expand]
    simp only [List.map_map,Function.comp_def,node]
    rw [← Nat.add_assoc, Nat.add_right_comm m n 1]
    exact ih (m+1)

theorem length_eq (p q n : Nat) : (words p q n).length =
    ((ports p q).map fun x => tails p n x.d).sum := by
  rw [words,List.length_flatMap]
  simpa [tails,ends] using tail_sum (p:=p) (q:=q) 0 n

inductive Class where | a | b | c
deriving DecidableEq, BEq, Repr

/-- Classes are column separations 1, 2 and 3, using the two present
    columns when p=6 and q=4. Degenerate sectors need just the first class. -/
def cls (p q a : Nat) : Class :=
  if q == 2 || (p == 6 && q == 4) then
    let x := if q == 2 then a else 63 ^^^ a
    if x &&& shift p x != 0 then .a else
    if x &&& shift p (shift p x) != 0 then .b else .c
  else .a

structure V where
  a : Nat
  b : Nat
  c : Nat
deriving DecidableEq, BEq, Repr

def V.get (v : V) : Class → Nat
  | .a => v.a
  | .b => v.b
  | .c => v.c

def dot (x v : V) := x.a*v.a + x.b*v.b + x.c*v.c

def tally : List Class → V
  | [] => ⟨0,0,0⟩
  | .a::l => let v := tally l; ⟨v.a+1,v.b,v.c⟩
  | .b::l => let v := tally l; ⟨v.a,v.b+1,v.c⟩
  | .c::l => let v := tally l; ⟨v.a,v.b,v.c+1⟩

theorem weights (l : List Class) (v : V) :
    (l.map v.get).sum = dot (tally l) v := by
  induction l with
  | nil => simp [tally,dot]
  | cons i l ih =>
    cases i <;> simp only [List.map_cons,List.sum_cons,ih,V.get,dot,tally,Nat.add_mul,Nat.one_mul]
      <;> omega

def group (p q : Nat) (l : List Tile) := tally (l.map fun e => cls p q e.d)

theorem weighted {l : List Tile} {f : Nat → Nat} {v : V}
    (h : ∀ e ∈ l, f e.d = v.get (cls p q e.d)) :
    (l.map (fun e => f e.d)).sum = dot (group p q l) v := by
  have t := weights (l.map (fun e => cls p q e.d)) v
  unfold group
  rw [← t,List.map_map]
  exact congrArg List.sum (List.map_congr_left h)

structure System where
  top : V
  bot : V
  A : V
  B : V
  C : V

def System.row (s : System) : Class → V
  | .a => s.A
  | .b => s.B
  | .c => s.C

def System.iter (s : System) : Nat → V
  | 0 => s.bot
  | i+1 =>
    let v := s.iter i
    ⟨dot s.A v,dot s.B v,dot s.C v⟩

def System.test (s : System) (p q : Nat) :=
  decide (group p q (ports p q) = s.top) &&
    (states p q).all fun a =>
      (ends p a).length == s.bot.get (cls p q a) &&
      decide (group p q (next p a) = s.row (cls p q a))

theorem quotient (s : System) (hp : Width p) (h : s.test p q = true) :
    (words p q n).length = dot s.top (s.iter n) := by
  simp only [System.test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have total (k a : Nat) (ha : a ∈ states p q) :
      tails p k a = (s.iter k).get (cls p q a) := by
    induction k generalizing a with
    | zero => exact (h.2 a ha).1
    | succ k ih =>
      rw [tails,weighted (p:=p) (q:=q) (v:=s.iter k), (h.2 a ha).2]
      · cases cls p q a <;> rfl
      · intro e he
        obtain ⟨lt,eq,_⟩ := next_spec hp (mem_states.mp ha).1 he
        exact ih e.d (mem_states.mpr ⟨lt,eq.trans (mem_states.mp ha).2⟩)
  rw [length_eq,← h.1]
  apply weighted
  intro e he
  exact total _ _ (mem_states.mpr ⟨(cap_spec hp (mem_ports.mp he).1).1,(mem_ports.mp he).2⟩)

def zero : V := ⟨0,0,0⟩
def simple (t b r : Nat) : System := ⟨⟨t,0,0⟩,⟨b,0,0⟩,⟨r,0,0⟩,zero,zero⟩
def five : System := ⟨⟨5,0,0⟩,⟨1,0,0⟩,⟨2,1,0⟩,⟨1,3,0⟩,zero⟩
def six2 : System := ⟨⟨6,0,0⟩,⟨1,0,0⟩,⟨2,1,0⟩,⟨1,2,1⟩,⟨0,2,2⟩⟩
def six4 : System := ⟨⟨6,0,3⟩,⟨1,0,1⟩,⟨2,2,1⟩,⟨2,4,2⟩,⟨2,4,3⟩⟩

theorem simple_eval (t b r n : Nat) :
    dot (simple t b r).top ((simple t b r).iter n) = t * (r^n * b) := by
  have h : ((simple t b r).iter n).a = r^n*b := by
    induction n with
    | zero => simp [System.iter,simple]
    | succ n ih =>
      rw [System.iter]
      simp only [dot,simple,Nat.zero_mul,Nat.add_zero] at *
      rw [ih,Nat.pow_succ,Nat.mul_comm (r^n) r,Nat.mul_assoc]
  change t * ((simple t b r).iter n).a + 0 * _ + 0 * _ = _
  rw [h]; simp

theorem five4 (n : Nat) : (words 5 4 n).length = 5^(n+1) := by
  rw [quotient (simple 5 1 5) (by decide) (by decide +kernel),simple_eval,Nat.pow_succ]
  simp [Nat.mul_comm]

theorem six6 (n : Nat) : (words 6 6 n).length = 2^(n+2) := by
  rw [quotient (simple 2 2 2) (by decide) (by decide +kernel),simple_eval,Nat.pow_succ,
    Nat.pow_succ,Nat.mul_comm 2]

theorem sat (hp : Width p) : (words p 0 n).length = 1 := by
  have h : (simple 1 1 1).test p 0 = true := by rcases hp with rfl|rfl <;> decide +kernel
  rw [quotient _ hp h,simple_eval]; simp

theorem five2 (n : Nat) : (words 5 2 n).length = dot five.top (five.iter n) :=
  quotient five (by decide) (by decide +kernel)

theorem count62 (n : Nat) : (words 6 2 n).length = dot six2.top (six2.iter n) :=
  quotient six2 (by decide) (by decide +kernel)

theorem count64 (n : Nat) : (words 6 4 n).length = dot six4.top (six4.iter n) :=
  quotient six4 (by decide) (by decide +kernel)

end Fullerene.Count
