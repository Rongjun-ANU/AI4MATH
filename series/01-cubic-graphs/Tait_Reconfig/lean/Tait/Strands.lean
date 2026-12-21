import Tait.Core

namespace Tait.Strands

/-- A dart is an incidence on a changed edge. The edge involution crosses the edge.
The turn involution pairs the two incidences at a through vertex and fixes each
incidence at a branch. -/
structure System (A : Type) where
  darts : List A
  complete : ∀ a, a ∈ darts
  edge : A → A
  turn : A → A
  ee : ∀ a, edge (edge a) = a
  tt : ∀ a, turn (turn a) = a
  free : ∀ a, edge a ≠ a

namespace System
variable (s : System A)

def step (a : A) := s.turn (s.edge a)
def back (a : A) := s.edge (s.turn a)
theorem undo (a : A) : s.back (s.step a) = a := by simp [back,step,s.tt,s.ee]

def go (a : A) : Nat → A
  | 0 => a
  | n+1 => s.step (go a n)

theorem go_add (a : A) (m n : Nat) : s.go a (m+n) = s.go (s.go a m) n := by
  induction n with | zero => rfl | succ n ih => exact congrArg s.step ih

private theorem cancel {a b : A} {n : Nat} (h : s.go a n = s.go b n) : a = b := by
  induction n with | zero => exact h | succ n ih => apply ih; simpa [go,s.undo] using congrArg s.back h

private theorem least (P : Nat → Prop) {n} (h : P n) : ∃ m, P m ∧ ∀ j, j < m → ¬ P j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hit : ∃ j, j<n ∧ P j
    · obtain ⟨j,hj,p⟩ := hit; exact ih j hj p
    · exact ⟨n,h,fun j hj p => hit ⟨j,hj,p⟩⟩

structure Period (a : A) (m : Nat) : Prop where
  pos : 0 < m
  closes : s.go a m = a
  minimal : ∀ i, 0 < i → i < m → s.go a i ≠ a

theorem period (a : A) : ∃ m, s.Period a m := by
  classical
  let n := s.darts.length+1
  have repeated : ∃ i j, i<j ∧ j<n ∧ s.go a i = s.go a j := by
    apply Classical.byContradiction; intro no
    have nd : ((List.range n).map (s.go a)).Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j _ hj hij eqv
      simp at hj eqv
      exact no ⟨i,j,hij,hj,eqv⟩
    have len := List.Nodup.length_le_of_subset nd (l₂ := s.darts) (fun x _ => s.complete x)
    simp [n] at len
    omega
  obtain ⟨i,j,hi,_,eqv⟩ := repeated
  have e : s.go a (i+(j-i)) = s.go a i := by rw [show i+(j-i)=j by omega,eqv]
  rw [Nat.add_comm,go_add] at e
  have ret := s.cancel e
  obtain ⟨m,⟨pos,close⟩,min⟩ := least (fun k => 0<k ∧ s.go a k=a) (n := j-i) ⟨by omega,ret⟩
  exact ⟨m,pos,close,fun k hk hm eq => min k hm ⟨hk,eq⟩⟩

theorem normalize {a : A} {m} (p : s.Period a m) (n : Nat) :
    ∃ i, i<m ∧ s.go a n = s.go a i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases less : n<m
    · exact ⟨n,less,rfl⟩
    · have pos := p.pos
      obtain ⟨i,hi,eq⟩ := ih (n-m) (by omega)
      refine ⟨i,hi,?_⟩
      calc s.go a n = s.go a (m+(n-m)) := by congr 1; omega
           _ = s.go (s.go a m) (n-m) := s.go_add _ _ _
           _ = s.go a i := by rw [p.closes,eq]

theorem period_inj {a : A} {m} (p : s.Period a m) {i j} (hi : i<m) (hj : j<m)
    (h : s.go a i=s.go a j) : i=j := by
  have ordered (b c : Nat) (bc : b<c) (cm : c<m) (eq : s.go a b=s.go a c) : False := by
    have z : s.go a ((c-b)+b) = s.go a b := by rw [show (c-b)+b=c by omega,←eq]
    rw [s.go_add] at z
    exact p.minimal _ (by omega) (by omega) (s.cancel z)
  by_cases lt : i<j
  · exact False.elim (ordered _ _ lt hj h)
  · by_cases gt : j<i
    · exact False.elim (ordered _ _ gt hi h.symm)
    · omega

theorem reflect {a : A} {m} (p : s.Period a m) (endA : s.turn a = a) (i : Nat) (hi : i≤m) :
    s.turn (s.go a i) = s.go a (m-i) := by
  induction i with
  | zero => simpa [go,p.closes] using endA
  | succ i ih =>
    have hr := congrArg s.back (ih (by omega))
    have idx : m-i = (m-(i+1))+1 := by omega
    rw [idx] at hr
    simpa only [go,s.undo,back,step,s.tt,s.ee] using hr

theorem even_period {a : A} {m} (p : s.Period a m) (h : s.turn a=a) : m%2=0 := by
  by_cases even : m%2=0
  · exact even
  · have eq := s.reflect p h (m/2+1) (by have := p.pos; omega)
    rw [show m-(m/2+1)=m/2 by omega] at eq
    exact False.elim (s.free (s.go a (m/2)) (by simpa only [go,step,s.tt] using eq))

inductive InStrand (a : A) : A → Prop
  | here : InStrand a a
  | cross {b} (h : InStrand a b) : InStrand a (s.edge b)
  | through {b} (h : InStrand a b) : InStrand a (s.turn b)

theorem in_go (a : A) (i : Nat) : s.InStrand a (s.go a i) := by
  induction i with | zero => exact .here | succ i ih => exact .through (.cross ih)

theorem in_orbit {a b : A} {m} (p : s.Period a m) (h : s.turn a=a) (path : s.InStrand a b) :
    ∃ i, i<m ∧ b=s.go a i := by
  induction path with
  | here => exact ⟨0,p.pos,rfl⟩
  | @cross b _ ih =>
    obtain ⟨i,hi,rfl⟩ := ih
    have ep : s.edge (s.go a i)=s.go a (m-(i+1)) := by
      simpa only [go,step,s.tt] using s.reflect p h (i+1) (by omega)
    obtain ⟨j,hj,eq⟩ := s.normalize p (m-(i+1))
    exact ⟨j,hj,ep.trans eq⟩
  | @through b _ ih =>
    obtain ⟨i,hi,rfl⟩ := ih
    obtain ⟨j,hj,eq⟩ := s.normalize p (m-i)
    exact ⟨j,hj,(s.reflect p h i (by omega)).trans eq⟩

/-- Each branch incidence has exactly one distinct terminal incidence on its
strand. The darts strictly between them traverse degree-two vertices. -/
theorem unique_other_end {a : A} (fixed : s.turn a=a) :
    ∃ b, (s.InStrand a b ∧ s.turn b=b ∧ b≠a) ∧
      ∀ c, s.InStrand a c → s.turn c=c → c≠a → c=b := by
  obtain ⟨m,p⟩ := s.period a
  have even := s.even_period p fixed
  have pos := p.pos
  have half : m/2<m := by omega
  refine ⟨s.go a (m/2),⟨s.in_go _ _,?_,p.minimal _ (by omega) half⟩,?_⟩
  · have h := s.reflect p fixed (m/2) (by omega)
    rwa [show m-m/2=m/2 by omega] at h
  · intro c path hc ne
    obtain ⟨i,hi,rfl⟩ := s.in_orbit p fixed path
    have nonzero : i≠0 := by rintro rfl; exact ne rfl
    have r := s.reflect p fixed i (by omega)
    rw [hc] at r
    have eq := s.period_inj p hi (by omega) r
    congr 1; omega

theorem periodic_through {a : A} (noEnd : ∀ b, s.InStrand a b → s.turn b ≠ b) :
    ∃ m, s.Period a m ∧ ∀ i, s.turn (s.go a i) ≠ s.go a i := by
  obtain ⟨m,p⟩ := s.period a
  exact ⟨m,p,fun i => noEnd _ (s.in_go _ _)⟩

end System

end Tait.Strands
