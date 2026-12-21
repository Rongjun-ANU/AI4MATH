/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Topology
import JFlat.SumLaw

/-! Ordinary middle tiles. The four entries of the trace read the
ports cyclically. In the I--H tile pages 5 and 4 are the short
incoming and outgoing edges respectively. -/
namespace JFlat.Disk.Middle
open Cells Interface

def tile : Nat → Tile
  | 0 => .tetra 0 4 3 1 2 5
  | 1 => .triod 0 1 2
  | 2 => .disk 0
  | _ => .triod 0 1 2

def ports : Nat → List Nat
  | 0 => [0,1,2,3]
  | 1 => [0,0,1,1]
  | 2 => [0,0,0,0]
  | _ => [0,1,1,0]

def trace (j : Nat) (p : Paint) := (ports j).map (hue p)

def pages (j : Nat) (f : Nat → Nat) : Paint :=
  match j with
  | 0 => #[f 0,f 1,f 2,f 3,f 4,f 5]
  | 1 => #[f 0,f 1,f 2]
  | 2 => #[f 0]
  | _ => #[f 0,f 1,f 2]

def valid (j : Nat) (p : Paint) : Bool :=
  p == pages j (hue p) &&
    (tile j).pages.all (fun i => hue p i < 3) &&
    (tile j).ridges.all (proper p)

def color (j : Nat) (v : Vertex) : Paint :=
  let (a,b,c) := v
  match j with
  | 0 => #[a,b,a,b,c,c]
  | 1 => #[a,b,c]
  | 2 => #[a]
  | _ => #[a,b,c]

def fill (j : Nat) (l : List Nat) :=
  let a := l[0]!
  let b := if j == 1 then l[2]! else l[1]!
  color j (a,b,3-a-b)

/-- The non-port edges of the incoming graph. On a smoothing these
are the two arcs, counted separately even on the same page. -/
def bars : Nat → List Nat
  | 0 => [5]
  | 1 => [2]
  | 2 => [0,0]
  | _ => [0,1]

def retained (j : Nat) (p : Paint) (k : Nat) :=
  (trace j p).countP fun a => a != k

def incoming (j : Nat) (p : Paint) (k : Nat) : Int :=
  let m : Int := retained j p k
  let b : Int := (bars j).countP fun i => hue p i != k
  if j < 2 then (m + 2) - (m + b) else m - b

def change (j : Nat) (p : Paint) (k : Nat) := (tile j).chi p k - incoming j p k

def record (j : Nat) (p : Paint) : Roots.Term :=
  ⟨change j p 0,change j p 1,change j p 2,[]⟩

theorem embedded (j : Nat) :
    Topology.IsClosedEmbedding (PL.placement (K:=ℝ) (tile j)) :=
  PL.template_embedding (tile j)

variable {j : Nat} {p : Paint}

theorem seam (v : valid j p = true) :
    Exhaust.Tait (tile j).ridges (hue p) := by
  rw [Exhaust.local_iff]
  intro e he
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).2 e he)

theorem balance {w : Web} {f : Nat → Nat} (h : Exhaust.Tait w f)
    {a b c : Nat} (e : (a,b,c) ∈ w) : f a + f b + f c = 3 := by
  have k := (Exhaust.local_iff w f).mp h _ e
  simp only [Exhaust.readAt,permutations3,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at k
  rcases k with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|h <;>
    first | contradiction | simp [i,j,k]

theorem rgb {a b c : Nat} (ha : a < 3) (hb : b < 3) (hc : c < 3)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : (a,b,c) ∈ permutations3 := by
  simp only [permutations3,List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
  omega

theorem classified (hj : j < 4) (v : valid j p = true) :
    ∃ u ∈ permutations3, p = color j u := by
  have r := seam v
  obtain ⟨e,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp v).1
  have h := eq_of_beq e
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · have x := balance r (a:=5) (b:=0) (c:=1) (by decide)
    have y := balance r (a:=1) (b:=4) (c:=2) (by decide)
    have z := balance r (a:=2) (b:=3) (c:=5) (by decide)
    have t := balance r (a:=0) (b:=4) (c:=3) (by decide)
    obtain ⟨a,b',c,u,l,m⟩ := r (5,0,1) (by decide)
    refine ⟨(hue p 0,hue p 1,hue p 5),rgb b' c a l m.symm u.symm,h.trans ?_⟩
    have f : hue p 2 = hue p 0 := by omega
    have g : hue p 3 = hue p 1 := by omega
    have k : hue p 4 = hue p 5 := by omega
    simp [pages,color,f,g,k]
  · exact ⟨_,(Exhaust.local_iff _ _).mp r (0,1,2) (by decide),h⟩
  · have k : hue p 0 < 3 := of_decide_eq_true (List.all_eq_true.mp b 0 (by decide))
    rcases (show hue p 0 = 0 ∨ hue p 0 = 1 ∨ hue p 0 = 2 by omega) with u|u|u
    · exact ⟨(0,1,2),by decide,h.trans (by simp [pages,color,u])⟩
    · exact ⟨(1,0,2),by decide,h.trans (by simp [pages,color,u])⟩
    · exact ⟨(2,0,1),by decide,h.trans (by simp [pages,color,u])⟩
  · exact ⟨_,(Exhaust.local_iff _ _).mp r (0,1,2) (by decide),h⟩

/-- Check the embedding's page counts, the number of incoming
intervals and the shift separately. All comparisons reduce in the kernel. -/
def facts (j : Nat) (p : Paint) : Bool :=
  valid j p && fill j (trace j p) == p &&
  middle j (trace j p) == some (root (change j p 1 + 2 * change j p 2)) &&
  change j p 0 + change j p 1 + change j p 2 == -shift[j]! &&
  [0,1,2].all fun k =>
    let m := retained j p k
    m % 2 == 0 && (tile j).chi p k == (if m == 0 then 0 else 1) &&
    incoming j p k == ((m / 2 : Nat) : Int)

set_option maxHeartbeats 1600000 in
theorem all_facts : [0,1,2,3].all (fun j =>
    permutations3.all (fun u => facts j (color j u))) = true := by decide +kernel

theorem checked (hj : j < 4) {u : Vertex} (hu : u ∈ permutations3) :
    facts j (color j u) = true := by
  have e : j ∈ [0,1,2,3] := by simp; omega
  exact List.all_eq_true.mp (List.all_eq_true.mp all_facts j e) u hu

theorem counts (hj : j < 4) (v : valid j p = true) :
    facts j p = true := by
  obtain ⟨u,h,rfl⟩ := classified hj v
  exact checked hj h

theorem delta (hj : j < 4) (v : valid j p = true) {k : Nat} (hk : k < 3) :
    change j p k = middleEuler (trace j p) k := by
  have x : k ∈ [0,1,2] := by simp; omega
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (counts hj v)).2 k x
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  rw [change,h.1.2,h.2]
  by_cases e : retained j p k = 0 <;> unfold retained at e ⊢ <;>
    simp [middleEuler,e]

end JFlat.Disk.Middle
