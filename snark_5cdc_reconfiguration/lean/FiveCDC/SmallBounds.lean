-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Bound
import FiveCDC.Cube
namespace FiveCDC.K4
open Graph Parallel
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

abbrev V := Fin 4
abbrev E := Fin 6
def ends (e : E) : V × V :=
  match e.val with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (1,2)
  | 4 => (1,3)
  | _ => (2,3)
def star (u : V) : Port → E :=
  match u.val with
  | 0 => fun a => if a = 0 then 0 else if a = 1 then 1 else 2
  | 1 => fun a => if a = 0 then 0 else if a = 1 then 3 else 4
  | 2 => fun a => if a = 0 then 1 else if a = 1 then 3 else 5
  | _ => fun a => if a = 0 then 2 else if a = 1 then 4 else 5
theorem inc : Inc star ends := by
  constructor
  · exact (show ∀ v i j, star v i = star v j → i = j by decide +kernel)
  · exact (show ∀ e v, (∃ a, star v a = e) ↔ v = (ends e).1 ∨ v = (ends e).2 by decide +kernel)
  · decide +kernel
  · decide +kernel

def schedule : Plan 4 6 1 where
  root := 0
  rank := fun i => match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | _ => 6
  pivot := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 1
    | _ => 2
  gate := fun i => match i.val with
    | _ => 1
  a := fun i => match i.val with
    | _ => 0
  b := fun i => match i.val with
    | _ => 1
  plane :=
    let e0 : Col → Nat := seed (6^1) 0
    let e1 : Col → Nat := seed (6^1) 1
    let e2 : Col → Nat := seed (6^1) 2
    let e3 : Col → Nat := pick 1 0 e0
    let e4 : Col → Nat := fun i => e0 i ^^^ e3 i
    let e5 : Col → Nat := fun i => e1 i ^^^ e3 i
    fun i => match i.val with
      | 0 => e0
      | 1 => e1
      | 2 => e2
      | 3 => e3
      | 4 => e4
      | _ => e5

theorem schedule_ok : schedule.ok star := by decide +kernel
theorem bound : total (code star) ≤ 2 := by
  have h := upper schedule_ok [5] [3] 3 (by decide +kernel)
  exact h.trans (by decide +kernel)
end FiveCDC.K4

namespace FiveCDC.Prism
open Graph Parallel
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

abbrev V := Fin 6
abbrev E := Fin 9
def ends (e : E) : V × V :=
  match e.val with
  | 0 => (0,1)
  | 1 => (1,2)
  | 2 => (2,0)
  | 3 => (3,4)
  | 4 => (4,5)
  | 5 => (5,3)
  | 6 => (0,3)
  | 7 => (1,4)
  | _ => (2,5)
def star (u : V) : Port → E :=
  match u.val with
  | 0 => fun a => if a = 0 then 0 else if a = 1 then 2 else 6
  | 1 => fun a => if a = 0 then 0 else if a = 1 then 1 else 7
  | 2 => fun a => if a = 0 then 1 else if a = 1 then 2 else 8
  | 3 => fun a => if a = 0 then 3 else if a = 1 then 5 else 6
  | 4 => fun a => if a = 0 then 3 else if a = 1 then 4 else 7
  | _ => fun a => if a = 0 then 4 else if a = 1 then 5 else 8
theorem inc : Inc star ends := by
  constructor
  · exact (show ∀ v i j, star v i = star v j → i = j by decide +kernel)
  · exact (show ∀ e v, (∃ a, star v a = e) ↔ v = (ends e).1 ∨ v = (ends e).2 by decide +kernel)
  · decide +kernel
  · decide +kernel

def schedule : Plan 6 9 2 where
  root := 0
  rank := fun i => match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 2
    | 3 => 7
    | 4 => 9
    | 5 => 8
    | 6 => 3
    | 7 => 5
    | _ => 6
  pivot := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 4
    | 5 => 3
    | 6 => 0
    | 7 => 1
    | _ => 2
  gate := fun i => match i.val with
    | 0 => 1
    | _ => 3
  a := fun i => match i.val with
    | 0 => 0
    | _ => 2
  b := fun i => match i.val with
    | 0 => 1
    | _ => 0
  plane :=
    let e0 : Col → Nat := seed (6^2) 0
    let e2 : Col → Nat := seed (6^2) 1
    let e6 : Col → Nat := seed (6^2) 2
    let e1 : Col → Nat := pick 2 0 e0
    let e7 : Col → Nat := fun i => e0 i ^^^ e1 i
    let e8 : Col → Nat := fun i => e1 i ^^^ e2 i
    let e3 : Col → Nat := pick 2 1 e6
    let e5 : Col → Nat := fun i => e6 i ^^^ e3 i
    let e4 : Col → Nat := fun i => e3 i ^^^ e7 i
    fun i => match i.val with
      | 0 => e0
      | 1 => e1
      | 2 => e2
      | 3 => e3
      | 4 => e4
      | 5 => e5
      | 6 => e6
      | 7 => e7
      | _ => e8

theorem schedule_ok : schedule.ok star := by decide +kernel
theorem bound : total (code star) ≤ 5 := by
  have h := upper schedule_ok [8,4] [1,3] 6 (by decide +kernel)
  exact h.trans (by decide +kernel)
end FiveCDC.Prism

namespace FiveCDC.Bipartite
open Graph Parallel
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

abbrev V := Fin 6
abbrev E := Fin 9
def ends (e : E) : V × V :=
  match e.val with
  | 0 => (0,3)
  | 1 => (0,4)
  | 2 => (0,5)
  | 3 => (1,3)
  | 4 => (1,4)
  | 5 => (1,5)
  | 6 => (2,3)
  | 7 => (2,4)
  | _ => (2,5)
def star (u : V) : Port → E :=
  match u.val with
  | 0 => fun a => if a = 0 then 0 else if a = 1 then 1 else 2
  | 1 => fun a => if a = 0 then 3 else if a = 1 then 4 else 5
  | 2 => fun a => if a = 0 then 6 else if a = 1 then 7 else 8
  | 3 => fun a => if a = 0 then 0 else if a = 1 then 3 else 6
  | 4 => fun a => if a = 0 then 1 else if a = 1 then 4 else 7
  | _ => fun a => if a = 0 then 2 else if a = 1 then 5 else 8
theorem inc : Inc star ends := by
  constructor
  · exact (show ∀ v i j, star v i = star v j → i = j by decide +kernel)
  · exact (show ∀ e v, (∃ a, star v a = e) ↔ v = (ends e).1 ∨ v = (ends e).2 by decide +kernel)
  · decide +kernel
  · decide +kernel

def schedule : Plan 6 9 2 where
  root := 0
  rank := fun i => match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 6
    | 5 => 7
    | 6 => 5
    | 7 => 8
    | _ => 9
  pivot := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 1
    | 6 => 3
    | 7 => 4
    | _ => 2
  gate := fun i => match i.val with
    | 0 => 3
    | _ => 1
  a := fun i => match i.val with
    | 0 => 0
    | _ => 0
  b := fun i => match i.val with
    | 0 => 1
    | _ => 1
  plane :=
    let e0 : Col → Nat := seed (6^2) 0
    let e1 : Col → Nat := seed (6^2) 1
    let e2 : Col → Nat := seed (6^2) 2
    let e3 : Col → Nat := pick 2 0 e0
    let e6 : Col → Nat := fun i => e0 i ^^^ e3 i
    let e4 : Col → Nat := pick 2 1 e3
    let e5 : Col → Nat := fun i => e3 i ^^^ e4 i
    let e7 : Col → Nat := fun i => e1 i ^^^ e4 i
    let e8 : Col → Nat := fun i => e6 i ^^^ e7 i
    fun i => match i.val with
      | 0 => e0
      | 1 => e1
      | 2 => e2
      | 3 => e3
      | 4 => e4
      | 5 => e5
      | 6 => e6
      | 7 => e7
      | _ => e8

theorem schedule_ok : schedule.ok star := by decide +kernel
theorem bound : total (code star) ≤ 8 := by
  have h := upper schedule_ok [7,8] [3,4] 6 (by decide +kernel)
  exact h.trans (by decide +kernel)
end FiveCDC.Bipartite

namespace FiveCDC.Q
open Graph Parallel
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

def schedule : Plan 8 12 3 where
  root := 0
  rank := fun i => match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 6
    | 3 => 2
    | 4 => 9
    | 5 => 11
    | 6 => 12
    | 7 => 10
    | 8 => 3
    | 9 => 5
    | 10 => 7
    | _ => 8
  pivot := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 5
    | 6 => 6
    | 7 => 4
    | 8 => 0
    | 9 => 1
    | 10 => 2
    | _ => 3
  gate := fun i => match i.val with
    | 0 => 1
    | 1 => 2
    | _ => 4
  a := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | _ => 2
  b := fun i => match i.val with
    | 0 => 1
    | 1 => 1
    | _ => 0
  plane :=
    let e0 : Col → Nat := seed (6^3) 0
    let e3 : Col → Nat := seed (6^3) 1
    let e8 : Col → Nat := seed (6^3) 2
    let e1 : Col → Nat := pick 3 0 e0
    let e9 : Col → Nat := fun i => e0 i ^^^ e1 i
    let e2 : Col → Nat := pick 3 1 e1
    let e10 : Col → Nat := fun i => e1 i ^^^ e2 i
    let e11 : Col → Nat := fun i => e2 i ^^^ e3 i
    let e4 : Col → Nat := pick 3 2 e8
    let e7 : Col → Nat := fun i => e8 i ^^^ e4 i
    let e5 : Col → Nat := fun i => e4 i ^^^ e9 i
    let e6 : Col → Nat := fun i => e5 i ^^^ e10 i
    fun i => match i.val with
      | 0 => e0
      | 1 => e1
      | 2 => e2
      | 3 => e3
      | 4 => e4
      | 5 => e5
      | 6 => e6
      | 7 => e7
      | 8 => e8
      | 9 => e9
      | 10 => e10
      | _ => e11

theorem schedule_ok : schedule.ok star := by decide +kernel
theorem bound : total (code star) ≤ 35 := by
  have h := upper schedule_ok [11,5,6] [1,2,4] 8 (by decide +kernel)
  exact h.trans (by decide +kernel)
end FiveCDC.Q

namespace FiveCDC.Outer
open Graph Parallel
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

abbrev V := Fin 10
abbrev E := Fin 15
def ends (e : E) : V × V :=
  match e.val with
  | 0 => (0,1)
  | 1 => (0,5)
  | 2 => (5,7)
  | 3 => (1,2)
  | 4 => (1,6)
  | 5 => (6,8)
  | 6 => (2,3)
  | 7 => (2,7)
  | 8 => (7,9)
  | 9 => (3,4)
  | 10 => (3,8)
  | 11 => (8,5)
  | 12 => (4,0)
  | 13 => (4,9)
  | _ => (9,6)
def star (u : V) : Port → E :=
  match u.val with
  | 0 => fun a => if a = 0 then 0 else if a = 1 then 1 else 12
  | 1 => fun a => if a = 0 then 0 else if a = 1 then 3 else 4
  | 2 => fun a => if a = 0 then 3 else if a = 1 then 6 else 7
  | 3 => fun a => if a = 0 then 6 else if a = 1 then 9 else 10
  | 4 => fun a => if a = 0 then 9 else if a = 1 then 12 else 13
  | 5 => fun a => if a = 0 then 1 else if a = 1 then 2 else 11
  | 6 => fun a => if a = 0 then 4 else if a = 1 then 5 else 14
  | 7 => fun a => if a = 0 then 2 else if a = 1 then 7 else 8
  | 8 => fun a => if a = 0 then 5 else if a = 1 then 10 else 11
  | _ => fun a => if a = 0 then 8 else if a = 1 then 13 else 14
theorem inc : Inc star ends := by
  constructor
  · exact (show ∀ v i j, star v i = star v j → i = j by decide +kernel)
  · exact (show ∀ e v, (∃ a, star v a = e) ↔ v = (ends e).1 ∨ v = (ends e).2 by decide +kernel)
  · decide +kernel
  · decide +kernel

def schedule : Plan 10 15 4 where
  root := 0
  rank := fun i => match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 11
    | 3 => 4
    | 4 => 5
    | 5 => 14
    | 6 => 6
    | 7 => 7
    | 8 => 13
    | 9 => 8
    | 10 => 9
    | 11 => 12
    | 12 => 3
    | 13 => 10
    | _ => 15
  pivot := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 1
    | 5 => 8
    | 6 => 0
    | 7 => 2
    | 8 => 7
    | 9 => 0
    | 10 => 3
    | 11 => 5
    | 12 => 0
    | 13 => 4
    | _ => 6
  gate := fun i => match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | _ => 5
  a := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | _ => 0
  b := fun i => match i.val with
    | 0 => 1
    | 1 => 1
    | 2 => 1
    | _ => 1
  plane :=
    let e0 : Col → Nat := seed (6^4) 0
    let e1 : Col → Nat := seed (6^4) 1
    let e12 : Col → Nat := seed (6^4) 2
    let e3 : Col → Nat := pick 4 0 e0
    let e4 : Col → Nat := fun i => e0 i ^^^ e3 i
    let e6 : Col → Nat := pick 4 1 e3
    let e7 : Col → Nat := fun i => e3 i ^^^ e6 i
    let e9 : Col → Nat := pick 4 2 e6
    let e10 : Col → Nat := fun i => e6 i ^^^ e9 i
    let e13 : Col → Nat := fun i => e9 i ^^^ e12 i
    let e2 : Col → Nat := pick 4 3 e1
    let e11 : Col → Nat := fun i => e1 i ^^^ e2 i
    let e8 : Col → Nat := fun i => e2 i ^^^ e7 i
    let e5 : Col → Nat := fun i => e10 i ^^^ e11 i
    let e14 : Col → Nat := fun i => e4 i ^^^ e5 i
    fun i => match i.val with
      | 0 => e0
      | 1 => e1
      | 2 => e2
      | 3 => e3
      | 4 => e4
      | 5 => e5
      | 6 => e6
      | 7 => e7
      | 8 => e8
      | 9 => e9
      | 10 => e10
      | 11 => e11
      | 12 => e12
      | 13 => e13
      | _ => e14

theorem schedule_ok : schedule.ok star := by decide +kernel
theorem bound : total (code star) ≤ 50 := by
  have h := upper schedule_ok [13,8,5,14] [3,6,9,2] 11 (by decide +kernel)
  exact h.trans (by decide +kernel)
end FiveCDC.Outer

namespace FiveCDC.FirstCut
open Graph Parallel
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

abbrev V := Fin 12
abbrev E := Fin 18
def ends (e : E) : V × V :=
  match e.val with
  | 0 => (0,1)
  | 1 => (10,5)
  | 2 => (5,7)
  | 3 => (1,2)
  | 4 => (1,6)
  | 5 => (6,8)
  | 6 => (2,3)
  | 7 => (2,7)
  | 8 => (7,9)
  | 9 => (3,4)
  | 10 => (3,8)
  | 11 => (8,5)
  | 12 => (4,11)
  | 13 => (4,9)
  | 14 => (9,6)
  | 15 => (0,10)
  | 16 => (10,11)
  | _ => (11,0)
def star (u : V) : Port → E :=
  match u.val with
  | 0 => fun a => if a = 0 then 0 else if a = 1 then 15 else 17
  | 1 => fun a => if a = 0 then 0 else if a = 1 then 3 else 4
  | 2 => fun a => if a = 0 then 3 else if a = 1 then 6 else 7
  | 3 => fun a => if a = 0 then 6 else if a = 1 then 9 else 10
  | 4 => fun a => if a = 0 then 9 else if a = 1 then 12 else 13
  | 5 => fun a => if a = 0 then 1 else if a = 1 then 2 else 11
  | 6 => fun a => if a = 0 then 4 else if a = 1 then 5 else 14
  | 7 => fun a => if a = 0 then 2 else if a = 1 then 7 else 8
  | 8 => fun a => if a = 0 then 5 else if a = 1 then 10 else 11
  | 9 => fun a => if a = 0 then 8 else if a = 1 then 13 else 14
  | 10 => fun a => if a = 0 then 1 else if a = 1 then 15 else 16
  | _ => fun a => if a = 0 then 12 else if a = 1 then 16 else 17
theorem inc : Inc star ends := by
  constructor
  · exact (show ∀ v i j, star v i = star v j → i = j by decide +kernel)
  · exact (show ∀ e v, (∃ a, star v a = e) ↔ v = (ends e).1 ∨ v = (ends e).2 by decide +kernel)
  · decide +kernel
  · decide +kernel

def schedule : Plan 12 18 5 where
  root := 0
  rank := fun i => match i.val with
    | 0 => 1
    | 1 => 13
    | 2 => 14
    | 3 => 4
    | 4 => 5
    | 5 => 17
    | 6 => 6
    | 7 => 7
    | 8 => 16
    | 9 => 8
    | 10 => 9
    | 11 => 15
    | 12 => 10
    | 13 => 11
    | 14 => 18
    | 15 => 2
    | 16 => 12
    | _ => 3
  pivot := fun i => match i.val with
    | 0 => 0
    | 1 => 10
    | 2 => 0
    | 3 => 0
    | 4 => 1
    | 5 => 8
    | 6 => 0
    | 7 => 2
    | 8 => 7
    | 9 => 0
    | 10 => 3
    | 11 => 5
    | 12 => 0
    | 13 => 4
    | 14 => 6
    | 15 => 0
    | 16 => 11
    | _ => 0
  gate := fun i => match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | _ => 5
  a := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | _ => 0
  b := fun i => match i.val with
    | 0 => 1
    | 1 => 1
    | 2 => 1
    | 3 => 1
    | _ => 1
  plane :=
    let e0 : Col → Nat := seed (6^5) 0
    let e15 : Col → Nat := seed (6^5) 1
    let e17 : Col → Nat := seed (6^5) 2
    let e3 : Col → Nat := pick 5 0 e0
    let e4 : Col → Nat := fun i => e0 i ^^^ e3 i
    let e6 : Col → Nat := pick 5 1 e3
    let e7 : Col → Nat := fun i => e3 i ^^^ e6 i
    let e9 : Col → Nat := pick 5 2 e6
    let e10 : Col → Nat := fun i => e6 i ^^^ e9 i
    let e12 : Col → Nat := pick 5 3 e9
    let e13 : Col → Nat := fun i => e9 i ^^^ e12 i
    let e16 : Col → Nat := fun i => e12 i ^^^ e17 i
    let e1 : Col → Nat := fun i => e15 i ^^^ e16 i
    let e2 : Col → Nat := pick 5 4 e1
    let e11 : Col → Nat := fun i => e1 i ^^^ e2 i
    let e8 : Col → Nat := fun i => e2 i ^^^ e7 i
    let e5 : Col → Nat := fun i => e10 i ^^^ e11 i
    let e14 : Col → Nat := fun i => e4 i ^^^ e5 i
    fun i => match i.val with
      | 0 => e0
      | 1 => e1
      | 2 => e2
      | 3 => e3
      | 4 => e4
      | 5 => e5
      | 6 => e6
      | 7 => e7
      | 8 => e8
      | 9 => e9
      | 10 => e10
      | 11 => e11
      | 12 => e12
      | 13 => e13
      | 14 => e14
      | 15 => e15
      | 16 => e16
      | _ => e17

theorem schedule_ok : schedule.ok star := by decide +kernel
theorem bound : total (code star) ≤ 150 := by
  have h := upper schedule_ok [16,1,8,5,14] [3,6,9,12,2] 13 (by decide +kernel)
  exact h.trans (by decide +kernel)
end FiveCDC.FirstCut

namespace FiveCDC.NextCut
open Graph Parallel
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

abbrev V := Fin 14
abbrev E := Fin 21
def ends (e : E) : V × V :=
  match e.val with
  | 0 => (0,1)
  | 1 => (10,5)
  | 2 => (12,7)
  | 3 => (1,2)
  | 4 => (1,6)
  | 5 => (6,8)
  | 6 => (2,3)
  | 7 => (2,7)
  | 8 => (7,9)
  | 9 => (3,4)
  | 10 => (3,8)
  | 11 => (8,13)
  | 12 => (4,11)
  | 13 => (4,9)
  | 14 => (9,6)
  | 15 => (0,10)
  | 16 => (10,11)
  | 17 => (11,0)
  | 18 => (5,12)
  | 19 => (12,13)
  | _ => (13,5)
def star (u : V) : Port → E :=
  match u.val with
  | 0 => fun a => if a = 0 then 0 else if a = 1 then 15 else 17
  | 1 => fun a => if a = 0 then 0 else if a = 1 then 3 else 4
  | 2 => fun a => if a = 0 then 3 else if a = 1 then 6 else 7
  | 3 => fun a => if a = 0 then 6 else if a = 1 then 9 else 10
  | 4 => fun a => if a = 0 then 9 else if a = 1 then 12 else 13
  | 5 => fun a => if a = 0 then 1 else if a = 1 then 18 else 20
  | 6 => fun a => if a = 0 then 4 else if a = 1 then 5 else 14
  | 7 => fun a => if a = 0 then 2 else if a = 1 then 7 else 8
  | 8 => fun a => if a = 0 then 5 else if a = 1 then 10 else 11
  | 9 => fun a => if a = 0 then 8 else if a = 1 then 13 else 14
  | 10 => fun a => if a = 0 then 1 else if a = 1 then 15 else 16
  | 11 => fun a => if a = 0 then 12 else if a = 1 then 16 else 17
  | 12 => fun a => if a = 0 then 2 else if a = 1 then 18 else 19
  | _ => fun a => if a = 0 then 11 else if a = 1 then 19 else 20
theorem inc : Inc star ends := by
  constructor
  · exact (show ∀ v i j, star v i = star v j → i = j by decide +kernel)
  · exact (show ∀ e v, (∃ a, star v a = e) ↔ v = (ends e).1 ∨ v = (ends e).2 by decide +kernel)
  · decide +kernel
  · decide +kernel

def schedule : Plan 14 21 6 where
  root := 0
  rank := fun i => match i.val with
    | 0 => 1
    | 1 => 13
    | 2 => 20
    | 3 => 4
    | 4 => 5
    | 5 => 16
    | 6 => 6
    | 7 => 7
    | 8 => 19
    | 9 => 8
    | 10 => 9
    | 11 => 18
    | 12 => 10
    | 13 => 11
    | 14 => 17
    | 15 => 2
    | 16 => 12
    | 17 => 3
    | 18 => 14
    | 19 => 21
    | _ => 15
  pivot := fun i => match i.val with
    | 0 => 0
    | 1 => 10
    | 2 => 7
    | 3 => 0
    | 4 => 1
    | 5 => 0
    | 6 => 0
    | 7 => 2
    | 8 => 9
    | 9 => 0
    | 10 => 3
    | 11 => 8
    | 12 => 0
    | 13 => 4
    | 14 => 6
    | 15 => 0
    | 16 => 11
    | 17 => 0
    | 18 => 0
    | 19 => 12
    | _ => 5
  gate := fun i => match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | _ => 6
  a := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | _ => 0
  b := fun i => match i.val with
    | 0 => 1
    | 1 => 1
    | 2 => 1
    | 3 => 1
    | 4 => 1
    | _ => 1
  plane :=
    let e0 : Col → Nat := seed (6^6) 0
    let e15 : Col → Nat := seed (6^6) 1
    let e17 : Col → Nat := seed (6^6) 2
    let e3 : Col → Nat := pick 6 0 e0
    let e4 : Col → Nat := fun i => e0 i ^^^ e3 i
    let e6 : Col → Nat := pick 6 1 e3
    let e7 : Col → Nat := fun i => e3 i ^^^ e6 i
    let e9 : Col → Nat := pick 6 2 e6
    let e10 : Col → Nat := fun i => e6 i ^^^ e9 i
    let e12 : Col → Nat := pick 6 3 e9
    let e13 : Col → Nat := fun i => e9 i ^^^ e12 i
    let e16 : Col → Nat := fun i => e12 i ^^^ e17 i
    let e1 : Col → Nat := fun i => e15 i ^^^ e16 i
    let e18 : Col → Nat := pick 6 4 e1
    let e20 : Col → Nat := fun i => e1 i ^^^ e18 i
    let e5 : Col → Nat := pick 6 5 e4
    let e14 : Col → Nat := fun i => e4 i ^^^ e5 i
    let e11 : Col → Nat := fun i => e5 i ^^^ e10 i
    let e8 : Col → Nat := fun i => e13 i ^^^ e14 i
    let e2 : Col → Nat := fun i => e7 i ^^^ e8 i
    let e19 : Col → Nat := fun i => e2 i ^^^ e18 i
    fun i => match i.val with
      | 0 => e0
      | 1 => e1
      | 2 => e2
      | 3 => e3
      | 4 => e4
      | 5 => e5
      | 6 => e6
      | 7 => e7
      | 8 => e8
      | 9 => e9
      | 10 => e10
      | 11 => e11
      | 12 => e12
      | 13 => e13
      | 14 => e14
      | 15 => e15
      | 16 => e16
      | 17 => e17
      | 18 => e18
      | 19 => e19
      | _ => e20

theorem schedule_ok : schedule.ok star := by decide +kernel
theorem bound : total (code star) ≤ 450 := by
  have h := upper schedule_ok [16,1,11,8,2,19] [3,6,9,12,18,5] 16 (by decide +kernel)
  exact h.trans (by decide +kernel)
end FiveCDC.NextCut
