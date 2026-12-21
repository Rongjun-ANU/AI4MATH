-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Bound
import FiveCDC.Flower
namespace FiveCDC.J
open Graph Parallel
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

def schedule : Plan 20 30 9 where
  root := 0
  rank := fun i => match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 5
    | 3 => 2
    | 4 => 6
    | 5 => 8
    | 6 => 10
    | 7 => 12
    | 8 => 13
    | 9 => 11
    | 10 => 14
    | 11 => 15
    | 12 => 16
    | 13 => 18
    | 14 => 19
    | 15 => 17
    | 16 => 20
    | 17 => 21
    | 18 => 22
    | 19 => 25
    | 20 => 26
    | 21 => 23
    | 22 => 27
    | 23 => 28
    | 24 => 24
    | 25 => 29
    | 26 => 30
    | 27 => 3
    | 28 => 9
    | _ => 7
  pivot := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 5
    | 9 => 4
    | 10 => 6
    | 11 => 7
    | 12 => 0
    | 13 => 0
    | 14 => 9
    | 15 => 8
    | 16 => 10
    | 17 => 11
    | 18 => 0
    | 19 => 0
    | 20 => 13
    | 21 => 12
    | 22 => 14
    | 23 => 15
    | 24 => 16
    | 25 => 18
    | 26 => 17
    | 27 => 0
    | 28 => 3
    | _ => 2
  gate := fun i => match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 8
    | 6 => 9
    | 7 => 12
    | _ => 13
  a := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | _ => 0
  b := fun i => match i.val with
    | 0 => 1
    | 1 => 1
    | 2 => 1
    | 3 => 1
    | 4 => 1
    | 5 => 1
    | 6 => 1
    | 7 => 1
    | _ => 1
  plane :=
    let e0 : Col → Nat := seed (6^9) 0
    let e3 : Col → Nat := seed (6^9) 1
    let e27 : Col → Nat := seed (6^9) 2
    let e1 : Col → Nat := pick 9 0 e0
    let e2 : Col → Nat := fun i => e0 i ^^^ e1 i
    let e4 : Col → Nat := pick 9 1 e1
    let e29 : Col → Nat := fun i => e1 i ^^^ e4 i
    let e5 : Col → Nat := pick 9 2 e2
    let e28 : Col → Nat := fun i => e2 i ^^^ e5 i
    let e6 : Col → Nat := pick 9 3 e3
    let e9 : Col → Nat := fun i => e3 i ^^^ e6 i
    let e7 : Col → Nat := pick 9 4 e6
    let e8 : Col → Nat := fun i => e6 i ^^^ e7 i
    let e10 : Col → Nat := fun i => e4 i ^^^ e7 i
    let e11 : Col → Nat := fun i => e5 i ^^^ e8 i
    let e12 : Col → Nat := pick 9 5 e9
    let e15 : Col → Nat := fun i => e9 i ^^^ e12 i
    let e13 : Col → Nat := pick 9 6 e12
    let e14 : Col → Nat := fun i => e12 i ^^^ e13 i
    let e16 : Col → Nat := fun i => e10 i ^^^ e13 i
    let e17 : Col → Nat := fun i => e11 i ^^^ e14 i
    let e18 : Col → Nat := pick 9 7 e15
    let e21 : Col → Nat := fun i => e15 i ^^^ e18 i
    let e24 : Col → Nat := fun i => e21 i ^^^ e27 i
    let e19 : Col → Nat := pick 9 8 e18
    let e20 : Col → Nat := fun i => e18 i ^^^ e19 i
    let e22 : Col → Nat := fun i => e16 i ^^^ e19 i
    let e23 : Col → Nat := fun i => e17 i ^^^ e20 i
    let e25 : Col → Nat := fun i => e22 i ^^^ e28 i
    let e26 : Col → Nat := fun i => e24 i ^^^ e25 i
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
      | 20 => e20
      | 21 => e21
      | 22 => e22
      | 23 => e23
      | 24 => e24
      | 25 => e25
      | 26 => e26
      | 27 => e27
      | 28 => e28
      | _ => e29

theorem schedule_ok : schedule.ok star := by decide +kernel
theorem bound : total (code star) ≤ 44184 := by
  have h := upper schedule_ok [10,11,16,17,24,22,23,25,26] [1,4,5,6,7,12,13,18,19] 24 (by decide +kernel)
  exact h.trans (by decide +kernel)
end FiveCDC.J
