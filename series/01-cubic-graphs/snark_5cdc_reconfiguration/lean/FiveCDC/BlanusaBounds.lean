-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Bound
import FiveCDC.Blanusa
namespace FiveCDC.B1
open Graph Parallel
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

def schedule : Plan 18 27 8 where
  root := 0
  rank := fun i => match i.val with
    | 0 => 1
    | 1 => 12
    | 2 => 8
    | 3 => 10
    | 4 => 15
    | 5 => 6
    | 6 => 9
    | 7 => 4
    | 8 => 7
    | 9 => 13
    | 10 => 2
    | 11 => 5
    | 12 => 16
    | 13 => 23
    | 14 => 26
    | 15 => 18
    | 16 => 19
    | 17 => 25
    | 18 => 20
    | 19 => 21
    | 20 => 24
    | 21 => 22
    | 22 => 27
    | 23 => 3
    | 24 => 11
    | 25 => 14
    | _ => 17
  pivot := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 8
    | 5 => 0
    | 6 => 2
    | 7 => 0
    | 8 => 3
    | 9 => 5
    | 10 => 0
    | 11 => 4
    | 12 => 6
    | 13 => 0
    | 14 => 16
    | 15 => 0
    | 16 => 10
    | 17 => 15
    | 18 => 0
    | 19 => 11
    | 20 => 13
    | 21 => 12
    | 22 => 14
    | 23 => 0
    | 24 => 1
    | 25 => 7
    | _ => 9
  gate := fun i => match i.val with
    | 0 => 4
    | 1 => 3
    | 2 => 2
    | 3 => 1
    | 4 => 5
    | 5 => 10
    | 6 => 11
    | _ => 13
  a := fun i => match i.val with
    | 0 => 1
    | 1 => 1
    | 2 => 1
    | 3 => 0
    | 4 => 0
    | 5 => 2
    | 6 => 0
    | _ => 2
  b := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 1
    | 4 => 1
    | 5 => 0
    | 6 => 1
    | _ => 0
  plane :=
    let e0 : Col → Nat := seed (6^8) 0
    let e10 : Col → Nat := seed (6^8) 1
    let e23 : Col → Nat := seed (6^8) 2
    let e7 : Col → Nat := pick 8 0 e10
    let e11 : Col → Nat := fun i => e10 i ^^^ e7 i
    let e5 : Col → Nat := pick 8 1 e7
    let e8 : Col → Nat := fun i => e7 i ^^^ e5 i
    let e2 : Col → Nat := pick 8 2 e5
    let e6 : Col → Nat := fun i => e5 i ^^^ e2 i
    let e3 : Col → Nat := pick 8 3 e2
    let e24 : Col → Nat := fun i => e2 i ^^^ e3 i
    let e1 : Col → Nat := pick 8 4 e0
    let e9 : Col → Nat := fun i => e0 i ^^^ e1 i
    let e25 : Col → Nat := fun i => e1 i ^^^ e6 i
    let e4 : Col → Nat := fun i => e8 i ^^^ e9 i
    let e12 : Col → Nat := fun i => e3 i ^^^ e4 i
    let e26 : Col → Nat := fun i => e11 i ^^^ e12 i
    let e15 : Col → Nat := pick 8 5 e25
    let e16 : Col → Nat := fun i => e25 i ^^^ e15 i
    let e18 : Col → Nat := pick 8 6 e15
    let e19 : Col → Nat := fun i => e15 i ^^^ e18 i
    let e21 : Col → Nat := fun i => e18 i ^^^ e23 i
    let e13 : Col → Nat := pick 8 7 e24
    let e20 : Col → Nat := fun i => e24 i ^^^ e13 i
    let e17 : Col → Nat := fun i => e13 i ^^^ e16 i
    let e14 : Col → Nat := fun i => e19 i ^^^ e20 i
    let e22 : Col → Nat := fun i => e14 i ^^^ e26 i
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
      | _ => e26

theorem schedule_ok : schedule.ok star := by decide +kernel
theorem stateBound : total (code star) ≤ 9476 := by
  have h := upper schedule_ok [25,4,12,26,21,17,14,22] [7,5,2,3,1,15,18,13] 21 (by decide +kernel)
  exact h.trans (by decide +kernel)
end FiveCDC.B1

namespace FiveCDC.B2
open Graph Parallel
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

def schedule : Plan 18 27 8 where
  root := 0
  rank := fun i => match i.val with
    | 0 => 1
    | 1 => 8
    | 2 => 15
    | 3 => 11
    | 4 => 10
    | 5 => 14
    | 6 => 13
    | 7 => 4
    | 8 => 6
    | 9 => 9
    | 10 => 2
    | 11 => 5
    | 12 => 12
    | 13 => 23
    | 14 => 26
    | 15 => 18
    | 16 => 19
    | 17 => 25
    | 18 => 20
    | 19 => 21
    | 20 => 24
    | 21 => 22
    | 22 => 27
    | 23 => 3
    | 24 => 16
    | 25 => 17
    | _ => 7
  pivot := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 8
    | 5 => 7
    | 6 => 9
    | 7 => 0
    | 8 => 0
    | 9 => 5
    | 10 => 0
    | 11 => 4
    | 12 => 6
    | 13 => 0
    | 14 => 16
    | 15 => 0
    | 16 => 10
    | 17 => 15
    | 18 => 0
    | 19 => 11
    | 20 => 13
    | 21 => 12
    | 22 => 14
    | 23 => 0
    | 24 => 1
    | 25 => 2
    | _ => 3
  gate := fun i => match i.val with
    | 0 => 4
    | 1 => 3
    | 2 => 5
    | 3 => 6
    | 4 => 1
    | 5 => 10
    | 6 => 11
    | _ => 13
  a := fun i => match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 0
    | 3 => 1
    | 4 => 1
    | 5 => 2
    | 6 => 0
    | _ => 2
  b := fun i => match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 1
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 1
    | _ => 0
  plane :=
    let e0 : Col → Nat := seed (6^8) 0
    let e10 : Col → Nat := seed (6^8) 1
    let e23 : Col → Nat := seed (6^8) 2
    let e7 : Col → Nat := pick 8 0 e10
    let e11 : Col → Nat := fun i => e10 i ^^^ e7 i
    let e8 : Col → Nat := pick 8 1 e7
    let e26 : Col → Nat := fun i => e7 i ^^^ e8 i
    let e1 : Col → Nat := pick 8 2 e0
    let e9 : Col → Nat := fun i => e0 i ^^^ e1 i
    let e4 : Col → Nat := fun i => e8 i ^^^ e9 i
    let e3 : Col → Nat := pick 8 3 e4
    let e12 : Col → Nat := fun i => e4 i ^^^ e3 i
    let e6 : Col → Nat := fun i => e11 i ^^^ e12 i
    let e5 : Col → Nat := fun i => e1 i ^^^ e6 i
    let e2 : Col → Nat := pick 8 4 e3
    let e24 : Col → Nat := fun i => e3 i ^^^ e2 i
    let e25 : Col → Nat := fun i => e2 i ^^^ e5 i
    let e15 : Col → Nat := pick 8 5 e25
    let e16 : Col → Nat := fun i => e25 i ^^^ e15 i
    let e18 : Col → Nat := pick 8 6 e15
    let e19 : Col → Nat := fun i => e15 i ^^^ e18 i
    let e21 : Col → Nat := fun i => e18 i ^^^ e23 i
    let e13 : Col → Nat := pick 8 7 e24
    let e20 : Col → Nat := fun i => e24 i ^^^ e13 i
    let e17 : Col → Nat := fun i => e13 i ^^^ e16 i
    let e14 : Col → Nat := fun i => e19 i ^^^ e20 i
    let e22 : Col → Nat := fun i => e14 i ^^^ e26 i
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
      | _ => e26

theorem schedule_ok : schedule.ok star := by decide +kernel
theorem stateBound : total (code star) ≤ 9314 := by
  have h := upper schedule_ok [4,6,5,25,21,17,14,22] [7,8,1,3,2,15,18,13] 21 (by decide +kernel)
  exact h.trans (by decide +kernel)
end FiveCDC.B2
