-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Bound
import FiveCDC.TwentyB
namespace FiveCDC.S3
open Graph Parallel
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

def schedule : Plan 20 30 9 where
  root := 0
  rank := fun i => match i.val with
    | 0 => 1
    | 1 => 8
    | 2 => 15
    | 3 => 17
    | 4 => 11
    | 5 => 10
    | 6 => 14
    | 7 => 13
    | 8 => 4
    | 9 => 6
    | 10 => 9
    | 11 => 2
    | 12 => 5
    | 13 => 12
    | 14 => 26
    | 15 => 29
    | 16 => 21
    | 17 => 22
    | 18 => 28
    | 19 => 23
    | 20 => 24
    | 21 => 27
    | 22 => 25
    | 23 => 30
    | 24 => 3
    | 25 => 20
    | 26 => 16
    | 27 => 18
    | 28 => 7
    | _ => 19
  pivot := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 8
    | 6 => 7
    | 7 => 9
    | 8 => 0
    | 9 => 0
    | 10 => 5
    | 11 => 0
    | 12 => 4
    | 13 => 6
    | 14 => 0
    | 15 => 16
    | 16 => 0
    | 17 => 10
    | 18 => 15
    | 19 => 0
    | 20 => 11
    | 21 => 13
    | 22 => 12
    | 23 => 14
    | 24 => 0
    | 25 => 19
    | 26 => 1
    | 27 => 2
    | 28 => 3
    | _ => 18
  gate := fun i => match i.val with
    | 0 => 4
    | 1 => 3
    | 2 => 5
    | 3 => 6
    | 4 => 1
    | 5 => 2
    | 6 => 10
    | 7 => 11
    | _ => 13
  a := fun i => match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 0
    | 3 => 1
    | 4 => 1
    | 5 => 1
    | 6 => 2
    | 7 => 0
    | _ => 2
  b := fun i => match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 1
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 1
    | _ => 0
  plane :=
    let e0 : Col → Nat := seed (6^9) 0
    let e11 : Col → Nat := seed (6^9) 1
    let e24 : Col → Nat := seed (6^9) 2
    let e8 : Col → Nat := pick 9 0 e11
    let e12 : Col → Nat := fun i => e11 i ^^^ e8 i
    let e9 : Col → Nat := pick 9 1 e8
    let e28 : Col → Nat := fun i => e8 i ^^^ e9 i
    let e1 : Col → Nat := pick 9 2 e0
    let e10 : Col → Nat := fun i => e0 i ^^^ e1 i
    let e5 : Col → Nat := fun i => e9 i ^^^ e10 i
    let e4 : Col → Nat := pick 9 3 e5
    let e13 : Col → Nat := fun i => e5 i ^^^ e4 i
    let e7 : Col → Nat := fun i => e12 i ^^^ e13 i
    let e6 : Col → Nat := fun i => e1 i ^^^ e7 i
    let e2 : Col → Nat := pick 9 4 e4
    let e26 : Col → Nat := fun i => e4 i ^^^ e2 i
    let e3 : Col → Nat := pick 9 5 e6
    let e27 : Col → Nat := fun i => e6 i ^^^ e3 i
    let e29 : Col → Nat := fun i => e2 i ^^^ e3 i
    let e25 : Col → Nat := fun i => e24 i ^^^ e29 i
    let e16 : Col → Nat := pick 9 6 e27
    let e17 : Col → Nat := fun i => e27 i ^^^ e16 i
    let e19 : Col → Nat := pick 9 7 e16
    let e20 : Col → Nat := fun i => e16 i ^^^ e19 i
    let e22 : Col → Nat := fun i => e19 i ^^^ e25 i
    let e14 : Col → Nat := pick 9 8 e26
    let e21 : Col → Nat := fun i => e26 i ^^^ e14 i
    let e18 : Col → Nat := fun i => e14 i ^^^ e17 i
    let e15 : Col → Nat := fun i => e20 i ^^^ e21 i
    let e23 : Col → Nat := fun i => e15 i ^^^ e28 i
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
theorem bound : total (code star) ≤ 33432 := by
  have h := upper schedule_ok [5,7,6,29,25,22,18,15,23] [8,9,1,4,2,3,16,19,14] 24 (by decide +kernel)
  exact h.trans (by decide +kernel)
end FiveCDC.S3

namespace FiveCDC.S4
open Graph Parallel
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

def schedule : Plan 20 30 9 where
  root := 0
  rank := fun i => match i.val with
    | 0 => 1
    | 1 => 10
    | 2 => 11
    | 3 => 17
    | 4 => 13
    | 5 => 8
    | 6 => 16
    | 7 => 15
    | 8 => 4
    | 9 => 6
    | 10 => 9
    | 11 => 2
    | 12 => 5
    | 13 => 14
    | 14 => 26
    | 15 => 29
    | 16 => 21
    | 17 => 22
    | 18 => 28
    | 19 => 23
    | 20 => 24
    | 21 => 27
    | 22 => 25
    | 23 => 30
    | 24 => 3
    | 25 => 18
    | 26 => 20
    | 27 => 19
    | 28 => 7
    | _ => 12
  pivot := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 5
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 7
    | 7 => 9
    | 8 => 0
    | 9 => 0
    | 10 => 8
    | 11 => 0
    | 12 => 4
    | 13 => 6
    | 14 => 0
    | 15 => 16
    | 16 => 0
    | 17 => 10
    | 18 => 15
    | 19 => 0
    | 20 => 11
    | 21 => 13
    | 22 => 12
    | 23 => 14
    | 24 => 0
    | 25 => 1
    | 26 => 19
    | 27 => 2
    | 28 => 3
    | _ => 18
  gate := fun i => match i.val with
    | 0 => 4
    | 1 => 3
    | 2 => 8
    | 3 => 5
    | 4 => 6
    | 5 => 1
    | 6 => 10
    | 7 => 11
    | _ => 13
  a := fun i => match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | 4 => 1
    | 5 => 1
    | 6 => 2
    | 7 => 0
    | _ => 2
  b := fun i => match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 1
    | _ => 0
  plane :=
    let e0 : Col → Nat := seed (6^9) 0
    let e11 : Col → Nat := seed (6^9) 1
    let e24 : Col → Nat := seed (6^9) 2
    let e8 : Col → Nat := pick 9 0 e11
    let e12 : Col → Nat := fun i => e11 i ^^^ e8 i
    let e9 : Col → Nat := pick 9 1 e8
    let e28 : Col → Nat := fun i => e8 i ^^^ e9 i
    let e5 : Col → Nat := pick 9 2 e9
    let e10 : Col → Nat := fun i => e9 i ^^^ e5 i
    let e1 : Col → Nat := pick 9 3 e10
    let e2 : Col → Nat := fun i => e10 i ^^^ e1 i
    let e29 : Col → Nat := fun i => e0 i ^^^ e1 i
    let e4 : Col → Nat := pick 9 4 e5
    let e13 : Col → Nat := fun i => e5 i ^^^ e4 i
    let e7 : Col → Nat := fun i => e12 i ^^^ e13 i
    let e6 : Col → Nat := fun i => e2 i ^^^ e7 i
    let e3 : Col → Nat := pick 9 5 e4
    let e25 : Col → Nat := fun i => e4 i ^^^ e3 i
    let e27 : Col → Nat := fun i => e3 i ^^^ e6 i
    let e26 : Col → Nat := fun i => e25 i ^^^ e29 i
    let e16 : Col → Nat := pick 9 6 e27
    let e17 : Col → Nat := fun i => e27 i ^^^ e16 i
    let e19 : Col → Nat := pick 9 7 e16
    let e20 : Col → Nat := fun i => e16 i ^^^ e19 i
    let e22 : Col → Nat := fun i => e19 i ^^^ e24 i
    let e14 : Col → Nat := pick 9 8 e26
    let e21 : Col → Nat := fun i => e26 i ^^^ e14 i
    let e18 : Col → Nat := fun i => e14 i ^^^ e17 i
    let e15 : Col → Nat := fun i => e20 i ^^^ e21 i
    let e23 : Col → Nat := fun i => e15 i ^^^ e28 i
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
theorem bound : total (code star) ≤ 35500 := by
  have h := upper schedule_ok [29,7,6,27,26,22,18,15,23] [8,9,5,1,4,3,16,19,14] 24 (by decide +kernel)
  exact h.trans (by decide +kernel)
end FiveCDC.S4

namespace FiveCDC.S5
open Graph Parallel
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

def schedule : Plan 20 30 9 where
  root := 0
  rank := fun i => match i.val with
    | 0 => 1
    | 1 => 8
    | 2 => 15
    | 3 => 17
    | 4 => 11
    | 5 => 10
    | 6 => 14
    | 7 => 13
    | 8 => 4
    | 9 => 6
    | 10 => 9
    | 11 => 2
    | 12 => 5
    | 13 => 12
    | 14 => 26
    | 15 => 29
    | 16 => 21
    | 17 => 22
    | 18 => 28
    | 19 => 23
    | 20 => 24
    | 21 => 27
    | 22 => 25
    | 23 => 30
    | 24 => 3
    | 25 => 20
    | 26 => 18
    | 27 => 16
    | 28 => 7
    | _ => 19
  pivot := fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 8
    | 6 => 7
    | 7 => 9
    | 8 => 0
    | 9 => 0
    | 10 => 5
    | 11 => 0
    | 12 => 4
    | 13 => 6
    | 14 => 0
    | 15 => 16
    | 16 => 0
    | 17 => 10
    | 18 => 15
    | 19 => 0
    | 20 => 11
    | 21 => 13
    | 22 => 12
    | 23 => 14
    | 24 => 0
    | 25 => 19
    | 26 => 1
    | 27 => 2
    | 28 => 3
    | _ => 18
  gate := fun i => match i.val with
    | 0 => 4
    | 1 => 3
    | 2 => 5
    | 3 => 6
    | 4 => 2
    | 5 => 1
    | 6 => 10
    | 7 => 11
    | _ => 13
  a := fun i => match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 0
    | 3 => 1
    | 4 => 1
    | 5 => 0
    | 6 => 2
    | 7 => 0
    | _ => 2
  b := fun i => match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 1
    | 3 => 0
    | 4 => 0
    | 5 => 1
    | 6 => 0
    | 7 => 1
    | _ => 0
  plane :=
    let e0 : Col → Nat := seed (6^9) 0
    let e11 : Col → Nat := seed (6^9) 1
    let e24 : Col → Nat := seed (6^9) 2
    let e8 : Col → Nat := pick 9 0 e11
    let e12 : Col → Nat := fun i => e11 i ^^^ e8 i
    let e9 : Col → Nat := pick 9 1 e8
    let e28 : Col → Nat := fun i => e8 i ^^^ e9 i
    let e1 : Col → Nat := pick 9 2 e0
    let e10 : Col → Nat := fun i => e0 i ^^^ e1 i
    let e5 : Col → Nat := fun i => e9 i ^^^ e10 i
    let e4 : Col → Nat := pick 9 3 e5
    let e13 : Col → Nat := fun i => e5 i ^^^ e4 i
    let e7 : Col → Nat := fun i => e12 i ^^^ e13 i
    let e6 : Col → Nat := fun i => e1 i ^^^ e7 i
    let e2 : Col → Nat := pick 9 4 e6
    let e27 : Col → Nat := fun i => e6 i ^^^ e2 i
    let e3 : Col → Nat := pick 9 5 e2
    let e26 : Col → Nat := fun i => e2 i ^^^ e3 i
    let e29 : Col → Nat := fun i => e3 i ^^^ e4 i
    let e25 : Col → Nat := fun i => e24 i ^^^ e29 i
    let e16 : Col → Nat := pick 9 6 e27
    let e17 : Col → Nat := fun i => e27 i ^^^ e16 i
    let e19 : Col → Nat := pick 9 7 e16
    let e20 : Col → Nat := fun i => e16 i ^^^ e19 i
    let e22 : Col → Nat := fun i => e19 i ^^^ e25 i
    let e14 : Col → Nat := pick 9 8 e26
    let e21 : Col → Nat := fun i => e26 i ^^^ e14 i
    let e18 : Col → Nat := fun i => e14 i ^^^ e17 i
    let e15 : Col → Nat := fun i => e20 i ^^^ e21 i
    let e23 : Col → Nat := fun i => e15 i ^^^ e28 i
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
theorem bound : total (code star) ≤ 36778 := by
  have h := upper schedule_ok [5,7,6,29,25,22,18,15,23] [8,9,1,4,2,3,16,19,14] 24 (by decide +kernel)
  exact h.trans (by decide +kernel)
end FiveCDC.S5
