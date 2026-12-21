-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Symmetries
namespace FiveCDC.S1
open Graph
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000

abbrev V := Fin 20
abbrev E := Fin 30
def ends (e : E) : V × V :=
  match e.val with
  | 0 => (0,5)
  | 1 => (5,7)
  | 2 => (1,18)
  | 3 => (18,2)
  | 4 => (1,6)
  | 5 => (6,8)
  | 6 => (2,3)
  | 7 => (2,7)
  | 8 => (3,4)
  | 9 => (3,8)
  | 10 => (8,5)
  | 11 => (4,0)
  | 12 => (4,9)
  | 13 => (9,6)
  | 14 => (13,15)
  | 15 => (14,16)
  | 16 => (10,11)
  | 17 => (10,15)
  | 18 => (15,17)
  | 19 => (11,12)
  | 20 => (11,16)
  | 21 => (16,13)
  | 22 => (12,17)
  | 23 => (17,14)
  | 24 => (0,19)
  | 25 => (19,12)
  | 26 => (1,13)
  | 27 => (7,10)
  | 28 => (9,14)
  | _ => (18,19)
def star (u : V) : Port → E :=
  match u.val with
  | 0 => fun a => if a = 0 then 0 else if a = 1 then 11 else 24
  | 1 => fun a => if a = 0 then 2 else if a = 1 then 4 else 26
  | 2 => fun a => if a = 0 then 3 else if a = 1 then 6 else 7
  | 3 => fun a => if a = 0 then 6 else if a = 1 then 8 else 9
  | 4 => fun a => if a = 0 then 8 else if a = 1 then 11 else 12
  | 5 => fun a => if a = 0 then 0 else if a = 1 then 1 else 10
  | 6 => fun a => if a = 0 then 4 else if a = 1 then 5 else 13
  | 7 => fun a => if a = 0 then 1 else if a = 1 then 7 else 27
  | 8 => fun a => if a = 0 then 5 else if a = 1 then 9 else 10
  | 9 => fun a => if a = 0 then 12 else if a = 1 then 13 else 28
  | 10 => fun a => if a = 0 then 16 else if a = 1 then 17 else 27
  | 11 => fun a => if a = 0 then 16 else if a = 1 then 19 else 20
  | 12 => fun a => if a = 0 then 19 else if a = 1 then 22 else 25
  | 13 => fun a => if a = 0 then 14 else if a = 1 then 21 else 26
  | 14 => fun a => if a = 0 then 15 else if a = 1 then 23 else 28
  | 15 => fun a => if a = 0 then 14 else if a = 1 then 17 else 18
  | 16 => fun a => if a = 0 then 15 else if a = 1 then 20 else 21
  | 17 => fun a => if a = 0 then 18 else if a = 1 then 22 else 23
  | 18 => fun a => if a = 0 then 2 else if a = 1 then 3 else 29
  | _ => fun a => if a = 0 then 24 else if a = 1 then 25 else 29
theorem inc : Inc star ends := by
  constructor
  · exact (show ∀ v i j, star v i = star v j → i = j by decide +kernel)
  · exact (show ∀ e v, (∃ a, star v a = e) ↔ v = (ends e).1 ∨ v = (ends e).2 by decide +kernel)
  · decide +kernel
  · decide +kernel

def nbr := neighbors star ends
def aut (t : Fin 1) (u : V) : V :=
  ⟨((0x9ca307b9ac5a928398a418820 : Nat) >>> (5*(20*t.val+u.val))) % 32 % 20,
    Nat.mod_lt _ (by decide)⟩
theorem table : Test nbr aut 1 9 := by decide +kernel
noncomputable def allAutos : Fin 1 ≃ Automorphisms nbr := table.equiv
theorem key : fingerprint nbr = 8658 := by decide +kernel

end FiveCDC.S1

namespace FiveCDC.S2
open Graph
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000

abbrev V := Fin 20
abbrev E := Fin 30
def ends (e : E) : V × V :=
  match e.val with
  | 0 => (0,5)
  | 1 => (5,7)
  | 2 => (1,2)
  | 3 => (1,6)
  | 4 => (6,8)
  | 5 => (2,3)
  | 6 => (2,7)
  | 7 => (3,4)
  | 8 => (3,8)
  | 9 => (8,5)
  | 10 => (4,0)
  | 11 => (4,9)
  | 12 => (9,6)
  | 13 => (13,15)
  | 14 => (14,16)
  | 15 => (10,11)
  | 16 => (10,15)
  | 17 => (15,17)
  | 18 => (11,12)
  | 19 => (11,16)
  | 20 => (16,13)
  | 21 => (12,17)
  | 22 => (17,14)
  | 23 => (0,18)
  | 24 => (18,12)
  | 25 => (1,19)
  | 26 => (19,13)
  | 27 => (7,10)
  | 28 => (9,14)
  | _ => (18,19)
def star (u : V) : Port → E :=
  match u.val with
  | 0 => fun a => if a = 0 then 0 else if a = 1 then 10 else 23
  | 1 => fun a => if a = 0 then 2 else if a = 1 then 3 else 25
  | 2 => fun a => if a = 0 then 2 else if a = 1 then 5 else 6
  | 3 => fun a => if a = 0 then 5 else if a = 1 then 7 else 8
  | 4 => fun a => if a = 0 then 7 else if a = 1 then 10 else 11
  | 5 => fun a => if a = 0 then 0 else if a = 1 then 1 else 9
  | 6 => fun a => if a = 0 then 3 else if a = 1 then 4 else 12
  | 7 => fun a => if a = 0 then 1 else if a = 1 then 6 else 27
  | 8 => fun a => if a = 0 then 4 else if a = 1 then 8 else 9
  | 9 => fun a => if a = 0 then 11 else if a = 1 then 12 else 28
  | 10 => fun a => if a = 0 then 15 else if a = 1 then 16 else 27
  | 11 => fun a => if a = 0 then 15 else if a = 1 then 18 else 19
  | 12 => fun a => if a = 0 then 18 else if a = 1 then 21 else 24
  | 13 => fun a => if a = 0 then 13 else if a = 1 then 20 else 26
  | 14 => fun a => if a = 0 then 14 else if a = 1 then 22 else 28
  | 15 => fun a => if a = 0 then 13 else if a = 1 then 16 else 17
  | 16 => fun a => if a = 0 then 14 else if a = 1 then 19 else 20
  | 17 => fun a => if a = 0 then 17 else if a = 1 then 21 else 22
  | 18 => fun a => if a = 0 then 23 else if a = 1 then 24 else 29
  | _ => fun a => if a = 0 then 25 else if a = 1 then 26 else 29
theorem inc : Inc star ends := by
  constructor
  · exact (show ∀ v i j, star v i = star v j → i = j by decide +kernel)
  · exact (show ∀ e v, (∃ a, star v a = e) ↔ v = (ends e).1 ∨ v = (ends e).2 by decide +kernel)
  · decide +kernel
  · decide +kernel

def nbr := neighbors star ends
def aut (t : Fin 4) (u : V) : V :=
  ⟨((0x94e115b98d7a923390464140194deb8a98d838e8494c2190019c96f829ac8b8e348885418209ca307b9ac5a928398a418820 : Nat) >>> (5*(20*t.val+u.val))) % 32 % 20,
    Nat.mod_lt _ (by decide)⟩
theorem table : Test nbr aut 2 18 := by decide +kernel
noncomputable def allAutos : Fin 4 ≃ Automorphisms nbr := table.equiv
theorem key : fingerprint nbr = 9474 := by decide +kernel

end FiveCDC.S2
