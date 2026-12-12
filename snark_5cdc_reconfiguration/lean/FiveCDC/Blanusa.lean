-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Symmetries
namespace FiveCDC.B1
open Graph
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000

abbrev V := Fin 18
abbrev E := Fin 27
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
  | 23 => (0,12)
  | 24 => (1,13)
  | 25 => (7,10)
  | _ => (9,14)
def star (u : V) : Port → E :=
  match u.val with
  | 0 => fun a => if a = 0 then 0 else if a = 1 then 10 else 23
  | 1 => fun a => if a = 0 then 2 else if a = 1 then 3 else 24
  | 2 => fun a => if a = 0 then 2 else if a = 1 then 5 else 6
  | 3 => fun a => if a = 0 then 5 else if a = 1 then 7 else 8
  | 4 => fun a => if a = 0 then 7 else if a = 1 then 10 else 11
  | 5 => fun a => if a = 0 then 0 else if a = 1 then 1 else 9
  | 6 => fun a => if a = 0 then 3 else if a = 1 then 4 else 12
  | 7 => fun a => if a = 0 then 1 else if a = 1 then 6 else 25
  | 8 => fun a => if a = 0 then 4 else if a = 1 then 8 else 9
  | 9 => fun a => if a = 0 then 11 else if a = 1 then 12 else 26
  | 10 => fun a => if a = 0 then 15 else if a = 1 then 16 else 25
  | 11 => fun a => if a = 0 then 15 else if a = 1 then 18 else 19
  | 12 => fun a => if a = 0 then 18 else if a = 1 then 21 else 23
  | 13 => fun a => if a = 0 then 13 else if a = 1 then 20 else 24
  | 14 => fun a => if a = 0 then 14 else if a = 1 then 22 else 26
  | 15 => fun a => if a = 0 then 13 else if a = 1 then 16 else 17
  | 16 => fun a => if a = 0 then 14 else if a = 1 then 19 else 20
  | _ => fun a => if a = 0 then 17 else if a = 1 then 21 else 22
theorem inc : Inc star ends := by
  constructor
  · exact (show ∀ v i j, star v i = star v j → i = j by decide +kernel)
  · exact (show ∀ e v, (∃ a, star v a = e) ↔ v = (ends e).1 ∨ v = (ends e).2 by decide +kernel)
  · decide +kernel
  · decide +kernel

def nbr := neighbors star ends
def aut (t : Fin 8) (u : V) : V :=
  ⟨((0x83d6d53a2c08c02219053a62b7b14e83408094c4188e95c60c729ed00c241150649df08b5ca5b028018a2191278456e635ea48ce411905005eb8a98d838e8494c2190015be0a6b22e38d2221506082307b9ac5a928398a418820 : Nat) >>> (5*(18*t.val+u.val))) % 32 % 18,
    Nat.mod_lt _ (by decide)⟩
theorem table : Test nbr aut 0 2 := by decide +kernel
noncomputable def allAutos : Fin 8 ≃ Automorphisms nbr := table.equiv
theorem key : fingerprint nbr = 7168 := by decide +kernel

end FiveCDC.B1

namespace FiveCDC.B2
open Graph
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000

abbrev V := Fin 18
abbrev E := Fin 27
def ends (e : E) : V × V :=
  match e.val with
  | 0 => (0,5)
  | 1 => (5,7)
  | 2 => (1,2)
  | 3 => (1,6)
  | 4 => (6,8)
  | 5 => (2,7)
  | 6 => (7,9)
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
  | 23 => (0,12)
  | 24 => (1,13)
  | 25 => (2,10)
  | _ => (3,14)
def star (u : V) : Port → E :=
  match u.val with
  | 0 => fun a => if a = 0 then 0 else if a = 1 then 10 else 23
  | 1 => fun a => if a = 0 then 2 else if a = 1 then 3 else 24
  | 2 => fun a => if a = 0 then 2 else if a = 1 then 5 else 25
  | 3 => fun a => if a = 0 then 7 else if a = 1 then 8 else 26
  | 4 => fun a => if a = 0 then 7 else if a = 1 then 10 else 11
  | 5 => fun a => if a = 0 then 0 else if a = 1 then 1 else 9
  | 6 => fun a => if a = 0 then 3 else if a = 1 then 4 else 12
  | 7 => fun a => if a = 0 then 1 else if a = 1 then 5 else 6
  | 8 => fun a => if a = 0 then 4 else if a = 1 then 8 else 9
  | 9 => fun a => if a = 0 then 6 else if a = 1 then 11 else 12
  | 10 => fun a => if a = 0 then 15 else if a = 1 then 16 else 25
  | 11 => fun a => if a = 0 then 15 else if a = 1 then 18 else 19
  | 12 => fun a => if a = 0 then 18 else if a = 1 then 21 else 23
  | 13 => fun a => if a = 0 then 13 else if a = 1 then 20 else 24
  | 14 => fun a => if a = 0 then 14 else if a = 1 then 22 else 26
  | 15 => fun a => if a = 0 then 13 else if a = 1 then 16 else 17
  | 16 => fun a => if a = 0 then 14 else if a = 1 then 19 else 20
  | _ => fun a => if a = 0 then 17 else if a = 1 then 21 else 22
theorem inc : Inc star ends := by
  constructor
  · exact (show ∀ v i j, star v i = star v j → i = j by decide +kernel)
  · exact (show ∀ e v, (∃ a, star v a = e) ↔ v = (ends e).1 ∨ v = (ends e).2 by decide +kernel)
  · decide +kernel
  · decide +kernel

def nbr := neighbors star ends
def aut (t : Fin 4) (u : V) : V :=
  ⟨((0x2152038d067adaa845811388848cc029df0535717082c8adec53a0d494c74100110e307b9ac5a928398a418820 : Nat) >>> (5*(18*t.val+u.val))) % 32 % 18,
    Nat.mod_lt _ (by decide)⟩
theorem table : Test nbr aut 0 3 := by decide +kernel
noncomputable def allAutos : Fin 4 ≃ Automorphisms nbr := table.equiv
theorem key : fingerprint nbr = 7040 := by decide +kernel

end FiveCDC.B2
