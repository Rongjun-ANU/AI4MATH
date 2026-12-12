-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Symmetries
import FiveCDC.Flower
namespace FiveCDC.J
open Graph
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000

def nbr := neighbors star ends
def aut (t : Fin 20) (u : V) : V :=
  ⟨((0x10c2031ca452d2873dac94e307b9ac5a928398a41882094e3018820398a45a9287b9ac9ca3073dac52d2831ca410c209ca305a928398a41882094e3073dac9ca3010c2031ca452d2873dac52d2831ca410c209ca307b9ac94e3018820398a45a9287b9ac398a41882094e3073dac52d287b9ac9ca3010c2031ca452d2831ca410c209ca307b9ac5a92873dac94e3018820398a45a9281882094e3073dac52d2831ca45a9287b9ac9ca3010c2031ca410c209ca307b9ac5a928398a452d2873dac94e3018820398a4398a45a9287b9ac9ca3010c2094e3073dac52d2831ca410c2031ca452d2873dac94e30188209ca307b9ac5a928398a418820 : Nat) >>> (5*(20*t.val+u.val))) % 32 % 20,
    Nat.mod_lt _ (by decide)⟩
theorem table : Test nbr aut 0 10 := by decide +kernel
noncomputable def allAutos : Fin 20 ≃ Automorphisms nbr := table.equiv
theorem key : fingerprint nbr = 6490 := by decide +kernel

end FiveCDC.J
