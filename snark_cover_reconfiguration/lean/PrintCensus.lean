-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Census
open SnarkCovers.Census
def main : IO Unit := ledger.forM fun r => IO.print (render r)
