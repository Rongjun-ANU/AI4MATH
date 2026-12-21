/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Scalar64
import JFlat.Rank101

open JFlat

def main : IO Unit := do
  unless decide Scalar64.Laws do throw (IO.userError "Invalid scalar operations")
  IO.println "Checked scalar laws, generator, inverses, monomial powers and single-slot scaling"
  unless KCert.check do throw (IO.userError "Invalid rank certificate")
  if KCert.same (KCert.inverse * KCert.matrix.submatrix KCert.rows KCert.cols) 0 then
    throw (IO.userError "Accepted a zero target")
  if KCert.same (KCert.basisCols * (0 : KCert.ArrayMat 6 12)) KCert.matrix then
    throw (IO.userError "Accepted a zero factor")
  IO.println "Checked both matrix identities over ZMod 101 and rejected a zero target and zero factor"
