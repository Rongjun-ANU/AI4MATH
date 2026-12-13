import SnarkRank.WordValue
import SnarkRank.PackedRows
import SnarkRank.FactorMasks
/-! Certificates for the incidence lists in Table 1.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search
open HomologicalSnark Presentation Census Packed
set_option synthInstance.maxSize 512
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
set_option Elab.async false

def frameB25 : Frame 63 :=
  ⟨[(52,1301715),(60,418097),(51,820463),(41,1238874),(58,128046),(42,39254),(31,1299839),(56,378639),(32,499021),(21,2093888),(62,2045687),(22,504686),(61,1447263),(50,1489243),(40,232427),(30,648679),(12,1124415),(20,679110),(8,1048585),(54,495540),(11,600127)],
   [(0,[2304923753005390543,3110715069482839989,7493861124136181585,9110716015220612945,9110716015225012049,9218802402042257233,9218802402043494225,9218803699122380625]),
    (1,[3074686267593453493,3074686267593454271,3110715069482839989,3656254028069597109,7490470445024485201,7493861124136181585,8786461174708248401,9110716015220612945,9110716015225012049,9218802402042252717,9218802402042253818,9218802402043494225,9218803699122380625]),
    (2,[2304923753005390543,3074686267593453493,3074686267593454271,3110715069482839989,7490470445024485201,8786461174708248401,9218802402042257233,9218802402043494225,9218802403308937041,9218803699122380625]),
    (3,[3074686267593453493,5385930077922787157,7493861124136181585,8786461174708248401,8786461179212930897,9110716015220612945,9218803699122380625,9220130612088610641]),
    (4,[2304923753005390543,3074686267593454271,3218806442981978037,5385930077922787157,8786461174708248401,9110716015225012049,9218802402042253818,9218802402043494225,9218803699122380625]),
    (5,[3218806442981978037,3656254028069597109,7493861124136181585,8786461179212930897,9218802402042253818,9218802402043494225,9218803699122380625,9220130612088610641]),
    (6,[3110715069482839989,3218806442981978037,3656254028069597109,8786461174708248401,9218802402042252717,9218802402042253818,9218802402043494225,9220130612088610641]),
    (7,[2304923753005390543,3074686267593454271,3110715069482839989,3218806442981978037,3656254028069597109,5385930077922787157,8786461174708248401,9110716015220612945,9110716015225012049,9218802402042252717,9218802402042253818,9218802402043494225,9218803699122380625,9220130612088610641]),
    (8,[3074686267593453493,3074686267593454271,3218806442981978037,3656254028069597109,7493861124136181585,8786461174708248401,8786461179212930897,9110716015220612945,9110716015225012049,9218802402042252717]),
    (9,[3074686267593453493,3218806442981978037,3656254028069597109,5385930077922787157,7490470445024485201,7493865736931057489,9110716015220612945,9110716015225012049,9218802403308937041,9218803699122380625]),
    (10,[2304923753005390543,3074686267593454271,3110715069482839989,5385930077922787157,7493865736931057489,8786461174708248401,8786461179212930897,9110716015220612945,9110716015225012049,9218802402042252717,9218802402042253818,9218802402042257233,9218802402043494225,9218803699122380625]),
    (11,[3074686267593453493,3074686267593454271,7493861124136181585,8786461174708248401,8786461179212930897,9110716015220612945,9218802402042257233,9218802402043494225]),
    (12,[3074686267593453493,3218806442981978037,8786461179212930897,9218802402042252717,9218802402042253818,9218803699122380625]),
    (13,[3074686267593454271,3656254028069597109,9218802402042253818,9218802402043494225,9218802403308937041,9218803699122380625,9220130612088610641]),
    (14,[2304923753005390543,3074686267593453493,3218806442981978037,5385930077922787157,7493861124136181585,8786461174708248401,9110716015225012049,9218802402042253818,9218802403308937041]),
    (15,[2304923753005390543,3110715069482839989,8786461179212930897,9110716015220612945,9110716015225012049,9218802402042253818,9218802402042257233,9218802402043494225,9218802403308937041,9220130612088610641]),
    (16,[3656254028069597109,5385930077922787157,7493861124136181585,9218802402042252717,9218802402042253818,9218802402042257233,9218803699122380625]),
    (17,[3074686267593454271,3110715069482839989,3218806442981978037,5385930077922787157,7493861124136181585,8786461179212930897,9218802402042252717,9218802402042253818,9218802402042257233,9218802402043494225,9218803699122380625,9220130612088610641]),
    (18,[2304923753005390543,3074686267593453493,3218806442981978037,5385930077922787157,7490470445024485201,8786461174708248401,8786461179212930897,9218802402042253818,9218802402042257233,9218802402043494225,9218803699122380625]),
    (19,[2304923753005390543,3074686267593454271,3110715069482839989,5385930077922787157,8786461174708248401,8786461179212930897,9110716015225012049,9218802402042257233,9218802402043494225,9220130612088610641]),
    (20,[2304923753005390543,3074686267593454271,3110715069482839989,5385930077922787157,8786461174708248401,8786461179212930897,9110716015225012049,9218802402042252717,9218802402042253818,9218802402042257233,9218802402043494225,9220130612088610641])]⟩

theorem girthB25 : simpleGirth B25 5 := by decide +kernel

theorem coordB25 : checkFrame (masksB25.map (BitVec.ofNat 63)) 21 frameB25 := by decide +kernel

namespace DataB25
word_value w := scatter ((masksB25.map (BitVec.ofNat 63)).map (pack frameB25))
theorem wordEq : scatter ((masksB25.map (BitVec.ofNat 63)).map (pack frameB25)) = w := by decide +kernel

word_value pairsLLLL := (conv 21 17 ((((w &&& full 20) &&& full 19) &&& full 18) &&& full 17) w)
theorem pairsLLLL_eq : conv 21 17 ((((w &&& full 20) &&& full 19) &&& full 18) &&& full 17) w = pairsLLLL := by decide +kernel
word_value pairsLLLH := (conv 21 17 ((((w &&& full 20) &&& full 19) &&& full 18) >>> (2^17)) w)
theorem pairsLLLH_eq : conv 21 17 ((((w &&& full 20) &&& full 19) &&& full 18) >>> (2^17)) w = pairsLLLH := by decide +kernel
word_value pairsLLL := (join 21 17 pairsLLLL pairsLLLH)
theorem pairsLLL_eq : conv 21 18 (((w &&& full 20) &&& full 19) &&& full 18) w = pairsLLL := by
  refine Eq.trans (convStep 21 17 (((w &&& full 20) &&& full 19) &&& full 18) w) ?_
  rw [pairsLLLL_eq,pairsLLLH_eq]
  decide +kernel
word_value pairsLLHL := (conv 21 17 ((((w &&& full 20) &&& full 19) >>> (2^18)) &&& full 17) w)
theorem pairsLLHL_eq : conv 21 17 ((((w &&& full 20) &&& full 19) >>> (2^18)) &&& full 17) w = pairsLLHL := by decide +kernel
word_value pairsLLHH := (conv 21 17 ((((w &&& full 20) &&& full 19) >>> (2^18)) >>> (2^17)) w)
theorem pairsLLHH_eq : conv 21 17 ((((w &&& full 20) &&& full 19) >>> (2^18)) >>> (2^17)) w = pairsLLHH := by decide +kernel
word_value pairsLLH := (join 21 17 pairsLLHL pairsLLHH)
theorem pairsLLH_eq : conv 21 18 (((w &&& full 20) &&& full 19) >>> (2^18)) w = pairsLLH := by
  refine Eq.trans (convStep 21 17 (((w &&& full 20) &&& full 19) >>> (2^18)) w) ?_
  rw [pairsLLHL_eq,pairsLLHH_eq]
  decide +kernel
word_value pairsLL := (join 21 18 pairsLLL pairsLLH)
theorem pairsLL_eq : conv 21 19 ((w &&& full 20) &&& full 19) w = pairsLL := by
  refine Eq.trans (convStep 21 18 ((w &&& full 20) &&& full 19) w) ?_
  rw [pairsLLL_eq,pairsLLH_eq]
  decide +kernel
word_value pairsLHLL := (conv 21 17 ((((w &&& full 20) >>> (2^19)) &&& full 18) &&& full 17) w)
theorem pairsLHLL_eq : conv 21 17 ((((w &&& full 20) >>> (2^19)) &&& full 18) &&& full 17) w = pairsLHLL := by decide +kernel
word_value pairsLHLH := (conv 21 17 ((((w &&& full 20) >>> (2^19)) &&& full 18) >>> (2^17)) w)
theorem pairsLHLH_eq : conv 21 17 ((((w &&& full 20) >>> (2^19)) &&& full 18) >>> (2^17)) w = pairsLHLH := by decide +kernel
word_value pairsLHL := (join 21 17 pairsLHLL pairsLHLH)
theorem pairsLHL_eq : conv 21 18 (((w &&& full 20) >>> (2^19)) &&& full 18) w = pairsLHL := by
  refine Eq.trans (convStep 21 17 (((w &&& full 20) >>> (2^19)) &&& full 18) w) ?_
  rw [pairsLHLL_eq,pairsLHLH_eq]
  decide +kernel
word_value pairsLHHL := (conv 21 17 ((((w &&& full 20) >>> (2^19)) >>> (2^18)) &&& full 17) w)
theorem pairsLHHL_eq : conv 21 17 ((((w &&& full 20) >>> (2^19)) >>> (2^18)) &&& full 17) w = pairsLHHL := by decide +kernel
word_value pairsLHHH := (conv 21 17 ((((w &&& full 20) >>> (2^19)) >>> (2^18)) >>> (2^17)) w)
theorem pairsLHHH_eq : conv 21 17 ((((w &&& full 20) >>> (2^19)) >>> (2^18)) >>> (2^17)) w = pairsLHHH := by decide +kernel
word_value pairsLHH := (join 21 17 pairsLHHL pairsLHHH)
theorem pairsLHH_eq : conv 21 18 (((w &&& full 20) >>> (2^19)) >>> (2^18)) w = pairsLHH := by
  refine Eq.trans (convStep 21 17 (((w &&& full 20) >>> (2^19)) >>> (2^18)) w) ?_
  rw [pairsLHHL_eq,pairsLHHH_eq]
  decide +kernel
word_value pairsLH := (join 21 18 pairsLHL pairsLHH)
theorem pairsLH_eq : conv 21 19 ((w &&& full 20) >>> (2^19)) w = pairsLH := by
  refine Eq.trans (convStep 21 18 ((w &&& full 20) >>> (2^19)) w) ?_
  rw [pairsLHL_eq,pairsLHH_eq]
  decide +kernel
word_value pairsL := (join 21 19 pairsLL pairsLH)
theorem pairsL_eq : conv 21 20 (w &&& full 20) w = pairsL := by
  refine Eq.trans (convStep 21 19 (w &&& full 20) w) ?_
  rw [pairsLL_eq,pairsLH_eq]
  decide +kernel
word_value pairsHLLL := (conv 21 17 ((((w >>> (2^20)) &&& full 19) &&& full 18) &&& full 17) w)
theorem pairsHLLL_eq : conv 21 17 ((((w >>> (2^20)) &&& full 19) &&& full 18) &&& full 17) w = pairsHLLL := by decide +kernel
word_value pairsHLLH := (conv 21 17 ((((w >>> (2^20)) &&& full 19) &&& full 18) >>> (2^17)) w)
theorem pairsHLLH_eq : conv 21 17 ((((w >>> (2^20)) &&& full 19) &&& full 18) >>> (2^17)) w = pairsHLLH := by decide +kernel
word_value pairsHLL := (join 21 17 pairsHLLL pairsHLLH)
theorem pairsHLL_eq : conv 21 18 (((w >>> (2^20)) &&& full 19) &&& full 18) w = pairsHLL := by
  refine Eq.trans (convStep 21 17 (((w >>> (2^20)) &&& full 19) &&& full 18) w) ?_
  rw [pairsHLLL_eq,pairsHLLH_eq]
  decide +kernel
word_value pairsHLHL := (conv 21 17 ((((w >>> (2^20)) &&& full 19) >>> (2^18)) &&& full 17) w)
theorem pairsHLHL_eq : conv 21 17 ((((w >>> (2^20)) &&& full 19) >>> (2^18)) &&& full 17) w = pairsHLHL := by decide +kernel
word_value pairsHLHH := (conv 21 17 ((((w >>> (2^20)) &&& full 19) >>> (2^18)) >>> (2^17)) w)
theorem pairsHLHH_eq : conv 21 17 ((((w >>> (2^20)) &&& full 19) >>> (2^18)) >>> (2^17)) w = pairsHLHH := by decide +kernel
word_value pairsHLH := (join 21 17 pairsHLHL pairsHLHH)
theorem pairsHLH_eq : conv 21 18 (((w >>> (2^20)) &&& full 19) >>> (2^18)) w = pairsHLH := by
  refine Eq.trans (convStep 21 17 (((w >>> (2^20)) &&& full 19) >>> (2^18)) w) ?_
  rw [pairsHLHL_eq,pairsHLHH_eq]
  decide +kernel
word_value pairsHL := (join 21 18 pairsHLL pairsHLH)
theorem pairsHL_eq : conv 21 19 ((w >>> (2^20)) &&& full 19) w = pairsHL := by
  refine Eq.trans (convStep 21 18 ((w >>> (2^20)) &&& full 19) w) ?_
  rw [pairsHLL_eq,pairsHLH_eq]
  decide +kernel
word_value pairsHHLL := (conv 21 17 ((((w >>> (2^20)) >>> (2^19)) &&& full 18) &&& full 17) w)
theorem pairsHHLL_eq : conv 21 17 ((((w >>> (2^20)) >>> (2^19)) &&& full 18) &&& full 17) w = pairsHHLL := by decide +kernel
word_value pairsHHLH := (conv 21 17 ((((w >>> (2^20)) >>> (2^19)) &&& full 18) >>> (2^17)) w)
theorem pairsHHLH_eq : conv 21 17 ((((w >>> (2^20)) >>> (2^19)) &&& full 18) >>> (2^17)) w = pairsHHLH := by decide +kernel
word_value pairsHHL := (join 21 17 pairsHHLL pairsHHLH)
theorem pairsHHL_eq : conv 21 18 (((w >>> (2^20)) >>> (2^19)) &&& full 18) w = pairsHHL := by
  refine Eq.trans (convStep 21 17 (((w >>> (2^20)) >>> (2^19)) &&& full 18) w) ?_
  rw [pairsHHLL_eq,pairsHHLH_eq]
  decide +kernel
word_value pairsHHHL := (conv 21 17 ((((w >>> (2^20)) >>> (2^19)) >>> (2^18)) &&& full 17) w)
theorem pairsHHHL_eq : conv 21 17 ((((w >>> (2^20)) >>> (2^19)) >>> (2^18)) &&& full 17) w = pairsHHHL := by decide +kernel
word_value pairsHHHH := (conv 21 17 ((((w >>> (2^20)) >>> (2^19)) >>> (2^18)) >>> (2^17)) w)
theorem pairsHHHH_eq : conv 21 17 ((((w >>> (2^20)) >>> (2^19)) >>> (2^18)) >>> (2^17)) w = pairsHHHH := by decide +kernel
word_value pairsHHH := (join 21 17 pairsHHHL pairsHHHH)
theorem pairsHHH_eq : conv 21 18 (((w >>> (2^20)) >>> (2^19)) >>> (2^18)) w = pairsHHH := by
  refine Eq.trans (convStep 21 17 (((w >>> (2^20)) >>> (2^19)) >>> (2^18)) w) ?_
  rw [pairsHHHL_eq,pairsHHHH_eq]
  decide +kernel
word_value pairsHH := (join 21 18 pairsHHL pairsHHH)
theorem pairsHH_eq : conv 21 19 ((w >>> (2^20)) >>> (2^19)) w = pairsHH := by
  refine Eq.trans (convStep 21 18 ((w >>> (2^20)) >>> (2^19)) w) ?_
  rw [pairsHHL_eq,pairsHHH_eq]
  decide +kernel
word_value pairsH := (join 21 19 pairsHL pairsHH)
theorem pairsH_eq : conv 21 20 (w >>> (2^20)) w = pairsH := by
  refine Eq.trans (convStep 21 19 (w >>> (2^20)) w) ?_
  rw [pairsHL_eq,pairsHH_eq]
  decide +kernel
word_value pairs := (join 21 20 pairsL pairsH)
theorem pairs_eq : conv 21 21 w w = pairs := by
  refine Eq.trans (convStep 21 20 w w) ?_
  rw [pairsL_eq,pairsH_eq]
  decide +kernel
word_value badLLLL := (conv 21 17 ((((w &&& full 20) &&& full 19) &&& full 18) &&& full 17) pairs)
theorem badLLLL_eq : conv 21 17 ((((w &&& full 20) &&& full 19) &&& full 18) &&& full 17) pairs = badLLLL := by decide +kernel
word_value badLLLH := (conv 21 17 ((((w &&& full 20) &&& full 19) &&& full 18) >>> (2^17)) pairs)
theorem badLLLH_eq : conv 21 17 ((((w &&& full 20) &&& full 19) &&& full 18) >>> (2^17)) pairs = badLLLH := by decide +kernel
word_value badLLL := (join 21 17 badLLLL badLLLH)
theorem badLLL_eq : conv 21 18 (((w &&& full 20) &&& full 19) &&& full 18) pairs = badLLL := by
  refine Eq.trans (convStep 21 17 (((w &&& full 20) &&& full 19) &&& full 18) pairs) ?_
  rw [badLLLL_eq,badLLLH_eq]
  decide +kernel
word_value badLLHL := (conv 21 17 ((((w &&& full 20) &&& full 19) >>> (2^18)) &&& full 17) pairs)
theorem badLLHL_eq : conv 21 17 ((((w &&& full 20) &&& full 19) >>> (2^18)) &&& full 17) pairs = badLLHL := by decide +kernel
word_value badLLHH := (conv 21 17 ((((w &&& full 20) &&& full 19) >>> (2^18)) >>> (2^17)) pairs)
theorem badLLHH_eq : conv 21 17 ((((w &&& full 20) &&& full 19) >>> (2^18)) >>> (2^17)) pairs = badLLHH := by decide +kernel
word_value badLLH := (join 21 17 badLLHL badLLHH)
theorem badLLH_eq : conv 21 18 (((w &&& full 20) &&& full 19) >>> (2^18)) pairs = badLLH := by
  refine Eq.trans (convStep 21 17 (((w &&& full 20) &&& full 19) >>> (2^18)) pairs) ?_
  rw [badLLHL_eq,badLLHH_eq]
  decide +kernel
word_value badLL := (join 21 18 badLLL badLLH)
theorem badLL_eq : conv 21 19 ((w &&& full 20) &&& full 19) pairs = badLL := by
  refine Eq.trans (convStep 21 18 ((w &&& full 20) &&& full 19) pairs) ?_
  rw [badLLL_eq,badLLH_eq]
  decide +kernel
word_value badLHLL := (conv 21 17 ((((w &&& full 20) >>> (2^19)) &&& full 18) &&& full 17) pairs)
theorem badLHLL_eq : conv 21 17 ((((w &&& full 20) >>> (2^19)) &&& full 18) &&& full 17) pairs = badLHLL := by decide +kernel
word_value badLHLH := (conv 21 17 ((((w &&& full 20) >>> (2^19)) &&& full 18) >>> (2^17)) pairs)
theorem badLHLH_eq : conv 21 17 ((((w &&& full 20) >>> (2^19)) &&& full 18) >>> (2^17)) pairs = badLHLH := by decide +kernel
word_value badLHL := (join 21 17 badLHLL badLHLH)
theorem badLHL_eq : conv 21 18 (((w &&& full 20) >>> (2^19)) &&& full 18) pairs = badLHL := by
  refine Eq.trans (convStep 21 17 (((w &&& full 20) >>> (2^19)) &&& full 18) pairs) ?_
  rw [badLHLL_eq,badLHLH_eq]
  decide +kernel
word_value badLHHL := (conv 21 17 ((((w &&& full 20) >>> (2^19)) >>> (2^18)) &&& full 17) pairs)
theorem badLHHL_eq : conv 21 17 ((((w &&& full 20) >>> (2^19)) >>> (2^18)) &&& full 17) pairs = badLHHL := by decide +kernel
word_value badLHHH := (conv 21 17 ((((w &&& full 20) >>> (2^19)) >>> (2^18)) >>> (2^17)) pairs)
theorem badLHHH_eq : conv 21 17 ((((w &&& full 20) >>> (2^19)) >>> (2^18)) >>> (2^17)) pairs = badLHHH := by decide +kernel
word_value badLHH := (join 21 17 badLHHL badLHHH)
theorem badLHH_eq : conv 21 18 (((w &&& full 20) >>> (2^19)) >>> (2^18)) pairs = badLHH := by
  refine Eq.trans (convStep 21 17 (((w &&& full 20) >>> (2^19)) >>> (2^18)) pairs) ?_
  rw [badLHHL_eq,badLHHH_eq]
  decide +kernel
word_value badLH := (join 21 18 badLHL badLHH)
theorem badLH_eq : conv 21 19 ((w &&& full 20) >>> (2^19)) pairs = badLH := by
  refine Eq.trans (convStep 21 18 ((w &&& full 20) >>> (2^19)) pairs) ?_
  rw [badLHL_eq,badLHH_eq]
  decide +kernel
word_value badL := (join 21 19 badLL badLH)
theorem badL_eq : conv 21 20 (w &&& full 20) pairs = badL := by
  refine Eq.trans (convStep 21 19 (w &&& full 20) pairs) ?_
  rw [badLL_eq,badLH_eq]
  decide +kernel
word_value badHLLL := (conv 21 17 ((((w >>> (2^20)) &&& full 19) &&& full 18) &&& full 17) pairs)
theorem badHLLL_eq : conv 21 17 ((((w >>> (2^20)) &&& full 19) &&& full 18) &&& full 17) pairs = badHLLL := by decide +kernel
word_value badHLLH := (conv 21 17 ((((w >>> (2^20)) &&& full 19) &&& full 18) >>> (2^17)) pairs)
theorem badHLLH_eq : conv 21 17 ((((w >>> (2^20)) &&& full 19) &&& full 18) >>> (2^17)) pairs = badHLLH := by decide +kernel
word_value badHLL := (join 21 17 badHLLL badHLLH)
theorem badHLL_eq : conv 21 18 (((w >>> (2^20)) &&& full 19) &&& full 18) pairs = badHLL := by
  refine Eq.trans (convStep 21 17 (((w >>> (2^20)) &&& full 19) &&& full 18) pairs) ?_
  rw [badHLLL_eq,badHLLH_eq]
  decide +kernel
word_value badHLHL := (conv 21 17 ((((w >>> (2^20)) &&& full 19) >>> (2^18)) &&& full 17) pairs)
theorem badHLHL_eq : conv 21 17 ((((w >>> (2^20)) &&& full 19) >>> (2^18)) &&& full 17) pairs = badHLHL := by decide +kernel
word_value badHLHH := (conv 21 17 ((((w >>> (2^20)) &&& full 19) >>> (2^18)) >>> (2^17)) pairs)
theorem badHLHH_eq : conv 21 17 ((((w >>> (2^20)) &&& full 19) >>> (2^18)) >>> (2^17)) pairs = badHLHH := by decide +kernel
word_value badHLH := (join 21 17 badHLHL badHLHH)
theorem badHLH_eq : conv 21 18 (((w >>> (2^20)) &&& full 19) >>> (2^18)) pairs = badHLH := by
  refine Eq.trans (convStep 21 17 (((w >>> (2^20)) &&& full 19) >>> (2^18)) pairs) ?_
  rw [badHLHL_eq,badHLHH_eq]
  decide +kernel
word_value badHL := (join 21 18 badHLL badHLH)
theorem badHL_eq : conv 21 19 ((w >>> (2^20)) &&& full 19) pairs = badHL := by
  refine Eq.trans (convStep 21 18 ((w >>> (2^20)) &&& full 19) pairs) ?_
  rw [badHLL_eq,badHLH_eq]
  decide +kernel
word_value badHHLL := (conv 21 17 ((((w >>> (2^20)) >>> (2^19)) &&& full 18) &&& full 17) pairs)
theorem badHHLL_eq : conv 21 17 ((((w >>> (2^20)) >>> (2^19)) &&& full 18) &&& full 17) pairs = badHHLL := by decide +kernel
word_value badHHLH := (conv 21 17 ((((w >>> (2^20)) >>> (2^19)) &&& full 18) >>> (2^17)) pairs)
theorem badHHLH_eq : conv 21 17 ((((w >>> (2^20)) >>> (2^19)) &&& full 18) >>> (2^17)) pairs = badHHLH := by decide +kernel
word_value badHHL := (join 21 17 badHHLL badHHLH)
theorem badHHL_eq : conv 21 18 (((w >>> (2^20)) >>> (2^19)) &&& full 18) pairs = badHHL := by
  refine Eq.trans (convStep 21 17 (((w >>> (2^20)) >>> (2^19)) &&& full 18) pairs) ?_
  rw [badHHLL_eq,badHHLH_eq]
  decide +kernel
word_value badHHHL := (conv 21 17 ((((w >>> (2^20)) >>> (2^19)) >>> (2^18)) &&& full 17) pairs)
theorem badHHHL_eq : conv 21 17 ((((w >>> (2^20)) >>> (2^19)) >>> (2^18)) &&& full 17) pairs = badHHHL := by decide +kernel
word_value badHHHH := (conv 21 17 ((((w >>> (2^20)) >>> (2^19)) >>> (2^18)) >>> (2^17)) pairs)
theorem badHHHH_eq : conv 21 17 ((((w >>> (2^20)) >>> (2^19)) >>> (2^18)) >>> (2^17)) pairs = badHHHH := by decide +kernel
word_value badHHH := (join 21 17 badHHHL badHHHH)
theorem badHHH_eq : conv 21 18 (((w >>> (2^20)) >>> (2^19)) >>> (2^18)) pairs = badHHH := by
  refine Eq.trans (convStep 21 17 (((w >>> (2^20)) >>> (2^19)) >>> (2^18)) pairs) ?_
  rw [badHHHL_eq,badHHHH_eq]
  decide +kernel
word_value badHH := (join 21 18 badHHL badHHH)
theorem badHH_eq : conv 21 19 ((w >>> (2^20)) >>> (2^19)) pairs = badHH := by
  refine Eq.trans (convStep 21 18 ((w >>> (2^20)) >>> (2^19)) pairs) ?_
  rw [badHHL_eq,badHHH_eq]
  decide +kernel
word_value badH := (join 21 19 badHL badHH)
theorem badH_eq : conv 21 20 (w >>> (2^20)) pairs = badH := by
  refine Eq.trans (convStep 21 19 (w >>> (2^20)) pairs) ?_
  rw [badHL_eq,badHH_eq]
  decide +kernel
word_value bad := (join 21 20 badL badH)
theorem bad_eq : conv 21 21 w pairs = bad := by
  refine Eq.trans (convStep 21 20 w pairs) ?_
  rw [badL_eq,badH_eq]
  decide +kernel

theorem tripleEq : triples 21 w = bad := by rw [triples,pairs_eq,bad_eq]

end DataB25

theorem receiptB25 : Receipt B25 frameB25 21 581 897120 6 24 [(17,24)] := by
  refine ⟨factorsOKB25,by rw [enumB25]; exact coordB25,by decide,?_⟩
  unfold Packed.census
  rw [enumB25]
  change report 21 (masksB25.map (BitVec.ofNat 63)).length 6 (scatter ((masksB25.map (BitVec.ofNat 63)).map (pack frameB25))) = _
  rw [DataB25.wordEq,report,DataB25.tripleEq]
  decide +kernel

end SnarkRank.Search
