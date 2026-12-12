import HomologicalSnark.NamedCoordinates
import HomologicalSnark.NamedLarge

/-! Exact forbidden-set cardinalities and nonzero even cycle counts.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.NamedExamples

set_option maxRecDepth 42000
set_option maxHeartbeats 1500000
set_option Elab.async false

private def petersenChart : EdgeChart 15 5 where
  pick i := ([0,1,2,3,4] : List (Fin 15))[i.val]!
  rows := [0xce1,0x1b22,0x31c4,0x6268,0x4790]
  extra := 5
  odd := 0x3e0
  order := [(0,4,10),(0,1,11),(1,2,12),(2,3,13),(3,4,14),
     (5,9,10),(5,6,12),(8,9,13),(6,7,14)]

private def petersenCodes : List (BitVec 5) :=
  [31,26,13,22,11,21]

theorem petersen_ratio : TableRatio petersen 16 31 :=
  petersenChart.table_count petersen_exact petersenCodes
    (by decide +kernel) (by decide +kernel)

private def blanusaOneChart : EdgeChart 27 9 where
  pick i := ([0,1,2,3,4,5,6,13,14] : List (Fin 27))[i.val]!
  rows := [0x3108401,0x2d10d82,0x4cd9984,0x4c21008,0x2de8110,0x50c0220,
     0x1ce03c0,0x372000,0x69c000]
  extra := 15
  odd := 0xf8000
  order := [(0,1,10),(1,2,11),(2,3,12),(5,6,9),(4,10,25),
     (6,7,11),(5,12,26),(13,20,25),(13,14,21),(15,16,20),
     (0,9,24),(4,7,8),(15,19,24),(18,19,21),(3,8,23),
     (14,22,23),(17,18,26)]

private def blanusaOneCodes : List (BitVec 9) :=
  [443,421,501,442,383,326,429,475,509,474,255,198,379,298,245,
     186,301,347,189,213]

theorem blanusaOne_ratio : TableRatio blanusaOne 452 511 :=
  blanusaOneChart.table_count blanusaOne_exact blanusaOneCodes
    (by decide +kernel) (by decide +kernel)

private def blanusaTwoChart : EdgeChart 27 9 where
  pick i := ([0,1,2,3,4,6,7,13,14] : List (Fin 27))[i.val]!
  rows := [0x31f0001,0x50c1222,0x1ce1224,0x2d10508,0x3108630,0x5038a40,
     0x4cd8980,0x372000,0x69c000]
  extra := 15
  odd := 0xf8000
  order := [(1,2,12),(3,7,8),(3,4,10),(6,7,11),(4,5,12),
     (13,14,21),(2,8,23),(0,10,25),(1,11,26),(5,6,9),
     (13,20,25),(14,22,23),(15,16,20),(16,17,22),(0,9,24),
     (15,19,24),(17,18,26)]

private def blanusaTwoCodes : List (BitVec 9) :=
  [479,443,427,383,370,332,445,503,429,255,242,204,471,319,342,
     171,317,243,205]

theorem blanusaTwo_ratio : TableRatio blanusaTwo 443 511 :=
  blanusaTwoChart.table_count blanusaTwo_exact blanusaTwoCodes
    (by decide +kernel) (by decide +kernel)

private def flowerFiveChart : EdgeChart 30 10 where
  pick i := ([0,1,3,4,6,7,12,13,18,19] : List (Fin 30))[i.val]!
  rows := [0x1b000005,0x36000006,0x1ea28a28,0x30c30c30,0x5a28b40,0x6c30d80,
     0x5a2d000,0x6c36000,0x5b40000,0x6d80000]
  extra := 5
  odd := 0x16820820
  order := [(0,1,2),(6,7,8),(12,13,14),(18,19,20),(0,3,27),
     (3,6,9),(9,12,15),(15,18,21),(21,24,27),(1,4,29),
     (4,7,10),(10,13,16),(16,19,22),(2,5,28),(5,8,11),
     (11,14,17),(17,20,23),(23,26,29),(24,25,26)]

private def flowerFiveCodes : List (BitVec 10) :=
  [990,923,350,443,430,1019,1006,859,606,699,686,1014,921,934,374,
     441,1005,871,631,605,685,505,345,358,758,665,678,493,359,759,
     733,679]

theorem flowerFive_ratio : TableRatio flowerFive 1023 1023 :=
  flowerFiveChart.table_count flowerFive_exact flowerFiveCodes
    (by decide +kernel) (by decide +kernel)

private def loupekineOneChart : EdgeChart 33 11 where
  pick i := ([0,1,2,3,4,5,8,9,10,12,16] : List (Fin 33))[i.val]!
  rows := [0x8e6e8801,0x130846002,0xb0e66084,0x856e0088,0xb3e8850,0x10e0c8860,
     0x26888900,0x60866200,0x460e0c00,0x26b65000,0xe70000]
  extra := 17
  odd := 0x3e0000
  order := [(1,5,32),(3,4,24),(1,2,28),(4,5,6),(2,3,7),
     (9,13,28),(9,10,30),(12,13,14),(17,21,30),(17,18,32),
     (0,6,27),(0,7,31),(8,14,29),(8,15,27),(10,11,15),
     (16,22,31),(16,23,29),(20,21,22),(18,19,23),(11,12,25),
     (19,20,26)]

private def loupekineOneCodes : List (BitVec 11) :=
  [2031,1962,1901,1174,1899,1207,1494,2029,1397,1239,877,150,2039,1909,1751,
     1717,2026,1773,1771,874,751,682,2037,982,1979,1883,1535,1405,1370,1247,
     1403,191,2011,991,957,922]

theorem loupekineOne_ratio : TableRatio loupekineOne 1935 2047 :=
  loupekineOneChart.table_count loupekineOne_exact loupekineOneCodes
    (by decide +kernel) (by decide +kernel)

private def loupekineTwoChart : EdgeChart 33 11 where
  pick i := ([0,1,2,3,4,5,8,9,10,12,16] : List (Fin 33))[i.val]!
  rows := [0xa8d86001,0x116328802,0x96508884,0x856e0088,0x2d886050,0x128ba6060,
     0x26888900,0x60866200,0x460e0c00,0x26b65000,0xe70000]
  extra := 17
  odd := 0x3e0000
  order := [(1,5,32),(3,4,24),(1,2,28),(4,5,6),(2,3,7),
     (8,15,28),(9,10,30),(10,11,15),(17,21,30),(17,18,32),
     (0,6,27),(0,7,31),(9,13,27),(11,12,25),(12,13,14),
     (16,22,31),(20,21,22),(24,25,26),(8,14,29),(16,23,29),
     (19,20,26)]

private def loupekineTwoCodes : List (BitVec 11) :=
  [2031,1962,1878,1197,1911,1195,1517,2006,1397,1239,854,173,2027,1909,1751,
     1717,2026,1750,1783,874,751,682,2037,1005,1979,1179,2047,1405,1370,1247,
     1403,895,1499,991,957,922]

theorem loupekineTwo_ratio : TableRatio loupekineTwo 1977 2047 :=
  loupekineTwoChart.table_count loupekineTwo_exact loupekineTwoCodes
    (by decide +kernel) (by decide +kernel)

private def flowerSevenChart : EdgeChart 42 14 where
  pick i := ([0,1,3,4,6,7,12,13,18,19,24,25,30,31] : List (Fin 42))[i.val]!
  rows := [0x1b000000005,0x36000000006,0x1ea28a28a28,0x30c30c30c30,0x5a28a28b40,0x6c30c30d80,
     0x5a28a2d000,0x6c30c36000,0x5a28b40000,0x6c30d80000,0x5a2d000000,0x6c36000000,
     0x5b40000000,0x6d80000000]
  extra := 5
  odd := 0x16820820820
  order := [(0,1,2),(6,7,8),(12,13,14),(18,19,20),(24,25,26),
     (30,31,32),(0,3,39),(3,6,9),(9,12,15),(15,18,21),
     (21,24,27),(27,30,33),(33,36,39),(1,4,41),(4,7,10),
     (10,13,16),(16,19,22),(22,25,28),(28,31,34),(2,5,40),
     (5,8,11),(11,14,17),(17,20,23),(23,26,29),(29,32,35),
     (35,38,41),(36,37,38)]

private def flowerSevenCodes : List (BitVec 14) :=
  [16350,16283,15710,15803,15790,14843,14830,14683,15070,15003,6110,6043,5470,5563,5550,
     7163,7150,7003,6750,6843,6830,16379,16366,16219,15966,16059,16046,13819,13806,13659,
     14046,13979,10206,10139,9566,9659,9646,11259,11246,11099,10846,10939,10926,16374,16281,
     16294,15734,15801,14841,14681,14694,15094,15001,15014,6134,6041,6054,5494,5561,7161,
     7001,7014,6774,6841,16365,16231,15991,15965,16045,13805,13671,14071,14045,13991,10231,
     10205,10151,9591,9565,9645,11245,11111,10871,10845,10925,8185,8025,8038,7798,7865,
     5625,5465,5478,5878,5785,5798,12278,12185,12198,11638,11705,10745,10585,10598,10998,
     10905,10918,8173,8039,7799,7773,7853,5613,5479,5879,5853,5799,12279,12253,12199,
     11639,11613,11693,10733,10599,10999,10973,10919]

theorem flowerSeven_ratio : TableRatio flowerSeven 16383 16383 :=
  flowerSevenChart.table_count flowerSeven_exact flowerSevenCodes
    (by decide +kernel) (by decide +kernel)

end HomologicalSnark.NamedExamples
