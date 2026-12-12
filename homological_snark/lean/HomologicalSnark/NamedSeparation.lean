import HomologicalSnark.NamedLarge

/-! Short separation certificates excluding four-bit sum-free maps on the
remaining named graphs. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.NamedExamples
open Presentation

variable {m : Nat} {G : Presentation m} {fs : List (BitVec m)} {n : Nat}

/-- Each certificate entry encodes two factor indices. The third factor
is determined by these two and the difference of the selected cycles. -/
private def checkPair (fs : List (BitVec m)) (x y : BitVec m) (k : Nat) :=
  match fs[k/256]?, fs[k%256]? with
  | some a, some b => fs.contains (x ^^^ y ^^^ a ^^^ b)
  | _, _ => false

private def checkRow (fs : List (BitVec m)) (x : BitVec m) :
    List (BitVec m) → List Nat → Bool
  | [], [] => true
  | y :: ys, k :: ks => checkPair fs x y k && checkRow fs x ys ks
  | _, _ => false

private def checkPairs (fs : List (BitVec m)) :
    List (BitVec m) → List (List Nat) → Bool
  | [], [] => true
  | x :: ys, ks :: cert => checkRow fs x ys ks && checkPairs fs ys cert
  | _, _ => false

private theorem row_sound (h : ExactFactors G fs n) {x : BitVec m}
    {ys : List (BitVec m)} {ks : List Nat} (ok : checkRow fs x ys ks = true) :
    ∀ y ∈ ys, G.Forbidden (x ^^^ y) := by
  induction ys generalizing ks with
  | nil => simp
  | cons y ys ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      simp only [checkRow,Bool.and_eq_true] at ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · apply tripleFrom_forbidden (fun t ht => (h.1 t).mp ht)
        have pair := ok.1
        unfold checkPair at pair
        split at pair
        · rename_i a b ha hb
          exact ⟨a,List.mem_of_getElem? ha,b,List.mem_of_getElem? hb,
            List.contains_iff_mem.mp pair⟩
        · contradiction
      · exact ih ok.2 z hz

private theorem pairs_sound (h : ExactFactors G fs n)
    {xs : List (BitVec m)} {cert : List (List Nat)} (ok : checkPairs fs xs cert = true) :
    xs.Pairwise (fun a b => G.Forbidden (a ^^^ b)) := by
  induction xs generalizing cert with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    cases cert with
    | nil => contradiction
    | cons ks cert =>
      simp only [checkPairs,Bool.and_eq_true] at ok
      exact List.pairwise_cons.mpr ⟨row_sound h ok.1,ih ok.2⟩

def ExcludesFour (G : Presentation m) := ∀ L : G.CycleMap 4, ¬ L.SumFreeImage

private theorem no_four (h : ExactFactors G fs n)
    (xs : List (BitVec m)) (cert : List (List Nat))
    (test : xs.length = 17 ∧ (xs.all fun x => G.stars.all fun s =>
      (0 :: s.pairs).contains (x &&& s.mask)) = true ∧ checkPairs fs xs cert = true) :
    ExcludesFour G := by
  intro L sf
  simp only [List.all_eq_true,List.contains_iff_mem] at test
  have bound := separating_cycles_bound L sf xs test.2.1 (pairs_sound h test.2.2)
  rw [test.1] at bound
  contradiction

set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option Elab.async false

theorem flowerFive_no_four : ExcludesFour flowerFive :=
  no_four flowerFive_exact
    [0x0,0x1dcebd5e,0x1dcee773,0x1dd5dd5e,0x1dd5eaf3,0x1dd5eb9e,
    0x1eaf3af3,0x1eaf3b9e,0x1eaf5773,0x1eb9dd5e,0x1eb9eaf3,0x1eb9eb9e,
    0x2bcebcee,0x2bcee775,0x2bcee7ae,0x2bd5dcee,0x2bd5eaf5]
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [528,272,273,530,525,270,271,267,268,1039,264,265,517,262,263],
    [16,17,786,524,14,15,11,12,1038,8,9,775,6,7],
    [19,18,13,12,1038,15,1037,781,262,6,5,264,8],
    [20,527,2068,12,1037,15,525,3603,7,263,265,9],
    [2068,527,11,781,525,15,7,263,521,266,10],
    [20,275,273,17,16,1801,258,2,2829,515],
    [274,530,16,17,258,2,1288,1,516],
    [273,17,531,4,3,259,516,1],
    [19,18,1,1287,772,258,2],
    [20,1287,1,516,259,3],
    [1543,2829,515,260,4],
    [276,18,272,17],
    [275,272,17],
    [272,17],
    [18],
    []]
    (by decide +kernel)

theorem loupekineOne_no_four : ExcludesFour loupekineOne :=
  no_four loupekineOne_exact
    [0x0,0xa33fb76f,0xbb3fd6ea,0x1f33db56d,0x735fb5eb,0x6b5feab7,
    0x18bbb6fd6,0x193bbd76d,0x15bdb6db5,0x1f3dab56d,0x1656dbbd7,0x17d6ddab5,
    0x9db75fea,0x1d5b5db6d,0xe5d6bb6f,0x11deb5fb5,0x1adea3fd6]
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [2572,1296,2069,528,532,2065,1045,268,266,522,517,1800,518,1547,3087],
    [1296,784,528,533,787,1044,12,10,6174,517,1800,1032,1802,1544],
    [1299,16,20,1554,2580,15,266,10,5,5398,6,2059,3343],
    [531,1295,1299,21,270,266,1286,259,1543,264,773,3087],
    [1039,1043,270,1040,264,11,2,3343,776,772,1543],
    [530,279,1809,3860,1029,776,1031,2,11,264],
    [17,278,2315,4371,521,8,3603,266,774],
    [532,261,1546,774,7,260,523,262],
    [1,2,259,1543,520,263,6173],
    [1047,2070,1303,781,788,1039],
    [2070,1293,1550,1815,12],
    [279,278,21,273],
    [1047,533,272],
    [272,530],
    [787],
    []]
    (by decide +kernel)

theorem loupekineTwo_no_four : ExcludesFour loupekineTwo :=
  no_four loupekineTwo_exact
    [0x0,0xa33fb76f,0xbb3fd6ea,0x1eb3db5d6,0x6b5fb5b7,0x735feaeb,
    0x193bb6f6d,0x18bbbd7d6,0x15bdb6db5,0x1ebdab5d6,0x356f3feb,0x17d6d3db5,
    0x1656dbbd7,0x17d6ddab5,0x9db75fea,0x1cdb5dbd6,0xe5d6bb6f]
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1047,1303,279,535,270,780,1301,527,523,3093,262,522,772,1800,518],
    [1296,23,528,14,787,1038,525,3348,522,6,6174,517,1800,1288],
    [1302,23,20,1554,1044,15,11,266,266,10,261,5398,6],
    [534,1301,1293,270,15,4119,265,264,10,3,1543,520],
    [1045,1037,21,1037,3344,1031,267,3345,258,2057,264],
    [530,279,1809,1803,4630,1,2058,776,1031,2],
    [17,278,3,1029,2315,4371,521,8,2057],
    [532,4374,1803,260,1546,774,7,261],
    [3,258,258,2,259,1543,520],
    [21,279,19,1047,2070,269],
    [1297,535,1292,1294,268],
    [532,2070,1047,527],
    [2070,1293,526],
    [279,278],
    [1303],
    []]
    (by decide +kernel)

theorem goldbergThree_no_four : ExcludesFour goldbergThree :=
  no_four goldbergThree_exact
    [0x0,0x16fb5eb9f,0x96f2bbfd6,0x56def2f9d,0x56df5cf9d,0x56dfd69bb,
    0xd6d79ddf2,0x97aee739f,0x97aef2fd6,0x97af5cfd6,0x97af9d5e7,0x9bb56dfd6,
    0x5e797af9d,0xdf2d6d79d,0x2bbfd696f,0xabb6e7b5e,0x6e7b5eabb]
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [787,798,275,1305,1049,792,2078,1822,533,533,3606,3094,259,8486,521],
    [793,19,1310,1054,1303,1564,1562,534,534,1300,1555,3,781,3086],
    [30,1299,1043,790,2324,2332,21,21,2837,2846,1029,1545,9],
    [2584,2326,24,2332,2324,533,533,2583,2841,1,269,521],
    [25,1301,2843,2845,533,279,1299,1556,517,1550,521],
    [279,1553,1554,536,1046,276,1810,516,268,1030],
    [284,282,532,537,2324,275,270,521,1029],
    [30,28,28,2324,273,270,521,2057],
    [26,26,2324,274,270,528,1801],
    [26,1556,1297,1294,518,2],
    [533,274,270,1294,2],
    [22,1029,261,270],
    [262,1030,268],
    [281,790],
    [1304],
    []]
    (by decide +kernel)

theorem flowerSeven_no_four : ExcludesFour flowerSeven :=
  no_four flowerSeven_exact
    [0x0,0x1dcebcebd5e,0x1dcebcee773,0x1dcebd5dd5e,0x1dcebd5eaf3,0x1dcebd5eb9e,
    0x1dcee773af3,0x1dcee773b9e,0x1dcee775773,0x1dcee7abd5e,0x1dcee7ae773,0x1dd5dcebd5e,
    0x1dd5dcee773,0x1dd5dd5dd5e,0x1dd5dd5eaf3,0x1dd5dd5eb9e,0x1dd5eaf3af3]
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [592,336,337,594,1620,331,332,588,844,1347,576,320,321,578,584],
    [80,81,850,847,75,76,844,588,576,1347,64,65,834,585],
    [83,82,844,334,79,76,332,320,64,1347,67,66,72],
    [84,335,333,1098,75,76,321,65,67,1347,68,585],
    [333,335,78,74,330,578,834,66,68,1347,1351],
    [84,339,83,339,67,323,579,324,322,585],
    [338,82,83,66,67,323,322,324,581],
    [84,340,68,324,68,836,67,582],
    [592,65,64,320,321,1089,584],
    [64,65,64,65,1088,582],
    [592,336,337,594,78],
    [80,81,850,334],
    [83,82,75],
    [84,846],
    [591],
    []]
    (by decide +kernel)

end HomologicalSnark.NamedExamples
