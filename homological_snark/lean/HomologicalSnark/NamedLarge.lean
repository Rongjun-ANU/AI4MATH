import HomologicalSnark.NamedExamples

/-! The remaining named Table 1 graphs, with direct factor-list verification.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.NamedExamples
open Presentation

set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option Elab.async false

def flowerFive : Presentation 30 := ⟨[(0,1,2),(6,7,8),(12,13,14),(18,19,20),(24,25,26),(0,3,27),
  (3,6,9),(9,12,15),(15,18,21),(21,24,27),(1,4,29),(4,7,10),
  (10,13,16),(16,19,22),(22,25,28),(2,5,28),(5,8,11),(11,14,17),
  (17,20,23),(23,26,29)]⟩

theorem flowerFive_incidence :
    incidenceMatches flowerFive 20 (flowerEdges 5) = true := by decide +kernel

private def flowerFiveOrder : List (Star 30) := [(0,1,2),(0,3,27),(1,4,29),(2,5,28),(6,7,8),(3,6,9),
  (4,7,10),(5,8,11),(12,13,14),(9,12,15),(10,13,16),(11,14,17),
  (18,19,20),(15,18,21),(16,19,22),(17,20,23),(24,25,26),(21,24,27),
  (22,25,28),(23,26,29)]

def flowerFiveFactors : List (BitVec 30) :=
  [0x1dcebd5e,0x1dcee773,0x1dd5dd5e,0x1dd5eaf3,0x1dd5eb9e,0x1eaf3af3,
  0x1eaf3b9e,0x1eaf5773,0x1eb9dd5e,0x1eb9eaf3,0x1eb9eb9e,0x2bcebcee,
  0x2bcee775,0x2bcee7ae,0x2bd5dcee,0x2bd5eaf5,0x33af3b9d,0x33af57ab,
  0x33b9dceb,0x33b9dd5d,0x33b9eb9d,0x2e773af5,0x2e775775,0x2e7757ae,
  0x2e7abcee,0x2e7ae775,0x2e7ae7ae,0x35773b9d,0x357757ab,0x357abceb,
  0x357abd5d,0x357ae7ab]

theorem flowerFive_exact : ExactFactors flowerFive flowerFiveFactors 32 :=
  exact_of_check flowerFiveOrder (by decide +kernel)

theorem flowerFive_minimum : MinimumFive flowerFive :=
  five_of_check flowerFive_exact
    [0x1eb9eb9e,0x33af3b9d,0x2e7757ae,0x1eaf3af3,0x1dcebd5e]
    (by decide +kernel) (by decide +kernel)

def loupekineOne : Presentation 33 := ⟨[(0,6,27),(0,7,31),(1,5,32),(3,4,24),(1,2,28),(4,5,6),
  (2,3,7),(8,14,29),(8,15,27),(9,13,28),(11,12,25),(9,10,30),
  (12,13,14),(10,11,15),(16,22,31),(16,23,29),(17,21,30),(19,20,26),
  (17,18,32),(20,21,22),(18,19,23),(24,25,26)]⟩

theorem loupekineOne_incidence :
    incidenceMatches loupekineOne 22 (loupekineEdges false) = true := by decide +kernel

def loupekineOneFactors : List (BitVec 33) :=
  [0xa33fb76f,0xbb3fd6ea,0x1f33db56d,0x1eb3dead6,0x735fb5eb,0x6b5feab7,
  0x18bbb6fd6,0x193bbd76d,0x15bdb6db5,0x143dbebd7,0x1f3dab56d,0x1ebdaead6,
  0x2d6f3fb7,0x17d6d3db5,0x1656dbbd7,0x17d6ddab5,0x9db75fea,0x1d5b5db6d,
  0x55d7dbeb,0xfdd63dea,0xe5d6bb6f,0xfdd6daea,0x11deb5fb5,0x1adea3fd6,
  0x3e6fd6bb,0x1766db5db,0x8eb76f3f,0x1deb56d3d,0x1deb56dda,0x1c6b5eb5f,
  0x5ed76dbb,0xeed6ea3f,0x116ebd7db,0x1a6eab75f,0x1beead63d,0x1beead6da]

theorem loupekineOne_exact : ExactFactors loupekineOne loupekineOneFactors 36 :=
  exact_of_check loupekineOne.stars (by decide +kernel)

theorem loupekineOne_minimum : MinimumFive loupekineOne :=
  five_of_check loupekineOne_exact
    [0x1f3dab56d,0x1656dbbd7,0x8eb76f3f,0xa33fb76f,0xbb3fd6ea]
    (by decide +kernel) (by decide +kernel)

def loupekineTwo : Presentation 33 := ⟨[(0,6,27),(0,7,31),(1,5,32),(3,4,24),(1,2,28),(4,5,6),
  (2,3,7),(8,14,29),(8,15,28),(9,13,27),(11,12,25),(9,10,30),
  (12,13,14),(10,11,15),(16,22,31),(16,23,29),(17,21,30),(19,20,26),
  (17,18,32),(20,21,22),(18,19,23),(24,25,26)]⟩

theorem loupekineTwo_incidence :
    incidenceMatches loupekineTwo 22 (loupekineEdges true) = true := by decide +kernel

def loupekineTwoFactors : List (BitVec 33) :=
  [0xa33fb76f,0xbb3fd6ea,0x1eb3db5d6,0x1f33dea6d,0x6b5fb5b7,0x735feaeb,
  0x193bb6f6d,0x18bbbd7d6,0x15bdb6db5,0x143dbebd7,0x1ebdab5d6,0x1f3daea6d,
  0x356f3feb,0x17d6d3db5,0x1656dbbd7,0x17d6ddab5,0x9db75fea,0x1cdb5dbd6,
  0x4dd7dbb7,0xfdd63dea,0xe5d6bb6f,0xfdd6daea,0x11deb5fb5,0x1b5ea3f6d,
  0x3e6fd6bb,0x1766deadb,0x8eb7d73f,0x1deb56d3d,0x1deb56dda,0x1c6b5eb5f,
  0x5ed76dbb,0xeed6b53f,0x116eb6fdb,0x1a6eab75f,0x1beead63d,0x1beead6da]

theorem loupekineTwo_exact : ExactFactors loupekineTwo loupekineTwoFactors 36 :=
  exact_of_check loupekineTwo.stars (by decide +kernel)

theorem loupekineTwo_minimum : MinimumFive loupekineTwo :=
  five_of_check loupekineTwo_exact
    [0x193bb6f6d,0x1656dbbd7,0xeed6b53f,0xa33fb76f,0xbb3fd6ea]
    (by decide +kernel) (by decide +kernel)

def goldbergThree : Presentation 36 := ⟨[(0,11,35),(0,4,6),(1,2,34),(1,3,10),(2,4,5),(3,6,7),
  (7,8,33),(5,8,9),(11,12,23),(12,16,18),(10,13,14),(13,15,22),
  (14,16,17),(15,18,19),(9,19,20),(17,20,21),(23,24,35),(24,28,30),
  (22,25,26),(25,27,34),(26,28,29),(27,30,31),(21,31,32),(29,32,33)]⟩

theorem goldbergThree_incidence :
    incidenceMatches goldbergThree 24 goldbergEdges = true := by decide +kernel

def goldbergThreeFactors : List (BitVec 36) :=
  [0x16fb5eb9f,0x96f2bbfd6,0x56def2f9d,0x56df5cf9d,0x56dfd69bb,0xd6d79ddf2,
  0x97aee739f,0x97aef2fd6,0x97af5cfd6,0x97af9d5e7,0x1bbdf2de7,0x9bb56dfd6,
  0x5e797af9d,0xde71bbdf2,0xdf2d6d79d,0xdf2de71bb,0xdf2df2df2,0x2bbef2ee7,
  0x2bbf5cee7,0x2bbfd696f,0xabb6e7b5e,0x6e7b5eabb,0xee72bbef2,0xee72bbf5c,
  0xee739f97a,0xef2ee72bb,0xef2ef2ef2,0xef2ef2f5c,0xef2f5cef2,0xef2f5cf5c,
  0xef2f9d56d,0xef2fd697a,0xb5eabb6e7,0xb5eb5eb5e,0xb5eb9f16f,0xf5cee72bb,
  0xf5cef2ef2,0xf5cef2f5c,0xf5cf5cef2,0xf5cf5cf5c,0xf5cf9d56d,0xf5cfd697a,
  0x39f97aee7,0xb9f16fb5e,0x79ddf2d6d,0xf9d56def2,0xf9d56df5c,0xf9d5e797a,
  0xfd696f2bb,0xfd697aef2,0xfd697af5c,0xfd69bb56d]

theorem goldbergThree_exact : ExactFactors goldbergThree goldbergThreeFactors 52 :=
  exact_of_check goldbergThree.stars (by decide +kernel)

theorem goldbergThree_minimum : MinimumFive goldbergThree :=
  five_of_check goldbergThree_exact
    [0x56df5cf9d,0x2bbfd696f,0xfd696f2bb,0x16fb5eb9f,0x96f2bbfd6]
    (by decide +kernel) (by decide +kernel)

def flowerSeven : Presentation 42 := ⟨[(0,1,2),(6,7,8),(12,13,14),(18,19,20),(24,25,26),(30,31,32),
  (36,37,38),(0,3,39),(3,6,9),(9,12,15),(15,18,21),(21,24,27),
  (27,30,33),(33,36,39),(1,4,41),(4,7,10),(10,13,16),(16,19,22),
  (22,25,28),(28,31,34),(34,37,40),(2,5,40),(5,8,11),(11,14,17),
  (17,20,23),(23,26,29),(29,32,35),(35,38,41)]⟩

theorem flowerSeven_incidence :
    incidenceMatches flowerSeven 28 (flowerEdges 7) = true := by decide +kernel

private def flowerSevenOrder : List (Star 42) := [(0,1,2),(0,3,39),(1,4,41),(2,5,40),(6,7,8),(3,6,9),
  (4,7,10),(5,8,11),(12,13,14),(9,12,15),(10,13,16),(11,14,17),
  (18,19,20),(15,18,21),(16,19,22),(17,20,23),(24,25,26),(21,24,27),
  (22,25,28),(23,26,29),(30,31,32),(27,30,33),(28,31,34),(29,32,35),
  (36,37,38),(33,36,39),(34,37,40),(35,38,41)]

def flowerSevenFactors : List (BitVec 42) :=
  [0x1dcebcebd5e,0x1dcebcee773,0x1dcebd5dd5e,0x1dcebd5eaf3,0x1dcebd5eb9e,0x1dcee773af3,
  0x1dcee773b9e,0x1dcee775773,0x1dcee7abd5e,0x1dcee7ae773,0x1dd5dcebd5e,0x1dd5dcee773,
  0x1dd5dd5dd5e,0x1dd5dd5eaf3,0x1dd5dd5eb9e,0x1dd5eaf3af3,0x1dd5eaf3b9e,0x1dd5eaf5773,
  0x1dd5eb9dd5e,0x1dd5eb9eaf3,0x1dd5eb9eb9e,0x1eaf3af3af3,0x1eaf3af3b9e,0x1eaf3af5773,
  0x1eaf3b9dd5e,0x1eaf3b9eaf3,0x1eaf3b9eb9e,0x1eaf5773af3,0x1eaf5773b9e,0x1eaf5775773,
  0x1eaf57abd5e,0x1eaf57ae773,0x1eb9dcebd5e,0x1eb9dcee773,0x1eb9dd5dd5e,0x1eb9dd5eaf3,
  0x1eb9dd5eb9e,0x1eb9eaf3af3,0x1eb9eaf3b9e,0x1eb9eaf5773,0x1eb9eb9dd5e,0x1eb9eb9eaf3,
  0x1eb9eb9eb9e,0x2bcebcebcee,0x2bcebcee775,0x2bcebcee7ae,0x2bcebd5dcee,0x2bcebd5eaf5,
  0x2bcee773af5,0x2bcee775775,0x2bcee7757ae,0x2bcee7abcee,0x2bcee7ae775,0x2bcee7ae7ae,
  0x2bd5dcebcee,0x2bd5dcee775,0x2bd5dcee7ae,0x2bd5dd5dcee,0x2bd5dd5eaf5,0x2bd5eaf3af5,
  0x2bd5eaf5775,0x2bd5eaf57ae,0x2bd5eb9dcee,0x2bd5eb9eaf5,0x33af3af3b9d,0x33af3af57ab,
  0x33af3b9dceb,0x33af3b9dd5d,0x33af3b9eb9d,0x33af5773b9d,0x33af57757ab,0x33af57abceb,
  0x33af57abd5d,0x33af57ae7ab,0x33b9dcebceb,0x33b9dcebd5d,0x33b9dcee7ab,0x33b9dd5dceb,
  0x33b9dd5dd5d,0x33b9dd5eb9d,0x33b9eaf3b9d,0x33b9eaf57ab,0x33b9eb9dceb,0x33b9eb9dd5d,
  0x33b9eb9eb9d,0x2e773af3af5,0x2e773af5775,0x2e773af57ae,0x2e773b9dcee,0x2e773b9eaf5,
  0x2e775773af5,0x2e775775775,0x2e7757757ae,0x2e7757abcee,0x2e7757ae775,0x2e7757ae7ae,
  0x2e7abcebcee,0x2e7abcee775,0x2e7abcee7ae,0x2e7abd5dcee,0x2e7abd5eaf5,0x2e7ae773af5,
  0x2e7ae775775,0x2e7ae7757ae,0x2e7ae7abcee,0x2e7ae7ae775,0x2e7ae7ae7ae,0x35773af3b9d,
  0x35773af57ab,0x35773b9dceb,0x35773b9dd5d,0x35773b9eb9d,0x35775773b9d,0x357757757ab,
  0x357757abceb,0x357757abd5d,0x357757ae7ab,0x357abcebceb,0x357abcebd5d,0x357abcee7ab,
  0x357abd5dceb,0x357abd5dd5d,0x357abd5eb9d,0x357ae773b9d,0x357ae7757ab,0x357ae7abceb,
  0x357ae7abd5d,0x357ae7ae7ab]

theorem flowerSeven_exact : ExactFactors flowerSeven flowerSevenFactors 128 :=
  exact_of_check flowerSevenOrder (by decide +kernel)

theorem flowerSeven_minimum : MinimumFive flowerSeven :=
  five_of_check flowerSeven_exact
    [0x1eb9eb9eb9e,0x33af5773b9d,0x2e773af57ae,0x1eaf3af3af3,0x1dcebcebd5e]
    (by decide +kernel) (by decide +kernel)

end HomologicalSnark.NamedExamples
