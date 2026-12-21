import HomologicalSnark.FlowerTransfer
import Batteries.Tactic.OpenPrivate

/-! Exact matrix counts in Step 4 of the Flower proof. Every row in the
transfer certificate has a word. Conversely every word reaches a row.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerTransfer
open private represented represented_all checkedAt checkRow mem_letters letters same_sound successor
  from HomologicalSnark.FlowerTransfer

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option Elab.async false

private theorem advance {i : Nat} (hi : i < rowCount) (u : Letter) :
    successor i u < rowCount ∧ after (represented i) u = represented (successor i u) := by
  have rowOK := checkedAt i hi
  simp only [checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at rowOK
  obtain ⟨bound,valid⟩ := rowOK.2 u (mem_letters u)
  exact ⟨bound,same_sound valid⟩

/-- Each number records four times a predecessor plus the letter. -/
private def parents0 := #[0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
private def parents1 := #[31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62]
private def parents2 := #[63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,90,91,93,95,97,98]
private def parents3 := #[101,102,103,106,107,110,111,114,115,117,118,121,123,125,127,129,135,138,141,145,146,148,149,150,151,152,153,154,155,156,157,158]
private def parents4 := #[159,160,161,162,163,166,167,169,170,171,174,175,178,179,181,182,183,185,186,187,189,190,191,193,194,195,198,199,202,203,205,206]
private def parents5 := #[207,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,229,230,231,233,234,235,237,238,239,241,242,243]
private def parents6 := #[245,247,249,251,253,254,255,257,259,261,263,265,266,267,269,271,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288]
private def parents7 := #[289,290,291,293,294,295,297,298,299,301,302,303,305,306,307,309,310,313,314,315,317,318,319,321,322,325,326,329,330,333,334,337]
private def parents8 := #[338,339,340,341,342,343,344,346,347,349,386,387,391,394,405,417,423,425,427,430,449,450,468,469,470,471,474,475,477,479,482,485]
private def parents9 := #[486,487,490,491,494,495,498,499,502,507,509,513,519,522,525,529,541,542,543,546,551,553,554,555,565,566,567,570,573,577,578,583]
private def parents10 := #[593,595,597,598,599,601,613,617,621,645,653,654,655,656,657,658,659,662,663,665,667,669,673,675,678,679,683,686,687,689,690,693]
private def parents11 := #[697,699,701,707,710,713,718,722,725,729,730,733,734,735,738,739,742,751,766,777,778,779,785,789,790,791,795,801,802,803,806,810]
private def parents12 := #[838,841,842,843,844,845,846,847,850,851,853,857,858,861,862,866,867,870,871,874,877,878,881,883,885,887,889,895,905,906,911,913]
private def parents13 := #[915,917,921,922,923,927,930,931,939,954,959,963,981,982,983,987,1005,1006,1007,1017,1018,1019,1021,1026,1029,1030,1031,1032,1033,1034,1035,1036]
private def parents14 := #[1038,1039,1041,1112,1113,1114,1115,1118,1119,1121,1150,1151,1155,1158,1169,1181,1185,1201,1217,1218,1219,1222,1227,1229,1230,1231,1233,1234,1235,1237,1241,1243]
private def parents15 := #[1249,1257,1258,1281,1282,1283,1293,1294,1299,1317,1318,1319,1326,1329,1331,1332,1333,1334,1335,1338,1339,1341,1370,1374,1393,1399,1401,1403,1406,1422,1453,1454]
private def parents16 := #[1455,1463,1465,1466,1485,1486,1487,1490,1497,1498,1499,1505,1506,1507,1511,1513,1514,1515,1522,1525,1526,1537,1538,1539,1541,1550,1551,1552,1553,1554,1555,1558]
private def parents17 := #[1559,1561,1591,1595,1605,1619,1623,1626,1645,1646,1673,1674,1675,1678,1693,1695,1713,1717,1718,1719,1726,1727,1729,1730,1731,1739,1745,1746,1747,1751,1753,1754]
private def parents18 := #[1755,1757,1758,1759,1769,1770,1771,1885,1889,1891,1897,1905,1906,1910,1919,1923,1930,1934,1935,1954,1955,1958,1959,1970,1971,2053,2055,2061,2063,2075,2077,2078]
private def parents19 := #[2082,2083,2086,2117,2118,2123,2125,2137,2139,2145,2147,2229,2230,2237,2238,2241,2242,2261,2262,2270,2277,2279,2281,2294,2295,2298,2299,2313,2315,2334,2343,2347]
private def parents20 := #[2354,2362,2363,2370,2371,2379,2385,2386,2390,2397,2399,2409,2410,2419,2421,2423,2431,2439,2441,2445,2457,2459,2461,2470,2471,2481,2483,2490,2494,2495,2501,2509]
private def parents21 := #[2510,2518,2521,2522,2529,2534,2541,2554,2555,2562,2563,2569,2570,2573,2575,2581,2583,2585,2593,2594,2597,2610,2614,2615,2621,2622,2629,2631,2637,2639,2642,2643]
private def parents22 := #[2649,2650,2654,2667,2670,2671,2679,2681,2683,2689,2691,2698,2699,2709,2710,2713,2714,2721,2722,2725,2727,2733,2741,2753,2754,2757,2759,2765,2767,2769,2770,2774]
private def parents23 := #[2775,2781,2782,2790,2797,2798,2802,2803,2810,2818,2819,2825,2826,2830,2831,2833,2835,2841,2843,2846,2847,2859,2867,2873,2875,2878,2879,2885,2893,2903,2906,2914]
private def parents24 := #[2918,2919,2931,2934,2935,2941,2943,2949,2958,2959,2966,2977,2987,2993,2995,3001,3002,3005,3017,3018,3022,3030,3031,3033,3035,3055,3058,3070,3071,3082,3083,3093]
private def parents25 := #[3103,3105,3115,3121,3123,3133,3142,3150,3153,3161,3170,3181,3193,3198,3218,3223,3231]

private def incoming : Array (Array Nat) := #[parents0,parents1,parents2,parents3,parents4,parents5,parents6,parents7,parents8,parents9,parents10,parents11,parents12,parents13,parents14,parents15,parents16,parents17,parents18,parents19,parents20,parents21,parents22,parents23,parents24,parents25]

private def stepBack (i : Nat) : Nat × Letter :=
  let p := ((incoming[i/32]?).getD #[])[i%32]?.getD 0
  (p/4, BitVec.ofNat 2 p)

private def goodParent (j : Nat) := j == 0 ||
  (decide ((stepBack j).1 < j) && successor (stepBack j).1 (stepBack j).2 == j)

private def rangeOK (i : Nat) := ((List.range (min 32 (rowCount-32*i))).all fun k =>
  goodParent (32*i+k)) = true

private theorem ok0 : rangeOK 0 := by unfold rangeOK; decide +kernel
private theorem ok1 : rangeOK 1 := by unfold rangeOK; decide +kernel
private theorem ok2 : rangeOK 2 := by unfold rangeOK; decide +kernel
private theorem ok3 : rangeOK 3 := by unfold rangeOK; decide +kernel
private theorem ok4 : rangeOK 4 := by unfold rangeOK; decide +kernel
private theorem ok5 : rangeOK 5 := by unfold rangeOK; decide +kernel
private theorem ok6 : rangeOK 6 := by unfold rangeOK; decide +kernel
private theorem ok7 : rangeOK 7 := by unfold rangeOK; decide +kernel
private theorem ok8 : rangeOK 8 := by unfold rangeOK; decide +kernel
private theorem ok9 : rangeOK 9 := by unfold rangeOK; decide +kernel
private theorem ok10 : rangeOK 10 := by unfold rangeOK; decide +kernel
private theorem ok11 : rangeOK 11 := by unfold rangeOK; decide +kernel
private theorem ok12 : rangeOK 12 := by unfold rangeOK; decide +kernel
private theorem ok13 : rangeOK 13 := by unfold rangeOK; decide +kernel
private theorem ok14 : rangeOK 14 := by unfold rangeOK; decide +kernel
private theorem ok15 : rangeOK 15 := by unfold rangeOK; decide +kernel
private theorem ok16 : rangeOK 16 := by unfold rangeOK; decide +kernel
private theorem ok17 : rangeOK 17 := by unfold rangeOK; decide +kernel
private theorem ok18 : rangeOK 18 := by unfold rangeOK; decide +kernel
private theorem ok19 : rangeOK 19 := by unfold rangeOK; decide +kernel
private theorem ok20 : rangeOK 20 := by unfold rangeOK; decide +kernel
private theorem ok21 : rangeOK 21 := by unfold rangeOK; decide +kernel
private theorem ok22 : rangeOK 22 := by unfold rangeOK; decide +kernel
private theorem ok23 : rangeOK 23 := by unfold rangeOK; decide +kernel
private theorem ok24 : rangeOK 24 := by unfold rangeOK; decide +kernel
private theorem ok25 : rangeOK 25 := by unfold rangeOK; decide +kernel

private theorem parents_ok (i : Nat) (hi : i < rowCount) : goodParent i = true := by
  have block (j : Nat) (hj : j < 26) : rangeOK j := by
    match j with
    | 0 => exact ok0
    | 1 => exact ok1
    | 2 => exact ok2
    | 3 => exact ok3
    | 4 => exact ok4
    | 5 => exact ok5
    | 6 => exact ok6
    | 7 => exact ok7
    | 8 => exact ok8
    | 9 => exact ok9
    | 10 => exact ok10
    | 11 => exact ok11
    | 12 => exact ok12
    | 13 => exact ok13
    | 14 => exact ok14
    | 15 => exact ok15
    | 16 => exact ok16
    | 17 => exact ok17
    | 18 => exact ok18
    | 19 => exact ok19
    | 20 => exact ok20
    | 21 => exact ok21
    | 22 => exact ok22
    | 23 => exact ok23
    | 24 => exact ok24
    | 25 => exact ok25
    | l + 26 => omega
  unfold rowCount at hi
  have off : i%32 < min 32 (rowCount - 32*(i/32)) := by unfold rowCount; omega
  have h := List.all_eq_true.mp (block (i/32) (by omega)) (i%32) (List.mem_range.mpr off)
  simpa only [show 32*(i/32)+i%32 = i by omega] using h

private theorem reaches (i : Nat) (hi : i < rowCount) :
    ∃ w, productState w = represented i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have h := parents_ok i hi
    unfold goodParent at h
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases h with rfl | ⟨lt,h⟩
    · exact ⟨[],same_sound (by decide +kernel)⟩
    obtain ⟨w,hw⟩ := ih _ lt (Nat.lt_trans lt hi)
    exact ⟨w ++ [(stepBack i).2],by rw [product_append_one,hw,
      (advance (Nat.lt_trans lt hi) _).2,h]⟩

private def observation (i : Nat) : Matrix × Bool :=
  ((represented i).matrix, (represented i).nonzero)

/-- Distinct values suffice. No injectivity property of the hash is assumed. -/
private def digest (p : Matrix × Bool) : Nat :=
  p.1.foldl (fun acc x => (acc * 1000003 + x.toNat) % 2147483647) p.2.toNat

private theorem distinct {xs : List (Matrix × Bool)}
    (h : (xs.map digest).Nodup) : xs.Nodup :=
  (List.pairwise_map.mp h).imp fun ne eq => ne (congrArg digest eq)

private def tagged (b : Bool) :=
  ((List.range rowCount).filter fun i =>
    (represented i).phase == 5 && (represented i).nonzero == b).map observation

private theorem tag_spec (b : Bool) (p : Matrix × Bool) :
    p ∈ tagged b ↔ ∃ w : List Letter, 5 ≤ w.length ∧ w.length % 2 = 1 ∧
      w.any (· != 0) = b ∧ p = (run w,b) := by
  simp only [tagged,List.mem_map,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨i,⟨hi,five,nz⟩,rfl⟩
    obtain ⟨w,hw⟩ := reaches i hi
    rw [← hw] at five nz
    change phase w.length = 5 at five
    change w.any (· != 0) = b at nz
    have len : 5 ≤ w.length ∧ w.length % 2 = 1 := by unfold phase at five; split at five <;> omega
    exact ⟨w,len.1,len.2,nz,by rw [observation,← hw]; simp only [productState,nz]⟩
  · rintro ⟨w,large,odd,nz,rfl⟩
    obtain ⟨i,hi,hw⟩ := represented_all w
    have five : phase w.length = 5 := by unfold phase; split <;> omega
    exact ⟨i,⟨hi,by rw [← hw]; exact five,by rw [← hw]; exact nz⟩,
      by rw [observation,← hw]; simp only [productState,nz]⟩

/-- The flag distinguishes words with a nonzero letter from the zero word. -/
def MatrixCount (b : Bool) (n : Nat) : Prop :=
  ∃ xs : List (Matrix × Bool), xs.Nodup ∧ xs.length = n ∧
    ∀ p, p ∈ xs ↔ ∃ w : List Letter, 5 ≤ w.length ∧ w.length % 2 = 1 ∧
      w.any (· != 0) = b ∧ p = (run w,b)

private def keys : List Nat :=
  [710374213,126618670,213166557,1681839934,1976144815,280267227,1825131418,1806867133,
  445780317,1318167351,728054984,130140311,755229101,762292677,2025199227,887612143,
  1353879489,96512587,1381500139,296794242,825198322,912996661,1119676196,430959159,
  306224908,451259362,786021235,262902064,1150692887,294862145,172007182,539995378,
  78641081,126805050,1253893922,1049093675,651803509,1240709582,1398693266,1832314353,
  54738444,1264475540,1376806596,1173274845,1679574877,690827006,879708902,1213408443,
  1330444239,522395060,1078312448,1759836716,1126884898,1837318607,32868847,1206199741,
  426828349,1670180558,148108695,454448999,1735919372,1364327556,1861238838,297729061,
  1769639948,74320456,418370793,1586814067,1047848089,300525177,888322437,1879676056,
  1550280992,2022016443,1376088760,2063038355,1397914605,1963281804,1581707698,974786904,
  1618111669,1341482425,870788757,1790529500,840577369,504684678,2097491339,1876317314,
  2030564532,1207272890,512143435,1211978727,1912304170,1387186811,612826172,1021522942,
  1742107779,946914986,749014087,1119809478,2036465392,1474015482,1440387758,1621855734,
  1450507506,979645080,1349067207,1346999144,115520782,1344115129,987907816,501349225,
  542607794,281064106,1970482315,1242698601,1018570447,244227723,1742384445,451903230,
  391517361,1728664408,1735183934,963573182,795516087,280715600,194345991,205593318,
  1695797531,1766605517,2030807557,1000964903,30562847,1523771104,97671710,915275626,
  1540687410,1109161446,1632255119,1455722597,1069013410,1702401595,1041112939,1210853814,
  1340519138,1102245106,1272470631,1727656890,1461025540,1843838077,1603444521,1445285639,
  359615134,1104417990,1808425663,1122450922,2043905886,1489146443,773935760,471663886,
  536656101,97409498,848728491,899735728,731232558,905289534,1968407226,1297486343,
  1777282670,945252345,779541877,93395486,5885688,1269383155,52788582,184195255,
  1213832496,1147921613,2017057487,400373352,1971496470,452408094,199745292,2036472169,
  63773920,771773910,144858225,1452251408,1609004808,676525725,1895933730,1755781269,
  1340417467,1883528228,1666536956,1492674454,1905736962,2087586377,2012050783,1236067874,
  1414183978,8750522,408992093,1214857672,1761050327,2123111853,1366000668,1648576028,
  97271013,941316987,1660020139,1544871315,1187255525,87581005,1869393469,432604150,
  202474651,2055417227,1235861404,1830007066,284694406,468607594,1637137189,695143605,
  1132221825,847590384,512922461,1741983913,1418412481,1082413675,117086392,1210467803,
  1215970120,1949948624,2124274526,97408975,914650336,93382158,1466541253,10640499,
  540428711,656612786,616991945,1702450629,1669555268,1249604370,990388596,1358456728,
  1939996772,514383477,1875953769,53387101,1015681624,1530792237,1988902318,31784741,
  1209139748,201183188,1525810604,81287291,586112765,489485167,2097228604,1243990064,
  464508693,1043163313,1865112280,627095098,798341421,1607899776,699891941,72994551,
  16868978,1136119660,428622699,1807684157,213403872,2056226019,1101619816,2039544977,
  2043494228,990930905,1889998995,2019625242,1274356860,1410453874,1253888786,1332680429,
  1205980913,1466898155,1792116611,2097490817,686148377,1025346655,1500210203,305692074,
  1538572384,426376185,1726714292,560585720,999539834,1237536361,1186509314,2000807810,
  581384416,513335909,1486460988,1069010797,1023498323,1740575294,1566057812,1826931788,
  1199474717,1226956406,1932221143,1675008639]

private def later : List Nat :=
  [583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,
  598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,
  613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,
  628,629,630,631,632,633,634,635,636,679,680,681,682,683,684,
  685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,
  700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,
  715,716,717,718,719,720,763,764,765,766,767,768,769,770,771,
  772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,
  787,788,789,790,791,792,811,812,813,814,815,816]

private def chosen (b : Bool) :=
  (List.range rowCount).filter fun i =>
    (represented i).phase == 5 && (represented i).nonzero == b

private theorem selected : chosen true = List.range' 259 184 ++ later := by decide +kernel
private theorem single : chosen false = [258] := by decide +kernel
private theorem first_keys :
    ((List.range' 259 184).map observation).map digest = keys.take 184 :=
  beq_iff_eq.mp (by decide +kernel)

private theorem more_keys :
    (later.map observation).map digest = keys.drop 184 :=
  beq_iff_eq.mp (by decide +kernel)

private theorem keys_nodup : keys.Nodup := by decide +kernel

theorem fixed_point_counts : MatrixCount true 316 ∧ MatrixCount false 1 := by
  have e : (tagged true).map digest = keys := by
    change ((chosen true).map observation).map digest = keys
    rw [selected,List.map_append,List.map_append,first_keys,more_keys,List.take_append_drop]
  have nd := keys_nodup
  rw [← e] at nd
  have len := congrArg List.length e
  rw [List.length_map,show keys.length = 316 by decide +kernel] at len
  have one : tagged false = [observation 258] := by
    change (chosen false).map observation = _
    rw [single]; rfl
  exact ⟨⟨tagged true,distinct nd,len,tag_spec _⟩,
         ⟨tagged false,by simp [one], by simp [one],tag_spec _⟩⟩

private def front : Nat → List Nat
  | 0 => [0]
  | n+1 => ((front n).flatMap fun i => letters.map (successor i)).eraseDups

private theorem front_spec {i n : Nat} (h : i ∈ front n) :
    i < rowCount ∧ ∃ w : List Letter, w.length = n ∧ productState w = represented i := by
  induction n generalizing i with
  | zero =>
    have e : i = 0 := List.mem_singleton.mp h
    subst i
    exact ⟨by decide,[],rfl,same_sound (by decide +kernel)⟩
  | succ n ih =>
    rw [front,List.mem_eraseDups,List.mem_flatMap] at h
    obtain ⟨j,hj,hm⟩ := h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
    obtain ⟨lt,w,len,hw⟩ := ih hj
    exact ⟨(advance lt u).1,w ++ [u],by simp [len],
      by rw [product_append_one,hw,(advance lt u).2]⟩

private theorem in_front (w : List Letter) : ∃ i ∈ front w.length, productState w = represented i := by
  induction w using snocInduction with
  | nil => exact ⟨0,List.mem_singleton_self _,same_sound (by decide +kernel)⟩
  | snoc w u ih =>
    obtain ⟨i,hi,hw⟩ := ih
    refine ⟨successor i u,?_,by rw [product_append_one,hw,(advance (front_spec hi).1 u).2]⟩
    rw [List.length_append,List.length_singleton,front,List.mem_eraseDups]
    exact List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨u,mem_letters u,rfl⟩⟩

private theorem front_five : front 5 = List.range' 258 185 := by decide +kernel

theorem length_five_count :
    ∃ xs : List (Matrix × Bool), xs.Nodup ∧ xs.length = 185 ∧
      ∀ p, p ∈ xs ↔ ∃ w : List Letter, w.length = 5 ∧ p = (run w,w.any (· != 0)) := by
  have table : (((front 5).map observation).map digest) = 604131238 :: keys.take 184 := by
    rw [front_five]
    exact beq_iff_eq.mp (by decide +kernel)
  have nd : (604131238 :: keys.take 184).Nodup := by decide +kernel
  rw [← table] at nd
  refine ⟨(front 5).map observation,distinct nd,by rw [List.length_map,front_five]; decide +kernel,?_⟩
  intro p
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,w,len,hw⟩ := front_spec hi
    exact ⟨w,len,by rw [observation,← hw]; rfl⟩
  · rintro ⟨w,len,rfl⟩
    obtain ⟨i,hi,hw⟩ := in_front w
    rw [len] at hi
    exact List.mem_map.mpr ⟨i,hi,by rw [observation,← hw]; rfl⟩

theorem short_trace : trace (run [0,1,1]) = false := by decide +kernel

end HomologicalSnark.FlowerTransfer
