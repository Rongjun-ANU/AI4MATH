import SnarkRank.Fibres
import SnarkRank.FactorEnumeration
import SnarkRank.FactorMasks
import SnarkRank.Coordinates
import SnarkRank.Word
/-! Table 1. Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Census
open HomologicalSnark Presentation Search Search.Packed
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

namespace FibreCheck
variable {m : Nat}

def pivotFrame (pivots : List Nat) (bs : List (V m)) : Frame m :=
  ⟨pivots.zipIdx.map (fun x => (x.1,2^x.2)), bs.zipIdx.map (fun x => (x.2,[x.1]))⟩

/-- Intersect the hole set with its translate by a. Its neighbour set
must be disjoint from the set of its pair sums. -/
def atHole (d w a : Nat) : Bool :=
  let n := w &&& shift d d a w
  n &&& conv d d n n == 0

def sparse (d : Nat) (holes : List Nat) : Bool :=
  holes.all (atHole d (scatter holes))

/-- In pivot coordinates each vector is zero, listed as a hole, or
a sum of three factors. The fibre argument needs only this coverage. -/
def covered (d : Nat) (holes xs : List Nat) : Bool :=
  scatter holes ||| 1 ||| triples d (scatter xs) == full d

def roundTrip (f : Frame m) (xs : List (V m)) : Bool :=
  xs.all fun x => unpack f (pack f x) == x

def imageCheck (fs : List (V m)) (rows : List (List (Fin m))) : Bool :=
  let vs := (fs.map (linearForms rows)).map BitVec.toNat
  !(triples rows.length (scatter vs)).testBit 0

variable {bs fs hs : List (V m)} {f : Frame m}

private theorem spanLength (bs : List (V m)) : (span bs).length = 2^bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [span, ih, Nat.pow_succ, Nat.mul_two]

private theorem minimal {α : Type} (xs : List α)
    (h : ∀ ys : List α, xs ⊆ ys → xs.length ≤ ys.length) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro hx
      have z := h xs (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | k
        · exact hx
        · exact k)
      simp at z
      omega
    · apply ih
      intro ys sub
      have z := h (x::ys) (List.cons_subset_cons x sub)
      simpa using z

private theorem spanND (h : FrameOK bs bs.length f) : (span bs).Nodup := by
  obtain ⟨vs,nd,len,eq⟩ := h.dimension
  apply minimal
  intro ys sub
  rw [spanLength, ← len]
  exact nd.length_le_of_subset (fun x hx => sub ((eq x).mp hx))

/-- Combine adjacent batches of the thinness check. -/
theorem allDrop {xs : List Nat} {p : Nat → Bool} {i k j : Nat}
    (h : ((xs.drop i).take k).all p) (t : (xs.drop j).all p) (e : i+k = j) :
    (xs.drop i).all p := by
  rw [← List.take_append_drop k (xs.drop i), List.all_append, List.drop_drop, e, h, t]
  rfl

private theorem thin_of_sparse (fr : FrameOK bs bs.length f)
    (sp : sparse bs.length (hs.map (pack f))) : thin hs := by
  let d := bs.length
  let w := scatter (hs.map (pack f))
  have bound (x : V m) : pack f x < 2^d := fr.bounded x
  simp only [sparse, List.all_eq_true, atHole, beq_iff_eq] at sp
  simp only [thin, List.all_eq_true, Bool.not_eq_true']
  intro a ha b hb c hc
  let n := w &&& shift d d (pack f a) w
  have member (x : V m) (hx : x ∈ neighbours hs a) : n.testBit (pack f x) = true := by
    obtain ⟨mx,my⟩ := List.mem_filter.mp hx
    unfold n w
    rw [Nat.testBit_and, shiftBit (Nat.le_refl _) (bound a) (bound x),
      ← pack_add, Bool.and_eq_true, scatterBit, scatterBit]
    exact ⟨List.mem_map_of_mem mx, List.mem_map_of_mem (List.contains_iff_mem.mp my)⟩
  apply Bool.eq_false_iff.mpr
  intro ht
  have mx := member (b ^^^ c) (List.contains_iff_mem.mp ht)
  have cv : (conv d d n n).testBit (pack f (b ^^^ c)) = true := by
    apply (convBit (Nat.le_refl d) (bound (b ^^^ c)) n n).mpr
    refine ⟨pack f b, bound b, member b hb, ?_⟩
    rw [pack_add, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    exact member c hc
  have z : n &&& conv d d n n = 0 := sp _ (List.mem_map_of_mem ha)
  have hz := congrArg (fun t : Nat => t.testBit (pack f (b ^^^ c))) z
  simp only [Nat.testBit_and, mx, cv] at hz
  simp at hz

private theorem saturation (fr : FrameOK bs bs.length f)
    (rt : roundTrip f (fs ++ hs))
    (cv : covered bs.length (hs.map (pack f)) (fs.map (pack f))) :
    ∀ x ∈ span bs, x = 0 ∨ x ∈ hs ∨
      ∃ a ∈ fs, ∃ b ∈ fs, x ^^^ a ^^^ b ∈ fs := by
  simp only [roundTrip, List.all_eq_true, beq_iff_eq] at rt
  let d := bs.length
  let xs := fs.map (pack f)
  let ys := hs.map (pack f)
  have e : scatter ys ||| 1 ||| triples d (scatter xs) = full d := beq_iff_eq.mp cv
  intro x hx
  have bd : pack f x < 2^d := fr.bounded x
  have sm : ∀ y ∈ xs, y < 2^d := by
    intro y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact fr.bounded _
  have hit : (scatter ys ||| 1 ||| triples d (scatter xs)).testBit (pack f x) = true := by
    rw [e, fullBit, decide_eq_true bd]
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, scatterBit,
    show (1 : Nat) = 2^0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq,
    triplesBit xs sm bd] at hit
  rcases hit with (h | h) | ⟨a,ha,b,hb,c,hc,h⟩
  · obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    right; left
    rw [← fr.left _ hx, ← he, rt y (List.mem_append.mpr (.inr hy))]
    exact hy
  · left
    rw [← fr.left _ hx, ← h]
    simp [unpack, (linearAct _).zero]
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
    have eq := congrArg (unpack f) h
    rw [unpack_add, unpack_add, rt u (List.mem_append.mpr (.inl hu)),
      rt v (List.mem_append.mpr (.inl hv)), rt w (List.mem_append.mpr (.inl hw)), fr.left _ hx] at eq
    refine .inr (.inr ⟨u,hu,v,hv,?_⟩)
    rw [← eq, show u ^^^ v ^^^ w ^^^ u ^^^ v = u ^^^ u ^^^ (v ^^^ v) ^^^ w by ac_rfl,
      BitVec.xor_self, BitVec.xor_self, BitVec.zero_xor, BitVec.zero_xor]
    exact hw

private theorem sumfree {rows : List (List (Fin m))} (ok : imageCheck fs rows) :
    let im := (fs.map (linearForms rows)).eraseDups
    im.all (fun a => im.all fun b => !im.contains (a ^^^ b)) = true := by
  let vs := fs.map (linearForms rows)
  let xs := vs.map BitVec.toNat
  have small : ∀ y ∈ xs, y < 2^rows.length := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    exact a.isLt
  simp only [imageCheck, Bool.not_eq_true'] at ok
  simp only [List.all_eq_true, List.mem_eraseDups, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem]
  intro a ha b hb hc
  have hit : (triples rows.length (scatter xs)).testBit 0 = true := by
    apply (triplesBit xs small (Nat.two_pow_pos _)).mpr
    refine ⟨a.toNat,List.mem_map_of_mem ha,b.toNat,List.mem_map_of_mem hb,
      (a ^^^ b).toNat,List.mem_map_of_mem hc,?_⟩
    rw [BitVec.toNat_xor, Nat.xor_self]
  rw [ok] at hit
  contradiction

/-- Convert the packed checks back into the original fibre certificate.
The pivot frame is used on the supplied basis, independently of the
specific linear forms witnessing the upper bound. -/
theorem checkCert {G : Presentation m} {rows : List (List (Fin m))}
    (ok : factorsOK G) (e : enumerateFactors G.stars = fs)
    (frame : checkFrame bs bs.length f)
    (cy : bs.all fun x => G.stars.all fun s => (0::s.pairs).contains (x &&& s.mask))
    (rt : roundTrip f (fs ++ hs))
    (sp : sparse bs.length (hs.map (pack f)))
    (cv : covered bs.length (hs.map (pack f)) (fs.map (pack f)))
    (im : imageCheck fs rows)
    (pos : 0 < rows.length) (big : 2^(rows.length-1)*4 < 2^bs.length) :
    cert G bs hs rows := by
  have fr := frameOK frame
  simp only [cert, e, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨ok, thin_of_sparse fr sp⟩, spanND fr⟩, ?_⟩, ?_⟩, sumfree im⟩, pos⟩, ?_⟩
  · simp only [List.all_eq_true, List.contains_iff_mem] at cy ⊢
    exact extendSpan (P := G.IsCycle) (by simp [IsCycle])
      (fun _ _ ha hb => xor_isCycle ha hb) cy
  · simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.contains_iff_mem, or_assoc]
    exact saturation fr rt cv
  · rw [spanLength]
    exact big

end FibreCheck
open FibreCheck

namespace J3
def basis : List (V 18) :=
  [166446,23085,99870,13851,219,365]
def holes : List (V 18) :=
  [218653,27702,211499,166645,122088,100211,179544,200070,
   221616]
def forms : List (List (Fin 18)) :=
  [[17, 7], [14], [16, 8], [13]]

private def f := pivotFrame [17,14,16,13,7,8] basis
private def fs := masksJ3.map (BitVec.ofNat 18)
private def hs := holes.map (pack f)
private theorem fr : checkFrame basis basis.length f := by decide +kernel
private theorem cyc : basis.all (fun x => J3.stars.all fun s => (0::s.pairs).contains (x &&& s.mask)) := by
  decide +kernel
private theorem rt : roundTrip f (fs ++ holes) := by decide +kernel
private theorem sp : sparse basis.length hs := by decide +kernel
private theorem cv : covered basis.length hs (fs.map (pack f)) := by decide +kernel
private theorem im : imageCheck fs forms := by decide +kernel

theorem certificate : cert J3 basis holes forms :=
  checkCert factorsOKJ3 enumJ3 fr cyc rt sp cv im (by decide) (by decide)

theorem rank : J3.HasRank 4 :=
  certified J3 basis holes forms certificate
end J3

namespace Lou1
def basis : List (V 33) :=
  [4301261825,561008177,1151339795,238046769,562451,364904535,2182103560,273969,
   189,178263,116273]
def holes : List (V 33) :=
  [238046769,1708709425,981467223,2116589655,7200591369,7361003631,7836587614,6099352112,
   884236375,981741158,2116297589,7029927433,6648806170,3712233292,561008268,364904682,
   5181593545,6181935834,6483365556,3547912930,6181642744,982301640,6483632261,8213786006,
   2741811110,2351740838,8005100528,6098696517,561668981,5552890471,981645312,4758073123,
   3333617484,8361522475,6870448184,6840541978,3097128731,5553146966,469161984,981898801,
   8361777946,3064860443,178410,5448579576,792901866,981645501,365571502,7029831890,
   1709064426,365336204,2116947596,7630935489,7201020114,3334360275,7666011875,7361435316,
   6870701748,6098634531,365020774,982078325,6483445816,6648088073,3547929710,2582208332,
   6001865264,884319846,469083750,981854295,1366126679,6483715593,7665971256,1708230062,
   238624174,884050154,4658388937,3333523863,8213595542,8004946928,7398301121,6001865357,
   365291754,884319963,7200941748,2351788439,238235735,7200780399,7665316685,7836220715,
   4231767097,479319,793202775,4850681716,4536108916,365383680,6181822243,365937939,
   7630951245,3712438570,229083,561197290,4850428408,1251715306,7200780498,6870498996,
   7836772485,4231767172,365383869,6648451282,7030687169,4060565911,6870749317,3712992388]
def forms : List (List (Fin 33)) :=
  [[32, 17], [29, 17], [30, 17], [27, 17, 16], [19], [28, 16], [31], [18, 16], [7]]

private def f := pivotFrame [32,29,30,27,19,28,31,18,7,17,16] basis
private def fs := masksLou1.map (BitVec.ofNat 33)
private def hs := holes.map (pack f)
private theorem fr : checkFrame basis basis.length f := by decide +kernel
private theorem cyc : basis.all (fun x => Lou1.stars.all fun s => (0::s.pairs).contains (x &&& s.mask)) := by
  decide +kernel
private theorem rt : roundTrip f (fs ++ holes) := by decide +kernel
private theorem sp0 : ((hs.drop 0).take 50).all (atHole basis.length (scatter hs)) := by
  decide +kernel
private theorem sp1 : ((hs.drop 50).take 50).all (atHole basis.length (scatter hs)) := by
  decide +kernel
private theorem sp2 : (hs.drop 100).all (atHole basis.length (scatter hs)) := by
  decide +kernel
private theorem sp : sparse basis.length hs := by
  have combined := allDrop sp0 (allDrop sp1 sp2 rfl) rfl
  rw [List.drop_zero] at combined
  exact combined
private theorem cv : covered basis.length hs (fs.map (pack f)) := by decide +kernel
private theorem im : imageCheck fs forms := by decide +kernel

theorem certificate : cert Lou1 basis holes forms :=
  checkCert factorsOKLou1 enumLou1 fr cyc rt sp cv im (by decide) (by decide)

theorem rank : Lou1.HasRank 9 :=
  certified Lou1 basis holes forms certificate
end Lou1

namespace Lou2
def basis : List (V 33) :=
  [4301261934,561008177,1151339795,238046769,562451,364904535,2182103655,273969,
   189,178263,116273]
def holes : List (V 33) :=
  [364904535,7200591369,7361003631,3547912752,884236375,981741158,2116859494,8361616205,
   981467370,2116589802,6483365556,6099352290,982301640,6871104496,6098696490,4850347803,
   981645312,6870448184,1709064279,365336113,469161984,3712391028,178410,2116203950,
   982134190,7029831890,4060264952,6098950054,5553147012,981898892,7201020114,7361435316,
   6870701748,365020774,365515637,7630587179,884319846,469083750,884814709,1366126679,
   6483715593,884050154,2351521737,884319963,4658655639,7200941748,8005710034,561197143,
   7200780399,479319,1708594037,1709147750,365383680,365937939,3712438597,3712992342,
   229083,6001209751,238235882,1251715306,884712878,7200780498,8214259922,6870498996,
   4231213560,3097209336,5448880535,6648451282,6870749317,6871303574]
def forms : List (List (Fin 33)) :=
  [[32, 17], [29, 17], [30], [27, 16], [19, 17, 16], [28], [31, 16], [18], [7, 16]]

private def f := pivotFrame [32,29,30,27,19,28,31,18,7,17,16] basis
private def fs := masksLou2.map (BitVec.ofNat 33)
private def hs := holes.map (pack f)
private theorem fr : checkFrame basis basis.length f := by decide +kernel
private theorem cyc : basis.all (fun x => Lou2.stars.all fun s => (0::s.pairs).contains (x &&& s.mask)) := by
  decide +kernel
private theorem rt : roundTrip f (fs ++ holes) := by decide +kernel
private theorem sp0 : ((hs.drop 0).take 50).all (atHole basis.length (scatter hs)) := by
  decide +kernel
private theorem sp1 : (hs.drop 50).all (atHole basis.length (scatter hs)) := by
  decide +kernel
private theorem sp : sparse basis.length hs := by
  have combined := allDrop sp0 sp1 rfl
  rw [List.drop_zero] at combined
  exact combined
private theorem cv : covered basis.length hs (fs.map (pack f)) := by decide +kernel
private theorem im : imageCheck fs forms := by decide +kernel

theorem certificate : cert Lou2 basis holes forms :=
  checkCert factorsOKLou2 enumLou2 fr cyc rt sp cv im (by decide) (by decide)

theorem rank : Lou2.HasRank 9 :=
  certified Lou2 basis holes forms certificate
end Lou2

namespace G3
def basis : List (V 36) :=
  [34368129118,4905394176,1197606,2321702912,1270885449,364915735,430,9198118024,
   566822,17217627138,310295,89161]
def holes : List (V 36) :=
  [4906296870,39274425976,36690734712,1578255992,8321499230,37932248614,2322605960,2678214073,
   1577058800,3563217392,37932248968,13252061343,8150092399,6348785272,3563767416,8322066040,
   3564666974,8323260510,1578820080,3563767766,46798653113,46094010087,10461163337,24588209715,
   64472901844,30105675436,27612310245,28884225181,30104772900,26408535810,28662834946,62152396546,
   33655095674,54180628077,57670289309,20467714533,30106222730,64474351828,28662482604,27611663077,
   28885691549,30105323266,32347039490,62151765762,36691022447,1271173214,8149831774,1577368649,
   8321809481,1271173616,3248943600,1578564545,8321809895,46798396552,46798396710,6169563230,
   3250327646,1579048009,8322292335,1272869360,42501685128,3250328048,1577851841,8322292673,
   44813933704,53832249829,28662226077,65651800202,32712873644,56483534445,53832734317,28662725307,
   66716587203,28885014188,364998750,5127737438,37030551078,1577147415,1578310193,8321588247,
   8322751025,39273575865,364999152,5127737840,2678264304,7444984304,1577147833,1578310559,
   366710878,5129236574,8322153009,8323316759,43566880441,43568042143,49573123769,54180682276,
   58939013668,54180682634,28662536933,27611748012,29656594092,60776117013,28663471469,60991183140,
   4905730142,8321884160,385520,1550294,2322039280,7214588400,8321884590,50483028161,
   50483028335,43772141873,49912602929,2031710,7216234590,1579089920,6350004224,8322369062,
   1577928584,1579090350,44813975745,50484674753,43773788319,43773788465,52764729419,51925868565,
   58938744853,52764729829,64473237642,28662268116,32346857684,27784619692,64473237796,28662268282,
   27783455012,52766376011,59712143435,51927515157,51927515579,26409369812,28663701716,27783939756,
   27785101450,33655965356,60776337154,66715471618]
def forms : List (List (Fin 36)) :=
  [[35, 18], [32], [20, 18, 16], [31, 18, 16], [30], [28], [8, 16], [33, 16], [19, 16], [34, 16]]

private def f := pivotFrame [35,32,20,31,30,28,8,33,19,34,18,16] basis
private def fs := masksG3.map (BitVec.ofNat 36)
private def hs := holes.map (pack f)
private theorem fr : checkFrame basis basis.length f := by decide +kernel
private theorem cyc : basis.all (fun x => G3.stars.all fun s => (0::s.pairs).contains (x &&& s.mask)) := by
  decide +kernel
private theorem rt : roundTrip f (fs ++ holes) := by decide +kernel
private theorem sp0 : ((hs.drop 0).take 50).all (atHole basis.length (scatter hs)) := by
  decide +kernel
private theorem sp1 : ((hs.drop 50).take 50).all (atHole basis.length (scatter hs)) := by
  decide +kernel
private theorem sp2 : (hs.drop 100).all (atHole basis.length (scatter hs)) := by
  decide +kernel
private theorem sp : sparse basis.length hs := by
  have combined := allDrop sp0 (allDrop sp1 sp2 rfl) rfl
  rw [List.drop_zero] at combined
  exact combined
private theorem cv : covered basis.length hs (fs.map (pack f)) := by decide +kernel
private theorem im : imageCheck fs forms := by decide +kernel

theorem certificate : cert G3 basis holes forms :=
  checkCert factorsOKG3 enumG3 fr cyc rt sp cv im (by decide) (by decide)

theorem rank : G3.HasRank 10 :=
  certified G3 basis holes forms certificate
end G3

namespace TG3
def basis : List (V 36) :=
  [34368129118,4905394176,1197606,2321702912,1270885449,364915735,430,17217627350,
   566822,9198117980,310295,89161]
def holes : List (V 36) :=
  [39274425976,36690734712,1577058398,1578255992,37932248614,3563217392,8321499632,37932248968,
   51585756296,56482745480,51586951854,56483646126,53831945352,58732850312,53832845998,58734045870,
   57670641383,56697562809,54180980409,51585756454,56482745638,51586951936,56483646208,53831945510,
   58732850470,53832846080,58734045952,56697562903,54180980503,6348785272,3563767416,8322066040,
   3564666974,3563767766,51586304686,56483310254,51587501192,56484211848,53832510126,58733398702,
   53833411720,58734595208,57670289127,54180628153,51586304768,56483310336,51587501350,56484212006,
   53832510208,58733398784,53833411878,58734595366,43566246914,47255276546,43567442468,47256177188,
   45879544834,49572490242,45880445476,49573685796,48510281325,46799005293,43566247340,47255276972,
   43567442826,47256177546,45879545260,49572490668,45880445834,49573686154,48510281667,46799005635,
   46094362525,64472901844,30105675436,64473804530,64473804636,28662834946,30461283635,62152396546,
   65983753986,33655095674,64205369090,43566795300,47255841316,43567991810,47256742914,45880109604,
   49573038628,45881011202,49574235138,46798653037,43566795658,47255841674,43567992236,47256743340,
   45880109962,49573038986,45881011628,49574235564,46094010269,64474351828,28662482604,30105323266,
   33349471051,62151765762,1271173214,1577368649,1578564207,8321809481,1271173616,6168179184,
   3248943600,8149832176,1577369063,1578564545,24587318486,53833152279,20772747569,3250327646,
   1577851503,1579048009,1272869360,6169563632,3250328048,8151527920,1577851841,1579048423,
   8322292673,56698354824,23492040863,17576121720,46987145701,30105066653,28662226077,32712873644,
   30105066803,30462490370,28885432066,32712873730,44813933660,30105565883,30106467485,28662725307,
   28885014188,30106467635,30462072578,28885014274,364998750,5127737438,2678263902,7444983902,
   1577147415,1578310193,8321588247,8322751025,364999152,5127737840,8321588665,8322751391,
   366710878,5129236574,2679763038,7446696030,8322153009,8323316759,8322153375,8323317177,
   58939013872,53097500831,48510368292,43567495107,10461844436,10641045989,30105762533,30105762635,
   27612362498,33350170370,16131945082,16447674443,30105377509,28662536933,27611748012,29656594092,
   30105377611,30106312045,28663471469,27611748098,29656594178,33349555970,2322038878,37029913623,
   8321884160,385520,4905730544,1550294,8149913017,42502423489,51925868737,58938745025,
   52764729649,51925868911,58938745199,2031710,35623101039,2679048815,1577928230,1579089920,
   6350004224,39480804793,8322369416,52766376095,59712143519,51927515329,52766376241,59712143665,
   50483027989,43772141643,49912602699,43772142053,49912603109,64473237642,28662268116,32346857684,
   27784619692,64473237796,64474173186,28662268282,27783455012,44813975573,50484674581,43773788235,
   44813975995,50484675003,26409369812,28663701716,27783939756,27785101450,33655965356,60776337154,
   64473739010,66715471618]
def forms : List (List (Fin 36)) :=
  [[35], [32, 16], [20], [31, 16], [30, 18], [28, 16], [8], [34], [19], [33]]

private def f := pivotFrame [35,32,20,31,30,28,8,34,19,33,18,16] basis
private def fs := masksTG3.map (BitVec.ofNat 36)
private def hs := holes.map (pack f)
private theorem fr : checkFrame basis basis.length f := by decide +kernel
private theorem cyc : basis.all (fun x => TG3.stars.all fun s => (0::s.pairs).contains (x &&& s.mask)) := by
  decide +kernel
private theorem rt : roundTrip f (fs ++ holes) := by decide +kernel
private theorem sp0 : ((hs.drop 0).take 50).all (atHole basis.length (scatter hs)) := by
  decide +kernel
private theorem sp1 : ((hs.drop 50).take 50).all (atHole basis.length (scatter hs)) := by
  decide +kernel
private theorem sp2 : ((hs.drop 100).take 50).all (atHole basis.length (scatter hs)) := by
  decide +kernel
private theorem sp3 : ((hs.drop 150).take 50).all (atHole basis.length (scatter hs)) := by
  decide +kernel
private theorem sp4 : (hs.drop 200).all (atHole basis.length (scatter hs)) := by
  decide +kernel
private theorem sp : sparse basis.length hs := by
  have combined := allDrop sp0 (allDrop sp1 (allDrop sp2 (allDrop sp3 sp4 rfl) rfl) rfl) rfl
  rw [List.drop_zero] at combined
  exact combined
private theorem cv : covered basis.length hs (fs.map (pack f)) := by decide +kernel
private theorem im : imageCheck fs forms := by decide +kernel

theorem certificate : cert TG3 basis holes forms :=
  checkCert factorsOKTG3 enumTG3 fr cyc rt sp cv im (by decide) (by decide)

theorem rank : TG3.HasRank 10 :=
  certified TG3 basis holes forms certificate
end TG3

end SnarkRank.Census
