-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Subdivision
namespace FiveCDC.P
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

-- A direction bit of 1 means from the smaller to the larger endpoint.
def arrow (x : Index) (i : Col) : M :=
  pick (match i.val with
    | 0 => 0x90104622084028805100a2208448088211052240420888211042a5044108821128a2404218882100a22084610882112020044118805100a20144414890152820044480801100220044208801100220544480801144a2014548480110022
    | 1 => 0x10904105424824820b44108421084210802100424104010812100420084230802100424105250b0490842008401082a120824804900904124021084210842124120484820920168824804900945124020c848209201240210849809201
    | 2 => 0x288a40140129005200a00948820485004830106020c05904a40148028a25200a4010a429005004a40148420c0520081010a228025220b20940120404080a00906020c04180812102020404184810102020404988a009609204041808101
    | 3 => 0x182420882410c120904120841108220988120841104820144028805104821044304841104820904120841104820144304848804141824244048809100828105020a04140988028805100a208282440609041412201050488041408280288
    | _ => 0x4205210c90021014240840a42021004206480309082232405210609192029080840108082204200840108082239440808a42192004040808309148414242440c90020204046480a420c1232405210101020204042440101091004047450) (x.2.val + if x.1 then 25 else 0)

def span (m : M) := ((List.range 15).filter (fun i => m.getLsbD i)).length
def goes (x : Index) (i : Col) (u : V) (j : Port) :=
  let e := star u j
  bits (val x i) e && (bits (arrow x i) e == decide ((ends e).1 = u))

def directed (x : Index) (i : Col) : Prop :=
  arrow x i &&& val x i = arrow x i ∧
  ∀ u : V, (goes x i u 0).toNat + (goes x i u 1).toNat + (goes x i u 2).toNat =
    (bits (val x i) (star u 0) || bits (val x i) (star u 1) || bits (val x i) (star u 2)).toNat
instance (x : Index) (i : Col) : Decidable (directed x i) := by unfold directed; infer_instance

-- There are two choices of direction for a circuit. Coherent orientation
-- requires exactly one traversal in each direction at every shared edge.
def oriented (x : Index) (r : Fin 32) (i : Col) :=
  if r.val.testBit i.val then val x i ^^^ arrow x i else arrow x i
def union5 (f : Col → M) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4
def Orientable (x : Index) :=
  ∃ r : Fin 32, union5 (oriented x r) = 32767 ∧
    union5 (fun i => val x i ^^^ oriented x r i) = 32767
instance (x : Index) : Decidable (Orientable x) := by unfold Orientable; infer_instance

def pent (b : Bool) (i : Fin 6) : M :=
  pick (if b then 0x2560403558068660b141146 else 0x260c41834e8080b8d0290f0) i.val
def pentagon (b : Bool) (m : M) := ∃ i, pent b i = m
instance (b : Bool) (m : M) : Decidable (pentagon b m) := by unfold pentagon; infer_instance
def faceList (x : Index) := [val x 0,val x 1,val x 2,val x 3,val x 4]
def multiplicity (x : Index) (n : ℕ) := ((faceList x).filter fun m => span m == n).length
def signature (x : Index) :=
  (multiplicity x 5, multiplicity x 6, multiplicity x 8, multiplicity x 9)
def through (m : M) (u : V) :=
  bits m (star u 0) || bits m (star u 1) || bits m (star u 2)

theorem faces_are_circuits : ∀ b : Bool, ∀ u : Fin 25, ∀ i : Col,
    Atom (val (b,u) i) ∧ directed (b,u) i := by decide +kernel
theorem cycles (x : Index) (i : Col) : Circuit petersen (rep x i) :=
  circuit_of_atom (faces_are_circuits x.1 x.2 i).1

theorem signatures : ∀ b : Bool, ∀ u : Fin 25,
    signature (b,u) = (if u.val < 10 then (3,1,0,1) else (2,2,1,0)) ∧
    (Orientable (b,u) ↔ u.val < 10) := by decide +kernel
theorem systems : ∀ b : Bool,
    (∀ i : Fin 6, Atom (pent b i) ∧ span (pent b i) = 5 ∧ ¬pentagon (!b) (pent b i)) ∧
    (∀ i j, i ≠ j → span (pent b i &&& pent b j) = 1) ∧
    ∀ e : E, ((List.finRange 6).filter (fun i => bits (pent b i) e)).length = 2 := by
  decide +kernel
theorem all_pentagons : ∀ a b : Bool, ∀ r : Fin 16, span (row a b r) = 5 →
    pentagon true (row a b r) ∨ pentagon false (row a b r) := by decide +kernel
theorem joint : ∀ b : Bool, ∀ u : Fin 25, ∀ i : Col,
    let m := val (b,u) i
    (span m = 5 → pentagon b m) ∧
    (span m = 9 → ∀ v : V, through m v = false ↔ v.val = u.val) := by decide +kernel
theorem shared : ∀ b : Bool, ∀ u : Fin 25, 10 ≤ u.val → ∀ e : E,
    (((faceList (b,u)).filter (fun m => span m == 5 && bits m e)).length = 2 ↔
    u.val = 10 + e.val) := by decide +kernel
theorem reverses {x y : Index} (h : Adj (point x) (point y)) :
    Orientable x ↔ ¬Orientable y := by
  have k := ((subdivision _ _).mp h).2
  have t : ∀ u v, incidenceB u v = true → (u.val < 10 ↔ ¬ v.val < 10) := by decide +kernel
  exact (signatures x.1 x.2).2.trans ((t _ _ k).trans (not_congr (signatures y.1 y.2).2.symm))

def degree (u : Fin 25) := ((List.finRange 25).filter (incidenceB u)).length
theorem degree_check : (∀ u, degree u = if u.val < 10 then 3 else 2) ∧
    ((List.finRange 25).map degree).sum = 60 := by decide +kernel

end FiveCDC.P
