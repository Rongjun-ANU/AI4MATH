-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Runs
import FiveCDC.Radix
namespace FiveCDC.Parallel
abbrev Ten := Fin 10
structure Record where
  switches : List Layer
  tag : List Nat
  height : List Nat
  parent : Ten → Nat

def stack (w : Nat) (x : Ten → Nat) :=
  tile w (fun j => x ⟨j % 10,Nat.mod_lt _ (by decide)⟩) 10
variable {w : Nat}
def pos (j : Ten) (r : Fin w) : Fin (10*w) :=
  ⟨w*j.val+r.val, by
    have h := Nat.mul_le_mul_left w j.isLt
    rw [Nat.mul_succ,Nat.mul_comm w 10] at h; omega⟩
theorem split_pos (i : Fin (10*w)) : ∃ j r, i = pos (w := w) j r := by
  exact ⟨i.divNat,i.modNat,Fin.ext (Nat.div_add_mod i.val w).symm⟩
theorem stack_bit (x : Ten → Nat) (j : Ten) (r : Fin w) :
    (stack w x).testBit (pos j r).val = (x j).testBit r.val := by
  rw [stack,pos,tile_bit _ _ j.isLt r.isLt]
  rw [show (⟨j.val % 10,Nat.mod_lt _ (by decide)⟩ : Ten) = j by exact Fin.ext (Nat.mod_eq_of_lt j.isLt)]

def Record.marked (D : Record) := anyMask (List.finRange 10) D.parent
def Record.roots (D : Record) (w : Nat) := ones w ^^^ D.marked
def CensusOK (w : Nat) (D : Record) (sizes : List Nat) (d : Nat) :=
  w ≤ 2^d ∧
  allOn w (anyMask (List.range sizes.length) (matchNum w D.tag)) ∧
  ∀ i : Fin sizes.length,
    count d w (matchNum w D.tag i.val) = sizes.get i ∧
    count d w (matchNum w D.tag i.val &&& D.roots w) = 1
instance (w : Nat) (D : Record) (sizes : List Nat) (d : Nat) :
    Decidable (CensusOK w D sizes d) := by unfold CensusOK; infer_instance
variable {D : Record} {sizes : List Nat} {d : Nat}
theorem CensusOK.range (a : CensusOK w D sizes d) (r : Fin w) :
    value r.val D.tag < sizes.length := by
  obtain ⟨i,m,b⟩ := (any_spec _ _ _).mp (a.2.1.bit r.isLt)
  rw [(match_spec r.isLt _ _).mp b]; exact List.mem_range.mp m
theorem CensusOK.qty (a : CensusOK w D sizes d) (i : Fin sizes.length) :
    (Finset.univ.filter fun r : Fin w => value r.val D.tag = i.val).card = sizes.get i := by
  rw [← (a.2.2 i).1,count_card a.1]
  congr 1; ext r; simp only [Finset.mem_filter,match_spec r.isLt]
theorem CensusOK.unique (a : CensusOK w D sizes d) (i : Fin sizes.length) :
    ∃ r : Fin w, ∀ s : Fin w, (value s.val D.tag = i.val ∧ (D.roots w).testBit s.val = true) ↔ s = r := by
  have b := (a.2.2 i).2
  rw [count_card a.1] at b
  obtain ⟨r,z⟩ := Finset.card_eq_one.mp b
  refine ⟨r,fun s => ?_⟩
  have q := Finset.ext_iff.mp z s
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Nat.testBit_and,Bool.and_eq_true,
    match_spec s.isLt,Finset.mem_singleton] using q

def Record.arrange (D : Record) (w : Nat) (l : List Nat) :=
  l.map (fun x => route D.switches (stack w (fun _ => x)))
def Processed (w : Nat) (D : Record) (keys : List Nat) :=
  network (10*w) D.switches ∧ Runs (10*w) (keys.map (route D.switches))
    (D.arrange w D.tag) (D.arrange w D.height) (route D.switches (stack w D.parent))
instance (w : Nat) (D : Record) (keys : List Nat) : Decidable (Processed w D keys) :=
  by unfold Processed; infer_instance

variable {keys : List Nat}
structure Grouped (w : Nat) (D : Record) (keys : List Nat) : Prop where
  constant : ∀ (i j : Ten) (r s : Fin w),
    value (pos i r).val keys = value (pos j s).val keys → value r.val D.tag = value s.val D.tag
  descend : ∀ r : Fin w, (D.roots w).testBit r.val = true ∨
    ∃ (s : Fin w) (i j : Ten), value (pos i r).val keys = value (pos j s).val keys ∧
      value s.val D.height < value r.val D.height

theorem Processed.group (a : Processed w D keys) : Grouped w D keys := by
  obtain ⟨f,z⟩ := a.1.spec
  let u := fun i (r : Fin w) => f.symm (pos i r)
  have b (i) (r : Fin w) (x : Nat) :
      (route D.switches x).testBit (u i r).val = x.testBit (pos i r).val := by
    rw [z]; simp [u]
  have p (i) (r : Fin w) :
      value (u i r).val (keys.map (route D.switches)) = value (pos i r).val keys := by
    apply value_congr; rw [List.map_map]
    exact congrArg (fun f => keys.map f) (funext (b i r))
  have q (i) (r : Fin w) (l : List Nat) :
      value (u i r).val (D.arrange w l) = value r.val l := by
    apply value_congr; rw [Record.arrange,List.map_map]
    exact congrArg (fun f => l.map f) (funext fun x =>
      (b i r _).trans (stack_bit (fun _ => x) i r))
  constructor
  · intro i j r s eq
    exact (q i r _).symm.trans ((a.2.equal ((p i r).trans (eq.trans (p j s).symm))).trans (q j s _))
  intro r
  by_cases h : D.marked.testBit r.val = true
  · right
    obtain ⟨i,_,t⟩ := (any_spec _ _ _).mp h
    obtain ⟨y,c,v⟩ := a.2.lower (u i r) ((b i r _).trans ((stack_bit _ _ _).trans t))
    obtain ⟨j,s,g⟩ := split_pos (f y)
    have l : y = u j s := by simp [u,← g]
    rw [l,p,p] at c
    rw [l,q,q] at v
    exact ⟨s,i,j,c,v⟩
  left
  simp [Record.roots,Nat.testBit_xor,bit_ones,r.isLt,h]
end FiveCDC.Parallel
