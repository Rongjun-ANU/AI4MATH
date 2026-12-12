-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.TripleEdges
namespace FiveCDC.Parallel
open Graph
variable {w n m d : Nat} {C : Matrix (Fin m)} {L : Stars (Fin n) (Fin m)}
variable {l : List (Fin m)} {k t h : List Nat} {z : Nat} {D : Record}
def narrow (w : Nat) (k : List Nat) := allOn (w-4) (ones w ^^^ sameAt w k 4)
instance (w : Nat) (k : List Nat) : Decidable (narrow w k) :=
  by unfold narrow; infer_instance
theorem Runs.close (a : Runs w k t h z) (v : narrow w k)
    {i j : Fin w} (e : value i.val k = value j.val k) : j.val < i.val + 4 := by
  by_contra! y
  have b := (a.chain (Nat.le_add_right i.val 4) (show i.val+4 < w by omega)).1
  have c := (a.chain y j.isLt).1
  have q := allOn.bit v (show i.val < w-4 by omega)
  rw [Nat.testBit_xor,bit_ones,decide_eq_true i.isLt,(sameAt_spec i.isLt k 4).mpr
    (le_antisymm b (c.trans e.ge))] at q
  contradiction

theorem Runs.atMost (a : Runs w k t h z) (v : narrow w k) (f : Col → Fin w)
    (r : ∀ i j, value (f i).val k = value (f j).val k) : ¬ Function.Injective f := by
  intro inj
  let g (i : Col) : Fin 4 := ⟨(f i).val % 4,by omega⟩
  have u : Function.Injective g := by
    intro i j q
    have b := a.close v (r i j)
    have c := a.close v (r j i)
    have d : (f i).val % 4 = (f j).val % 4 := congrArg Fin.val q
    exact inj (Fin.ext (by omega))
  exact (show ¬ Fintype.card Col ≤ Fintype.card (Fin 4) by simp [Col])
    (Fintype.card_le_of_injective g u)

def Narrow (w : Nat) (D : Record) (keys : List Nat) :=
  narrow (10*w) (keys.map (route D.switches))
instance (w : Nat) (D : Record) (keys : List Nat) : Decidable (Narrow w D keys) :=
  by unfold Narrow; infer_instance

theorem pos_inj {i j : Ten} {r s : Fin w} (h : pos i r = pos j s) : i = j ∧ r = s := by
  have e : w*i.val+r.val = w*j.val+s.val := congrArg Fin.val h
  have q := congrArg (fun x => x / w) e
  have p := congrArg (fun x => x % w) e
  have t : 0 < w := by omega
  simp only [Nat.mul_add_div t,Nat.div_eq_of_lt r.isLt,Nat.div_eq_of_lt s.isLt,Nat.add_zero] at q
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt r.isLt,Nat.mod_eq_of_lt s.isLt] at p
  exact ⟨Fin.ext q,Fin.ext p⟩

theorem Processed.thin (pr : Processed w D (keyCols w C l)) (u : Narrow w D (keyCols w C l))
    (a : Checked L C w) (b : total (code L) ≤ w) (d : Determines L l)
    {T : Port → Bits (Fin m)} (inc : Increasing T word) : Thin (code L) T := by
  rintro ⟨z,inj,q⟩
  let R := fun i => (a.equiv b).symm (z i)
  have e (i) : a.atRow (R i) = z i := (a.equiv b).apply_symm_apply _
  have s (i) : ∃ j, tri (read C (R i).val) j = T := by
    have o := q i
    rw [← e i] at o
    exact under_extract ⟨_,a.valid _⟩ (a.sorted _) inc o
  choose J v using s
  obtain ⟨f,y⟩ := pr.1.spec
  let Z := fun i => f.symm (pos (J i) (R i))
  have g (i) : value (Z i).val ((keyCols w C l).map (route D.switches)) =
      value (pos (J i) (R i)).val (keyCols w C l) := by
    apply value_congr
    rw [List.map_map]
    simp only [Function.comp_def,y,Z,Equiv.apply_symm_apply]
  apply pr.2.atMost u Z (fun i j => (g i).trans
    (((key_iff a d _ _ _ _).mpr ((v i).trans (v j).symm)).trans (g j).symm))
  intro i j t
  apply inj
  rw [← e i,← e j,(pos_inj (f.symm.injective t)).2]

theorem Processed.criterion (pr : Processed w D (keyCols w C l)) (u : Narrow w D (keyCols w C l))
    (a : Checked L C w) (b : total (code L) ≤ w) (d : Determines L l)
    (r s : Fin w) :
    Adj (a.atRow r) (a.atRow s) ↔ r ≠ s ∧ ∃ i j,
      value (pos i r).val (keyCols w C l) = value (pos j s).val (keyCols w C l) := by
  constructor
  · intro h
    obtain ⟨i,j,q⟩ := adj_key ⟨_,a.valid r⟩ ⟨_,a.valid s⟩ (a.sorted _) (a.sorted _) h
    exact ⟨fun t => h.1 (congrArg a.atRow t),i,j,(key_iff a d _ _ _ _).mpr q⟩
  rintro ⟨ne,i,j,g⟩
  have q := (key_iff a d _ _ _ _).mp g
  apply link (pr.thin u a b d ((a.sorted _).inc i)) (under_tri ⟨_,a.valid r⟩ i) _ (a.inj.ne ne)
  rw [q]; exact under_tri ⟨_,a.valid s⟩ j
end FiveCDC.Parallel
