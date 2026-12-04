import ParityTunneling.ProtectedQuotient
import ParityTunneling.ProtectedConnectivity
import ParityTunneling.ProtectedFaces
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The protected family in Theorem 3.3, with its physical cubic graph,
genus-zero rotation, exact Kempe class budgets and linear difference. -/
namespace ParityTunneling.ProtectedFamily
open Tait Tait.Truncation
open Tait.Nanotube.Connectivity (Path)
open ProtectedRotation ProtectedConnectivity ProtectedIterates
def graph {G : Graph V} (R : Rotation G) : SimpleGraph V where
  Adj := edge G
  symm := ⟨by
    rintro v w ⟨i,j,h⟩
    have eq := (R.joins (v,i) (w,j)).mp h
    exact ⟨j,i,(R.joins (w,j) (v,i)).mpr ((congrArg R.twin eq).symm.trans (R.invol _))⟩⟩
  loopless := ⟨by
    rintro v ⟨i,j,h⟩
    have eq := congrArg Prod.fst ((R.joins (v,i) (v,j)).mp h)
    exact R.noLoop (v,i) eq⟩
theorem cubic {G : Graph V} (R : Rotation G) (v : V) : Nat.card ((graph R).neighborSet v)=3 := by
  let f : Port → (graph R).neighborSet v := fun i => ⟨(R.twin (v,i)).1,i,(R.twin (v,i)).2,
    (R.joins (v,i) (R.twin (v,i))).mpr rfl⟩
  have inj : Function.Injective f := fun i j e => R.simple v i j (congrArg Subtype.val e)
  have surj : Function.Surjective f := by
    rintro ⟨w,i,j,h⟩
    exact ⟨i,Subtype.ext (congrArg Prod.fst ((R.joins (v,i) (w,j)).mp h))⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm.trans (Nat.card_fin 3)

private theorem cover {V : Type} (D : Finset V) (small : D.card≤2) (a b : V)
    (ha : a∉D) (hb : b∉D) (third : ∃v,v≠a ∧ v≠b) :
    ∃ d e, live d e a ∧ live d e b ∧ ∀ x, live d e x → x∉D := by
  classical
  by_cases pop : D.Nonempty
  · obtain ⟨d,hd⟩ := pop
    by_cases two : ∃ e∈D,e≠d
    · obtain ⟨e,he,ne⟩ := two
      have sub : ({d,e}:Finset V)⊆D := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact hd
        · exact (Finset.mem_singleton.mp hx) ▸ he
      have eq : {d,e}=D := Finset.eq_of_subset_of_card_le sub (by simpa [ne.symm] using small)
      exact ⟨d,e,⟨fun h => ha (h ▸ hd),fun h => ha (h ▸ he)⟩,
        ⟨fun h => hb (h ▸ hd),fun h => hb (h ▸ he)⟩,fun x h => by rw [← eq]; simpa [live] using h⟩
    · have all (x) (hx : x∈D) : x=d := by_contra (fun ne => two ⟨x,hx,ne⟩)
      exact ⟨d,d,⟨fun h => ha (h ▸ hd),fun h => ha (h ▸ hd)⟩,
        ⟨fun h => hb (h ▸ hd),fun h => hb (h ▸ hd)⟩,fun x h hx => h.1 (all x hx)⟩
  · obtain ⟨d,da,db⟩ := third
    exact ⟨d,d,⟨da.symm,da.symm⟩,⟨db.symm,db.symm⟩,fun x _ hx => pop ⟨x,hx⟩⟩
private theorem after_cut {G : Graph V} (R : Rotation G) (D : Finset V) {d e : V}
    (ok : ∀ x, live d e x → x∉D) {a b} (p : Path (safe G d e) a b) :
    (a∉D ↔ b∉D) ∧ ∀ (ha : a∉D) (hb : b∉D),
      ((graph R).induce {x | x∉D}).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction p with
  | refl => exact ⟨Iff.rfl,fun _ _ => .rfl⟩
  | edge h => exact ⟨⟨fun _ => ok _ h.2.1,fun _ => ok _ h.1⟩,fun _ _ => SimpleGraph.Adj.reachable h.2.2⟩
  | symm _ ih => exact ⟨ih.1.symm,fun a b => (ih.2 b a).symm⟩
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,fun a b => (ih.2 a (ih.1.mp a)).trans (jh.2 (ih.1.mp a) b)⟩
theorem three_connected (m : Nat) (D : Finset (iterate ProtectedSeed.stage m).V) (small : D.card≤2) :
    ((graph (atStage m)).induce {x | x∉D}).Connected := by
  classical
  let A := iterate ProtectedSeed.stage m
  let : Fintype A.V := Fintype.ofList A.graph.vertices A.graph.allVertices
  have enough : 4≤Fintype.card A.V := by
    have eq : A.graph.vertices.toFinset=Finset.univ := Finset.ext (fun v => by simp [A.graph.allVertices])
    have count := congrArg Finset.card eq
    rw [List.toFinset_card_of_nodup A.graph.nodup,Finset.card_univ] at count
    rw [← count,ProtectedSeed.order]; omega
  have outside (xs : Finset A.V) (h : xs.card≤2) : ∃ v, v∉xs := by
    by_contra! bad
    have sub : Finset.univ⊆xs := fun v _ => bad v
    have all := Finset.card_le_card sub
    rw [Finset.card_univ] at all
    omega
  obtain ⟨v,hv⟩ := outside D small
  letI : Nonempty {x // x∉D} := ⟨v,hv⟩
  refine ⟨?_⟩
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  obtain ⟨z,hz⟩ := outside {a,b} Finset.card_le_two
  obtain ⟨d,e,alive,blive,ok⟩ := cover D small a b ha hb ⟨z,by simpa using hz⟩
  exact (after_cut (atStage m) D ok (three_at_stage m d e a b alive blive)).2 ha hb

/-- The linear threshold identity after clearing denominators, and a
uniform lower bound on the difference of the two branching thresholds. -/
theorem slope (m : Nat) :
    let n := (iterate ProtectedSeed.stage m).graph.vertices.length
    35*(4*3^m+2)=4*n+50 ∧ n≤20*((4*3^m+2)-4) := by
  dsimp only; rw [ProtectedSeed.order]
  have h : 0<3^m := Nat.pow_pos (by decide)
  omega
theorem tunneling (m : Nat) :
    let A := iterate ProtectedSeed.stage m
    let R := atStage m
    A.graph.vertices.length=5+35*3^m ∧
    (∀ v, Nat.card ((graph R).neighborSet v)=3) ∧
    (∀ D : Finset A.V, D.card≤2 → ((graph R).induce {x | x∉D}).Connected) ∧
    ProtectedFaces.Spherical A R ∧
    LeastAt (ProtectedQuotient.globalBudget m) 4 ∧ LeastAt (ProtectedQuotient.withinBudget m) (4*3^m+2) :=
  ⟨ProtectedSeed.order m,cubic _,three_connected m,ProtectedFaces.spherical m,ProtectedQuotient.thresholds m⟩
end ParityTunneling.ProtectedFamily
