-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Results

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}


/-! ## Statements in edge incidence coordinates -/

def atVertex (m : Selection k) (v : Vertex k) : Mask :=
  match v.2 with
  | none => m.spoke v.1
  | some a => ![m.link v.1.castSucc a,m.link v.1.succ a,m.spoke v.1 a]

theorem vertex_degree {m : Selection k} (h : Perfect m) (v : Vertex k) :
    weight (atVertex m v) = 1 := by
  rcases v with ⟨i,_|a⟩
  · exact (h.2 i).1
  · exact (h.2 i).2 a

-- On a connected nonempty change every incident vertex thus has degree two.
theorem difference_degree {m l : Selection k} (h : Perfect m) (g : Perfect l) (v : Vertex k) :
    let d := weight (fun a => xor (atVertex m v a) (atVertex l v a))
    d = 0 ∨ d = 2 := by
  have p := one_pulse _ (vertex_degree h v)
  have q := one_pulse _ (vertex_degree g v)
  have t : ∀ x y : C,
      let d := weight (fun a => xor (pulse x a) (pulse y a))
      d = 0 ∨ d = 2 := by decide +kernel
  simpa only [p,q] using t (readPort (atVertex m v)) (readPort (atVertex l v))

def readFamily (m : Family k n) : Walk k n := fun i j => ports (m j) i

theorem read_layers (w : Walk k n) : readFamily (layers w) = w :=
  funext fun i => funext fun j => congrFun (ports_edges (col w j)) i

def twice (m : Family k 4) (D : Selection k) :=
  (∀ i a, D.link i a = true ↔ linkMultiplicity m i a = 2) ∧
  (∀ i a, D.spoke i a = true ↔ spokeMultiplicity m i a = 2)

theorem twice_unique {m : Family k 4} {D E : Selection k} (h : twice m D) (g : twice m E) :
    D = E := by
  have a : D.link = E.link :=
    funext fun i => funext fun u => Bool.eq_iff_iff.mpr ((h.1 i u).trans (g.1 i u).symm)
  have b : D.spoke = E.spoke :=
    funext fun i => funext fun u => Bool.eq_iff_iff.mpr ((h.2 i u).trans (g.2 i u).symm)
  exact congrArg₂ Selection.mk a b

theorem raw31 (hk : k % 2 = 1) {D : Selection k} (hD : Perfect D) (s : Word k) :
    (∃ m, graphCover m ∧ twice m D ∧ atStep sign4 (readFamily m) = s) ↔
      contactCondition (signs (ports D)) s := by
  rw [← theorem31 hk hD s]
  constructor
  · rintro ⟨m,h,g,t⟩
    obtain ⟨w,p,rfl⟩ := (graph_iff hk m).mp h
    rw [read_layers] at t
    exact ⟨w,⟨p,twice_unique (doubled_edges p).2 g⟩,t⟩
  · rintro ⟨w,⟨p,rfl⟩,t⟩
    exact ⟨layers w,(graph_iff hk _).mpr ⟨w,p,rfl⟩,(doubled_edges p).2,by rw [read_layers,t]⟩

def rawSix (s : Fin k → C) := (states (closed (sixRule s))).image toFamilies

theorem rawSix_iff (hk : k % 2 = 1) (s : Fin k → C) (t : Finset (Family k 6)) :
    t ∈ rawSix s ↔ ∃ m, graphCover m ∧ atStep kind6 (readFamily m) = s ∧ familyOrbit m = t := by
  have e : closed (sixRule s) = (fun w => cover w ∧ atStep kind6 (readFamily (layers w)) = s) :=
    funext fun w => propext (by rw [read_layers]; exact sixClosed s w)
  unfold rawSix
  rw [e,← convert_states hk (fun m => atStep kind6 (readFamily m) = s)]
  simp [rawStates,and_assoc]

theorem raw42 (s : Fin k → C) : 720 * ((rawSix s).card : Int) =
    8^(zeros s) - 5*(-4)^(zeros s) - 5*2^(zeros s) + 9*(-2)^(zeros s) := by
  have inj : Function.Injective (@toFamilies k 6) := Finset.image_injective layers_injective
  rw [rawSix,card_image_of_injective _ inj]
  exact six_word_formula s

theorem raw42_criterion (hk : k % 2 = 1) (s : Fin k → C) :
    (∃ m : Family k 6, graphCover m ∧ atStep kind6 (readFamily m) = s) ↔ 3 ≤ zeros s := by
  rw [← six_possible]
  constructor
  · rintro ⟨m,h,t⟩
    obtain ⟨w,p,rfl⟩ := (graph_iff hk m).mp h
    rw [read_layers] at t
    exact ⟨w,p,t⟩
  · rintro ⟨w,p,t⟩
    exact ⟨layers w,(graph_iff hk _).mpr ⟨w,p,rfl⟩,by rw [read_layers,t]⟩

-- The four flower state totals in Table 1 follow without either census program.
theorem flower_totals :
    (rawCovers 5 4).card = 200 ∧ (rawCovers 5 6).card = 132 ∧
    (rawCovers 7 4).card = 9632 ∧ (rawCovers 7 6).card = 13776 := by
  have a := theorem41 (k:=5) (by decide) (by decide)
  have b := theorem42_total (k:=5) (by decide) (by decide)
  have c := theorem41 (k:=7) (by decide) (by decide)
  have d := theorem42_total (k:=7) (by decide) (by decide)
  norm_num at a b c d
  omega

end
end SnarkCovers.Flower
