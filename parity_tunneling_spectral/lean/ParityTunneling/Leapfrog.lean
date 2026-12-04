import ParityTunneling.Seeds
import Tait.NanotubeConnectivity

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Thresholds on all normalized proper colourings of the actual double
leapfrog. Every listed cycle swap is an edge of the simple Kempe walk;
global colour permutations are free in each branching comparison. -/

namespace ParityTunneling.Leapfrog
open Tait Tait.Finite ParityTunneling.Seeds
open Tait.Nanotube.Connectivity (Path connects connects_sound)

abbrev Valid (c : Coloring) := Coverage.valid doubleLeapfrog c = true
def residue (c : Coloring) := plusCount c % 4

private def rows := (colorings doubleLeapfrog).toList
private def sector (r : Nat) := rows.filter (fun x => residue x == r)
private def single (a b : Coloring) := (switches doubleLeapfrog a).contains b

private def allowed (k : Nat) (a b : Coloring) : Bool :=
  single a b || frames.any fun σ => (branchingSet a (relabel σ b)).length ≤ k

/-- Moving inside a Kempe class is free. A transition outside a class can
use any one of the six relative permutations at the specified branching cost. -/
def Step (k : Nat) (a b : Coloring) : Prop := Valid a ∧ Valid b ∧ allowed k a b = true
def GlobalAt (k : Nat) : Prop := ∀ a b, Valid a → Valid b → Path (Step k) a b
def WithinAt (k : Nat) : Prop := ∀ a b, Valid a → Valid b → residue a = residue b →
  Path (fun x y => Step k x y ∧ residue x = residue a ∧ residue y = residue a) a b

private theorem valid_iff (x : Coloring) : x ∈ rows ↔ Valid x := normalized_coverage_36 x

private theorem move_mono {i j} (ij : i ≤ j) {x y} (h : allowed i x y = true) : allowed j x y = true := by
  simp only [allowed,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at h ⊢
  rcases h with m | ⟨σ,hσ,bound⟩
  · exact .inl m
  · exact .inr ⟨σ,hσ,Nat.le_trans bound ij⟩

private theorem path_map {A : Type} {R S : A → A → Prop} (edges : ∀ {x y}, R x y → S x y)
    {x y} (p : Path R x y) : Path S x y := by
  induction p with
  | refl x => exact .refl x
  | edge e => exact .edge (edges e)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

private theorem invariant {A B : Type} {R : A → A → Prop} (f : A → B)
    (edges : ∀ {x y}, R x y → f x = f y) {x y} (p : Path R x y) : f x = f y := by
  induction p with
  | refl => rfl
  | edge e => exact edges e
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

private theorem low_certificate :
    rows.all (fun a => rows.all (fun b => decide (allowed 7 a b = true → residue a = residue b))) = true :=
  by native_decide

private theorem low_edge {k : Nat} (hk : k < 8) {x y} (e : Step k x y) : residue x = residue y := by
  obtain ⟨hx,hy,edge⟩ := e
  have q := List.all_eq_true.mp (List.all_eq_true.mp low_certificate x ((valid_iff _).2 hx))
    y ((valid_iff _).2 hy)
  exact of_decide_eq_true q (move_mono (by omega) edge)

private theorem upper_certificate : connects (allowed 8) rows = true := by native_decide
private theorem classes_certificate :
    rows.all (fun a => decide (residue a = 0 ∨ residue a = 2)) = true ∧
    (sector 0).length = 10 ∧ (sector 2).length = 20 ∧
    (sector 0).isEmpty = false ∧ (sector 2).isEmpty = false ∧
    connects single (sector 0) = true ∧ connects single (sector 2) = true := by native_decide

private theorem sector_mem (x : Coloring) (r : Nat) :
    x ∈ sector r ↔ Valid x ∧ residue x = r := by simp [sector,valid_iff]

private theorem sector_walk {x y : Coloring} (hx : Valid x) (hy : Valid y) (h : residue x = residue y) :
    Path (fun a b => Valid a ∧ Valid b ∧ single a b = true ∧
      residue a = residue x ∧ residue b = residue x) x y := by
  obtain ⟨allSides,_,_,_,_,zero,two⟩ := classes_certificate
  have which := of_decide_eq_true (List.all_eq_true.mp allSides x ((valid_iff x).2 hx))
  have con : connects single (sector (residue x)) = true := by
    rcases which with t|t <;> rw [t] <;> assumption
  apply connects_sound _ _ con _ id _ x ((sector_mem _ _).2 ⟨hx,rfl⟩) y ((sector_mem _ _).2 ⟨hy,h.symm⟩)
  intro a ha b hb edge
  obtain ⟨va,ra⟩ := (sector_mem _ _).1 ha
  obtain ⟨vb,rb⟩ := (sector_mem _ _).1 hb
  exact .edge ⟨va,vb,edge,ra,rb⟩

theorem kempe_classes {x y} (hx : Valid x) (hy : Valid y) :
    Path (fun a b => Valid a ∧ Valid b ∧ single a b = true) x y ↔ residue x = residue y := by
  constructor
  · apply invariant
    rintro a b ⟨va,vb,e⟩
    exact low_edge (k:=0) (by decide) ⟨va,vb,by simp [allowed,e]⟩
  · intro h
    exact path_map (fun ⟨va,vb,e,_,_⟩ => ⟨va,vb,e⟩) (sector_walk hx hy h)

private theorem within_zero : WithinAt 0 := by
  intro a b va vb same
  exact path_map (fun ⟨vx,vy,e,rx,ry⟩ => ⟨⟨vx,vy,by simp [allowed,e]⟩,rx,ry⟩)
    (sector_walk va vb same)

private theorem global_eight : GlobalAt 8 := by
  intro a b ha hb
  apply connects_sound _ _ upper_certificate _ id _ a ((valid_iff _).2 ha) b ((valid_iff _).2 hb)
  intro u hu v hv edge
  exact .edge ⟨(valid_iff _).1 hu,(valid_iff _).1 hv,edge⟩

private theorem different_sides : ∃ a b, Valid a ∧ Valid b ∧ residue a ≠ residue b := by
  have test : rows.any (fun a => rows.any (fun b => residue a != residue b)) = true := by native_decide
  obtain ⟨a,ha,found⟩ := List.any_eq_true.mp test
  obtain ⟨b,hb,diff⟩ := List.any_eq_true.mp found
  exact ⟨a,b,(valid_iff _).1 ha,(valid_iff _).1 hb,by simpa using diff⟩

/-- Theorem 3.5 on the double leapfrog's rotation graph. The quantified
paths range over every normalized proper colouring at vertex zero. -/
theorem exact_thresholds :
    orientedMap doubleLeapfrog apexLift planeMap = true ∧
    (sector 2).length = 20 ∧ (sector 0).length = 10 ∧
    LeastAt GlobalAt 8 ∧ LeastAt WithinAt 0 := by
  obtain ⟨_,ten,twenty,_⟩ := classes_certificate
  refine ⟨double_leapfrog_isomorphism.2.2,twenty,ten,⟨global_eight,?_⟩,⟨within_zero,by omega⟩⟩
  intro k hk connect
  obtain ⟨a,b,va,vb,ne⟩ := different_sides
  exact ne (invariant residue (low_edge hk) (connect a b va vb))

end ParityTunneling.Leapfrog
