import Tait.NanotubeConnectivity

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Certify an actual partition into graph components. Paths within each
part and closure across all input links are checked independently. -/
namespace ParityTunneling.ComponentCertificates
open Tait.Nanotube.Connectivity (Path)
abbrev Links := List (Nat × Nat)
abbrev Parts := List (List Nat)
def Edge (es : Links) (a b : Nat) := (a,b)∈es ∨ (b,a)∈es
def block (cs : Parts) (v : Nat) := (cs.find? (fun c => decide (v∈c))).getD []

private def spread (es : Links) (xs : List Nat) := (xs ++ es.flatMap fun (a,b) =>
  (if a∈xs then [b] else []) ++ (if b∈xs then [a] else [])).eraseDups
private def reached (es : Links) (a : Nat) : Nat → List Nat
  | 0 => [a]
  | n+1 => spread es (reached es a n)

private theorem reached_sound {es a v} (fuel : Nat) (h : v∈reached es a fuel) : Path (Edge es) a v := by
  induction fuel generalizing v with
  | zero =>
    have eq : v=a := List.mem_singleton.mp h
    subst v
    exact .refl _
  | succ n ih =>
    rw [reached,spread,List.mem_eraseDups,List.mem_append] at h
    rcases h with old|new
    · exact ih old
    · obtain ⟨⟨u,w⟩,e,mem⟩ := List.mem_flatMap.mp new
      rcases List.mem_append.mp mem with left|right
      · split at left
        · rename_i hu
          have eq : v=w := List.mem_singleton.mp left
          exact eq ▸ Path.trans (ih hu) (.edge (Or.inl e))
        · contradiction
      · split at right
        · rename_i hw
          have eq : v=u := List.mem_singleton.mp right
          exact eq ▸ Path.trans (ih hw) (.edge (Or.inr e))
        · contradiction

def check (n : Nat) (es : Links) (cs : Parts) :=
  decide cs.Nodup && (List.range n).all (fun v => decide (v∈block cs v)) &&
    es.all (fun (a,b) => decide (block cs a=block cs b)) &&
    cs.all fun c => match c with
    | [] => false
    | a::tail =>
      let within := reached es a n
      decide (a::tail).Nodup && (a::tail).all (fun v =>
        decide (v<n ∧ v∈within ∧ block cs v=a::tail))

/-- Membership in the same reported block is equivalent to actual
undirected reachability along the supplied edges. -/
theorem same_block_iff {n es cs} (ok : check n es cs=true) {a b : Nat}
    (ha : a<n) (hb : b<n) :
    (∃ c∈cs, a∈c ∧ b∈c) ↔ Path (Edge es) a b := by
  simp only [check,Bool.and_eq_true] at ok
  have covers {i : Nat} (hi : i<n) : i∈block cs i :=
    of_decide_eq_true (List.all_eq_true.mp ok.1.1.2 i (List.mem_range.mpr hi))
  have constant {i j} (p : Path (Edge es) i j) : block cs i=block cs j := by
    induction p with
    | refl => rfl
    | edge e =>
      rcases e with e|e
      · exact of_decide_eq_true (List.all_eq_true.mp ok.1.2 _ e)
      · exact (of_decide_eq_true (List.all_eq_true.mp ok.1.2 _ e)).symm
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  constructor
  · rintro ⟨c,hc,ac,bc⟩
    cases c with
    | nil => contradiction
    | cons r tail =>
      have all := List.all_eq_true.mp ok.2 _ hc
      simp only [Bool.and_eq_true] at all
      have h (v) (hv : v∈r::tail) := of_decide_eq_true (List.all_eq_true.mp all.2 v hv)
      exact .trans (.symm (reached_sound n (h a ac).2.1)) (reached_sound n (h b bc).2.1)
  · intro p
    have atA := covers ha
    have atB := covers hb
    have has : block cs a∈cs := by
      unfold block at atA ⊢
      cases e : cs.find? (fun c => decide (a∈c)) with
      | none => simp [e] at atA
      | some vs => exact List.mem_of_find?_eq_some e
    exact ⟨block cs a,has,atA,constant p ▸ atB⟩
end ParityTunneling.ComponentCertificates
