import ParityTunneling.OddPairings
import ParityTunneling.CodeMatching
import ParityTunneling.SixOrbits

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Count all properly colored tubes sharing a named perfect matching with a
mixed source. Each alternative carries its omitted color and current cut. -/
namespace ParityTunneling.MixedFibers
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open SixOrbits
noncomputable def namedIndex (L : Nat) (s : Sector) :
    Fin (closedCodes 6 L s.accepts).length ≃ Labeled L s :=
  (indexWithNames L s).trans withNames.symm
noncomputable instance (L : Nat) (s : Sector) : Fintype (Labeled L s) := Fintype.ofEquiv _ (namedIndex L s)
theorem namedIndex_at (L : Nat) (s : Sector) (i : Fin (closedCodes 6 L s.accepts).length) :
    namedIndex L s i=physical ⟨(closedCodes 6 L s.accepts)[i.val],List.getElem_mem i.isLt⟩ :=
  withNames.symm_apply_apply _
abbrev Entry := Color × Word
def matching (o : Color) (p q : Tile) := p.marks.atColor o == q.marks.atColor o
def allowed (s : Sector) := s=.monochromatic ∨ s=.twoColors ∨ s=.balanced
def expected : Sector → Nat | .monochromatic => 2 | .twoColors => 10 | .balanced => 2 | .all => 14
def sources := ends 6 (OddPairings.fixedNames false)
def start (s : Sector) (p : Tile) : List Entry := colors.flatMap fun o =>
  ((ends 6 s.accepts).filter (matching o p)).map (fun q => (o,q.upper))
def extend (f : Bool) (p : Tile) (es : List Entry) : List Entry := es.flatMap fun (o,u) =>
  ((beltTiles f u).filter (matching o p)).map (fun q => (o,q.upper))
def finish (p : Tile) (es : List Entry) : Nat := (es.map fun (o,u) =>
  ((poleTiles true u).filter (matching o p)).length).sum
private def closes (s : Sector) (p : Tile) := (poleTiles true p.upper).all fun q =>
  decide (finish q (start s p)=expected s)
private def advances (s : Sector) (p : Tile) := (beltTiles false p.upper).all fun a =>
  (beltTiles true a.upper).all fun b => sources.any fun q =>
    decide (b.upper=q.upper ∧ (extend true b (extend false a (start s p))).Perm (start s q))
private theorem local_check (s : Sector) (hs : allowed s) :
    sources.all (closes s)=true ∧ sources.all (advances s)=true := by
  rcases hs with rfl|rfl|rfl <;> native_decide

private def value (es : List Entry) (m : Nat) (xs : Code) :=
  (es.map fun (o,u) => ((codes m u).filter (agree o xs)).length).sum
private theorem append_tile (qs : List Tile) (tails : Word → List Code) (o : Color) (p : Tile) (xs : Code) :
    ((qs.flatMap (fun q => (tails q.upper).map (q::·))).filter (agree o (p::xs))).length=
      ((qs.filter (matching o p)).map (fun q => ((tails q.upper).filter (agree o xs)).length)).sum := by
  have head (q : Tile) (ys : List Code) :
      ((ys.map (q::·)).filter (agree o (p::xs))).length =
        (if matching o p q then (ys.filter (agree o xs)).length else 0) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      cases eq : matching o p q <;> cases ey : agree o xs y <;>
        simp [agree,← show matching o p q=(p.marks.atColor o == q.marks.atColor o) from rfl,eq,ey,ih]
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,head,ih]
    cases eq : matching o p q <;> simp [eq]

private theorem advance_value (es : List Entry) (m : Nat) (p : Tile) (xs : Code) :
    value es (m+1) (p::xs)=value (extend (m%2==0) p es) m xs := by
  induction es with
  | nil => rfl
  | cons t es ih =>
    rcases t with ⟨o,u⟩
    simp only [value,List.map_cons,List.sum_cons,extend,List.flatMap_cons,List.map_append,List.sum_append] at ih ⊢
    rw [ih,add_left_inj]
    simp only [codes,append_tile,List.map_map,Function.comp_def]
private theorem end_value (p : Tile) (es : List Entry) : value es 0 [p]=finish p es := by
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨o,u⟩ _
  have one (qs : List Tile) :
      ((qs.map fun q => [q]).filter (agree o [p])).length=(qs.filter (matching o p)).length := by
    induction qs with
    | nil => rfl
    | cons q qs ih => cases e : matching o p q <;>
        simp [agree,← show matching o p q=(p.marks.atColor o == q.marks.atColor o) from rfl,e,ih]
  exact one _
private theorem start_value (s : Sector) (p : Tile) (m : Nat) (xs : Code) :
    (colors.map fun o => ((closedCodes 6 m s.accepts).filter (agree o (p::xs))).length).sum =
      value (start s p) m xs := by
  have sum (os : List Color) :
      (os.map fun o => ((closedCodes 6 m s.accepts).filter (agree o (p::xs))).length).sum=
        value (os.flatMap fun o => ((ends 6 s.accepts).filter (matching o p)).map (fun q => (o,q.upper))) m xs := by
    induction os with
    | nil => rfl
    | cons o os ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,value,List.map_append,List.sum_append] at ih ⊢
      rw [ih,add_left_inj]
      simp only [closedCodes,append_tile,List.map_map,Function.comp_def]
  exact sum colors
private theorem complete (s : Sector) (hs : allowed s) (n : Nat) (p : Tile) (hp : p∈sources) {xs}
    (hx : xs∈codes (2*n) p.upper) : value (start s p) (2*n) xs=expected s := by
  induction n generalizing p xs with
  | zero =>
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact (end_value q (start s p)).trans (of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (local_check s hs).1 p hp) q hq))
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega] at hx ⊢
    obtain ⟨a,ha,hxs⟩ := List.mem_flatMap.mp hx
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hxs
    obtain ⟨b,hb,ht⟩ := List.mem_flatMap.mp hy
    obtain ⟨ts,hm,rfl⟩ := List.mem_map.mp ht
    have f : ((2*n+1)%2==0)=false := by simp
    have g : ((2*n)%2==0)=true := by simp
    rw [f] at ha
    rw [g] at hb
    obtain ⟨q,hq,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (local_check s hs).2 p hp) a ha) b hb)
    obtain ⟨cut,perm⟩ := of_decide_eq_true yes
    rw [advance_value,advance_value,f,g]
    exact (perm.map _).sum_eq.trans (ih q hq (cut ▸ hm))

/-- For any mixed source at odd k, the numbers of labeled alternatives
sharing a named matching, summed over the omitted color, are 2, 10 and 2. -/
theorem counts {n x} (hx : x∈closedCodes 6 (2*n) (OddPairings.fixedNames false)) (s : Sector) (hs : allowed s) :
    (colors.map fun o => ((closedCodes 6 (2*n) s.accepts).filter (agree o x)).length).sum=expected s := by
  obtain ⟨p,hp,tail⟩ := List.mem_flatMap.mp hx
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp tail
  exact (start_value ..).trans (complete s hs n p hp hxs)
end ParityTunneling.MixedFibers
