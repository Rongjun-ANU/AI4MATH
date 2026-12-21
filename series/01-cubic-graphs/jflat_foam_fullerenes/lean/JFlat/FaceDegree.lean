/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.MarkCount
import JFlat.Exhaust

/-! The three bicolored Euler counts determine the degree before evaluation.
This is an identity on every accepted movie, including an exterior move. -/
namespace JFlat.Disk.FaceDegree

variable {w : Web} {p : Path} {b : Bool} {c : Paint}

theorem palette (t : Exhaust.Tait w (hue c)) {i : Nat} (hi : i ∈ edges w) :
    hue c i < 3 := by
  rw [edges,(List.mergeSort_perm _ _).mem_iff,List.mem_eraseDups] at hi
  obtain ⟨v,h,k⟩ := List.mem_flatMap.mp hi
  have r := t v h
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl | rfl | rfl
  · exact r.1
  · exact r.2.1
  · exact r.2.2.1

theorem twice (l : List Nat) (good : ∀ i ∈ l, hue c i < 3) :
    (l.countP fun e => hue c e != 0) + (l.countP fun e => hue c e != 1) +
      (l.countP fun e => hue c e != 2) = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have k := good e (by simp)
    have f := ih fun i hi => good i (List.mem_cons_of_mem _ hi)
    rcases (show hue c e = 0 ∨ hue c e = 1 ∨ hue c e = 2 by omega) with eq|eq|eq <;>
      simp [eq] <;> omega

theorem labels_used (z : Patch) (i : Nat) (h : i ∈ (pages z).1 ++ capLabels z) :
    i ∈ z.r ++ z.x ++ capLabels z := by
  rcases List.mem_append.mp h with a|a
  · apply List.mem_append_left
    apply List.mem_append_left
    unfold pages at a
    split at a <;> simp_all <;> grind
  · exact List.mem_append_right _ a

theorem increment (z : Patch) :
    2 * (((pages z).1 ++ capLabels z).length : Int) - 3 * (pages z).2 =
      (if z.r.length == 2 then 1 else 0) - (if z.r.length == 1 then 1 else 0) +
      (if z.cap != 0 then 2 else 0) := by
  have cap : (capLabels z).length = if z.cap != 0 then 1 else 0 := by
    by_cases t : z.cap = 0 <;> simp [capLabels,t]
  rw [List.length_append,cap]
  by_cases hc : z.cap = 0 <;>
    match h : z.r with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_ =>
      simp [pages,h,hc]

def delta (z : Patch) (c : Paint) (k : Nat) :=
  ((((pages z).1 ++ capLabels z).countP fun e => hue c e != k : Nat) : Int) - (pages z).2

theorem euler_cons (z : Patch) (l : Path) (k : Nat) :
    euler (z::l) c k = delta z c k + euler l c k := by
  let f := fun (n : Int) (a : Patch) => n + delta a c k
  have add (s : Int) : l.foldl f s = s + l.foldl f 0 := by
    suffices h : ∀ t, l.foldl f (s + t) = s + l.foldl f t by simpa using h 0
    induction l with
    | nil => exact fun t => rfl
    | cons a l ih =>
      intro t
      simp only [List.foldl_cons, f,Int.add_assoc]
      exact ih _
  have rep (q : Path) : euler q c k = q.foldl f 0 := by
    unfold euler
    congr 1
    funext n a
    simp only [f,delta]
    omega
  rw [rep,rep,List.foldl_cons,add]
  simp [f]

def safe (p : Path) (c : Paint) :=
  ∀ z ∈ p, ∀ i ∈ z.r ++ z.x ++ capLabels z, hue c i < 3

theorem total (h : safe p c) :
    euler p c 0 + euler p c 1 + euler p c 2 =
      ((p.countP fun z => z.r.length == 2 : Nat) : Int) -
        (p.countP fun z => z.r.length == 1) + 2 * (p.countP fun z => z.cap != 0 : Nat) := by
  induction p with
  | nil => rfl
  | cons z l ih =>
    have u := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have v := twice (c:=c) ((pages z).1 ++ capLabels z)
      (fun i hi => h z (by simp) i (labels_used z i hi))
    have f := increment z
    simp only [euler_cons,delta,List.countP_cons]
    by_cases a : z.r.length == 1 <;> by_cases b : z.r.length == 2 <;>
      by_cases g : z.cap != 0 <;> simp only [a,b,g,Bool.false_eq_true,↓reduceIte] at f ⊢ <;> omega

theorem dot_count (p : Path) :
    (p.flatMap dotLabels).length = (p.countP fun z => z.r.length == 2) +
      (p.countP fun z => z.cap != 0) := by
  induction p with
  | nil => rfl
  | cons z l ih =>
    have summand : (dotLabels z).length =
        (if z.r.length == 2 then 1 else 0) + (if z.cap != 0 then 1 else 0) := by
      by_cases t : z.cap = 0 <;>
        match eq : z.r with
        | [] | [_] | [_,_] | _::_::_::_ => simp [dotLabels,capLabels,t,eq]
    simp only [List.flatMap_cons,List.length_append,summand,ih,List.countP_cons]
    omega

theorem word {u : Word} (good : u.valid w b = true) (t : Exhaust.Tait w (hue c)) :
    2 * (u.dots.sum : Int) - (euler u.path c 0 + euler u.path c 1 + euler u.path c 2) = u.deg ∧
    ((u.path.flatMap dotLabels).map (hue c)).length = u.dots.length := by
  simp only [Word.valid,activeCheck,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at good
  have cap := one_circle (sound good.1.1)
  have h : safe u.path c := fun z hz i hi => palette t (good.1.2.2 z hz i hi)
  rw [total h,List.length_map,dot_count,Spherical.Schedule.exponents good.2,cap]
  constructor
  · unfold Word.deg
    omega
  · rfl

end JFlat.Disk.FaceDegree
