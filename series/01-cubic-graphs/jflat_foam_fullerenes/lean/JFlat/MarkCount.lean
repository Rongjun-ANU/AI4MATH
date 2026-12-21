/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.RadialPlacement

/-! Count the marks of a successful movie by induction on its floors.
No accepted coloring is required for the count. -/
namespace JFlat.Disk.Spherical
namespace Schedule

variable {m : Mesh} {p : Path} {s : Soup}

private theorem accept {α β : Type} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

def finish (m : Mesh) (p : Path) (fs : List Floor) (i₀ : Nat)
    (initial : Soup) (before : Tags) (xs : List Nat) : Option Soup := do
  let mut a := initial
  let mut cur := before
  let mut marks := xs
  for (l,i) in fs.zipIdx i₀ do
    guard (l.before == cur)
    let old := a.singular
    a ← addFloor m i l a
    cur := l.after
    if i == p.length then
      guard (l.panels.length == 1 && (live cur).isEmpty && a.singular == old)
      marks := panel i 0 :: marks
    else
      let z := p[i]!
      guard (a.singular == old + (if z.r.length == 3 then 1 else 0))
      if z.r.length == 2 then
        let e::_ := atoms l.before z.r.head! | none
        marks := wall i e :: marks
  return {a with marks := marks.reverse}

theorem count (fs : List Floor) (i : Nat) (a : Soup) (t : Tags) (xs : List Nat)
    (li : i ≤ p.length) (size : fs.length+i = p.length+1)
    (run : finish m p fs i a t xs = some s) :
    s.marks.length = xs.length + (p.drop i).countP (fun z => z.r.length == 2) + 1 := by
  induction fs generalizing i a t xs with
  | nil => simp at size; omega
  | cons l fs ih =>
    simp only [List.length_cons] at size
    rw [finish,List.zipIdx_cons,List.forIn_cons] at run
    by_cases eq : l.before == t
    case neg =>
      simp only [show (guard (l.before == t) : Option Unit) = none by
        rw [guard,ite_eq_right eq]; rfl] at run
      contradiction
    have h : (guard (l.before == t) : Option Unit) = some () := by simp [guard,eq]
    simp only [h,accept] at run
    cases r : addFloor m i l a with
    | none => simp [r] at run
    | some b =>
      by_cases last : i = p.length
      · have fl : fs = [] := List.length_eq_zero_iff.mp (by omega)
        subst fs
        by_cases q : (l.panels.length == 1 && (live l.after).isEmpty && b.singular == a.singular) = true
        · simp only [r,accept,beq_iff_eq.mpr last,↓reduceIte,guard,ite_eq_left q] at run
          have fin : {b with marks := (panel i 0::xs).reverse} = s := Option.some.inj run
          rw [← fin,last]
          simp
        · simp only [r,accept,beq_iff_eq.mpr last,↓reduceIte,guard,ite_eq_right q] at run
          contradiction
      · have lt : i < p.length := by omega
        have step := ih (i+1) b l.after
        rw [List.drop_eq_getElem_cons lt,List.countP_cons]
        by_cases chk : (b.singular == a.singular + (if p[i]!.r.length == 3 then 1 else 0)) = true
        · have v : (guard (b.singular == a.singular + (if p[i]!.r.length == 3 then 1 else 0)) :
              Option Unit) = some () := by rw [guard,ite_eq_left chk]; rfl
          have skip : (i == p.length) = false := beq_eq_false_iff_ne.mpr last
          by_cases big : (p[i]!.r.length == 2) = true
          · cases x : atoms l.before p[i]!.r.head! with
            | nil =>
              simp only [r,skip,Bool.false_eq_true,↓reduceIte,v,accept,big,x] at run
              contradiction
            | cons e es =>
              have run' : finish m p fs (i+1) b l.after (wall i e::xs) = some s := by
                simpa only [finish,r,skip,Bool.false_eq_true,↓reduceIte,v,accept,
                  big,x,pure_bind] using run
              have z := step _ (by omega) (by omega) run'
              rw [getElem!_pos p i lt] at big
              simp only [List.length_cons] at z
              rw [ite_eq_left big]
              omega
          · have run' : finish m p fs (i+1) b l.after xs = some s := by
              simpa only [finish,r,skip,Bool.false_eq_true,↓reduceIte,v,accept,
                big,pure_bind] using run
            have z := step _ (by omega) (by omega) run'
            rw [getElem!_pos p i lt] at big
            rw [ite_eq_right big]
            omega
        · have skip : (i == p.length) = false := beq_eq_false_iff_ne.mpr last
          simp only [r,skip,Bool.false_eq_true,↓reduceIte,accept,guard,ite_eq_right chk] at run
          contradiction

theorem recorded {g : Globe} (k : populate g p = some s) :
    s.marks.length = p.countP (fun z => z.r.length == 2) + 1 := by
  cases g with
  | mk m fs =>
    cases fs with
    | nil => simp [populate] at k
    | cons l fs =>
      by_cases q : (l::fs).length = p.length+1
      · have run : finish m p (l::fs) 0 (base m l.before) l.before [] = some s := by
          have u : (guard ((l::fs).length == p.length+1) : Option Unit) = some () := by
            simp [guard,q]
          simp only [populate,u,accept] at k
          exact k
        simpa using count _ _ _ _ _ (Nat.zero_le _) (by simpa using q) run
      · simp only [populate] at k
        have u : (guard ((l::fs).length == p.length+1) : Option Unit) = none := by
          rw [guard,ite_eq_right (fun e => q (eq_of_beq e))]
          rfl
        rw [u] at k
        contradiction

theorem exponents {n : Nat} {ds : List Nat} (h : ds ∈ dots n) : ds.length = n+1 := by
  induction n generalizing ds with
  | zero =>
    simp [dots] at h
    rcases h with rfl|rfl|rfl <;> rfl
  | succ n ih =>
    rw [dots] at h
    obtain ⟨b,_,k⟩ := List.mem_flatMap.mp h
    obtain ⟨l,t,rfl⟩ := List.mem_map.mp k
    rw [List.length_cons,ih t]

end Schedule

theorem Atlas.marks_length {w : Web} {p : Path} (A : Atlas w p) {d : List Nat}
    (k : d ∈ dots (p.countP fun z => z.r.length == 2)) : A.sheets.marks.length = d.length := by
  have t := A.checked.made
  cases h : populate A.globe p with
  | none => simp [construct,A.rendered,h] at t
  | some s =>
    simp [construct,A.rendered,h] at t
    rw [← t,Schedule.recorded h,Schedule.exponents k]

end JFlat.Disk.Spherical
