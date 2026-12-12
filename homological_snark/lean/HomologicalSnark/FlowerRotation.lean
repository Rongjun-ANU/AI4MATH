import Std

/-! A uniform orientable two-face rotation of the Flower graph. The three centre darts
point along the spokes. At each outer vertex S, I and O point along its spoke, its
incoming link and its outgoing link. The seam interchanges c and d.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerRotation

inductive Port where
  | aB | aC | aD | sB | iB | oB | sC | iC | oC | sD | iD | oD
  deriving DecidableEq
open Port

abbrev Petal (n : Nat) := Fin (n+1)
abbrev Dart (n : Nat) := Petal n × Port

def next (i : Petal n) : Petal n :=
  if h : i.val = n then 0 else ⟨i.val+1,by have bound : i.val < n+1 := i.isLt; omega⟩
private def prev (i : Petal n) : Petal n :=
  if i.val = 0 then Fin.last n else ⟨i.val-1,by have := i.isLt; omega⟩

private theorem next_zero (i : Petal n) : (next i).val = 0 ↔ i.val = n := by
  unfold next; split <;> simp_all
private theorem prev_last (i : Petal n) : (prev i).val = n ↔ i.val = 0 := by
  unfold prev; split <;> simp_all
  have := i.isLt; omega
private theorem next_prev (i : Petal n) : next (prev i) = i := by
  apply Fin.ext
  by_cases h : i.val = 0
  · simp [prev,h,next]
  · have hh : i.val-1 ≠ n := by have bound := i.isLt; omega
    simp [prev,h,next,hh]; omega
private theorem prev_next (i : Petal n) : prev (next i) = i := by
  apply Fin.ext; unfold prev next; split <;> split <;> simp_all <;> omega
private theorem next_cast (i : Fin n) : next i.castSucc = i.succ := by
  apply Fin.ext; simp [next, Nat.ne_of_lt i.isLt]
private theorem prev_succ (i : Fin n) : prev i.succ = i.castSucc := by
  apply Fin.ext; simp [prev]

/-- The opposite dart of each edge of the graph. -/
def mate : Dart n → Dart n
  | (i,.aB) => (i,.sB) | (i,.sB) => (i,.aB)
  | (i,.aC) => (i,.sC) | (i,.sC) => (i,.aC)
  | (i,.aD) => (i,.sD) | (i,.sD) => (i,.aD)
  | (i,.oB) => (next i,.iB) | (i,.iB) => (prev i,.oB)
  | (i,.oC) => (next i,if i.val = n then .iD else .iC)
  | (i,.oD) => (next i,if i.val = n then .iC else .iD)
  | (i,.iC) => (prev i,if i.val = 0 then .oD else .oC)
  | (i,.iD) => (prev i,if i.val = 0 then .oC else .oD)

theorem edge_pairing (d : Dart n) : mate (mate d) = d ∧ mate d ≠ d := by
  obtain ⟨i,t⟩ := d
  cases t <;> by_cases z : i.val = 0 <;> by_cases last : i.val = n <;>
    simp (disch := assumption) only [mate,next_zero,prev_last,prev_next,next_prev,ite_eq_left,ite_eq_right,
      true_and] <;> (intro h; have ports := congrArg Prod.snd h; contradiction)

/-- The chosen cyclic order at each of the four vertices of one petal. -/
def turn : Port → Port
  | .aB => .aC | .aC => .aD | .aD => .aB
  | .sB => .iB | .iB => .oB | .oB => .sB
  | .sC => .oC | .oC => .iC | .iC => .sC
  | .sD => .iD | .iD => .oD | .oD => .sD

theorem vertex_rotation (t : Port) : turn (turn (turn t)) = t ∧ turn t ≠ t := by cases t <;> decide

def faceStep (d : Dart n) : Dart n := ((mate d).1,turn (mate d).2)

/-- Quotient by successive darts of a facial walk. The two permutations are the
usual orientable rotation-system description of a cellular embedding. -/
def Face (n : Nat) := Quot (fun a b : Dart n => faceStep a = b)
def face (i : Petal n) (t : Port) : Face n := Quot.mk _ (i,t)

private theorem step (i : Petal n) (t : Port) :
    face i t = face (faceStep (i,t)).1 (faceStep (i,t)).2 := Quot.sound rfl

private theorem on_line {n : Nat} (f : Petal n → α)
    (h : ∀ i : Fin n, f i.castSucc = f i.succ) (j : Petal n) : f j = f 0 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => exact (h i).symm.trans ih

/-- Only the forward b-links lie in the short face of the chosen rotation. -/
def onB {n : Nat} : Face n → Bool := by
  have constant : ∀ d : Dart n, (d.2 == oB) = ((faceStep d).2 == oB) := by
    rintro ⟨i,t⟩
    cases t <;> by_cases z : i.val = 0 <;> by_cases last : i.val = n <;>
      simp (disch := assumption) only [faceStep,mate,turn,ite_eq_left,ite_eq_right] <;> rfl
  exact Quot.lift (fun d : Dart n => d.2 == oB) (by rintro a b rfl; exact constant a)

private theorem different {n} : face (0 : Petal n) oB ≠ face (0 : Petal n) aB := by
  intro eq
  have impossible := congrArg onB eq
  contradiction

/-- Exactly two facial walks for every number n+1 of petals. One is the b-strand cycle. -/
theorem two_faces (n : Nat) :
    face (0 : Petal n) oB ≠ face (0 : Petal n) aB ∧
    ∀ f : Face n, f = face (0 : Petal n) oB ∨ f = face (0 : Petal n) aB := by
  let g := @face n
  have ab (i : Petal n) : g i aB = g i iB := step i aB
  have ac (i : Petal n) : g i aC = g i oC := step i aC
  have ad (i : Petal n) : g i aD = g i iD := step i aD
  have sb (i : Petal n) : g i sB = g i aC := step i sB
  have sc (i : Petal n) : g i sC = g i aD := step i sC
  have sd (i : Petal n) : g i sD = g i aB := step i sD
  have ib (i : Petal n) : g i iB = g (prev i) sB := step i iB
  have ob (i : Petal n) : g i oB = g (next i) oB := step i oB
  have od_line := on_line (fun i : Petal n => g i oD) (by
    intro i
    simpa [g,faceStep,mate,turn,Nat.ne_of_lt i.isLt,next_cast] using step i.castSucc oD)
  have od_join : g (Fin.last n) oD = g 0 sC := by
    simpa [g,faceStep,mate,turn,next] using step (Fin.last n) oD
  have od (i : Petal n) : g i oD = g 0 sC := (od_line i).trans ((od_line _).symm.trans od_join)
  have ic_line := on_line (fun i : Petal n => g i iC) (by
    intro i
    symm
    simpa [g,faceStep,mate,turn,prev_succ] using step i.succ iC)
  have ic_join : g 0 iC = g (Fin.last n) sD := by
    simpa [g,faceStep,mate,turn,prev] using step (0 : Petal n) iC
  have ic (i : Petal n) : g i iC = g (Fin.last n) sD := (ic_line i).trans ic_join
  have oc (i : Petal n) : g i oC = g (next i) sC := by
    by_cases h : i.val = n
    · have eq : i = Fin.last n := Fin.ext h
      subst i
      apply Eq.trans (b := g 0 oD)
      · simpa [g,faceStep,mate,turn,next] using step (Fin.last n) oC
      · simpa [next] using od 0
    · simpa [g,faceStep,mate,turn,h] using step i oC
  have id' (i : Petal n) : g i iD = g (prev i) sD := by
    by_cases h : i.val = 0
    · have eq : i = 0 := Fin.ext h
      subst i
      apply Eq.trans (b := g (Fin.last n) iC)
      · simpa [g,faceStep,mate,turn,prev] using step (0 : Petal n) iD
      · exact ic _
    · simpa [g,faceStep,mate,turn,h] using step i iD
  have ring (i : Petal n) : g i aB = g (prev i) aB := by
    calc g i aB = g i iB := ab i
         _ = g (prev i) sB := ib i
         _ = g (prev i) aC := sb _
         _ = g (prev i) oC := ac _
         _ = g i sC := by rw [oc,next_prev]
         _ = g i aD := sc i
         _ = g i iD := ad i
         _ = g (prev i) sD := id' i
         _ = g (prev i) aB := sd _
  have root := on_line (fun i : Petal n => g i aB) (fun i => by simpa only [prev_succ] using (ring i.succ).symm)
  have minor := on_line (fun i : Petal n => g i oB) (fun i => by simpa only [next_cast] using ob i.castSucc)
  have central (i : Petal n) : g i sC = g 0 aB :=
    (sc i).trans ((ad i).trans ((id' i).trans ((sd _).trans (root _))))
  have upper (i : Petal n) : g i aC = g 0 aB := (ac i).trans ((oc i).trans (central _))
  refine ⟨different,?_⟩
  intro f
  induction f using Quot.ind with
  | _ d =>
    obtain ⟨i,t⟩ := d
    change g i t = g 0 oB ∨ g i t = g 0 aB
    cases t with
    | oB => exact Or.inl (minor i)
    | aB => exact Or.inr (root i)
    | aC => exact Or.inr (upper i)
    | aD => exact Or.inr ((sc i).symm.trans (central i))
    | sB => exact Or.inr ((sb i).trans (upper i))
    | iB => exact Or.inr ((ab i).symm.trans (root i))
    | sC => exact Or.inr (central i)
    | iC => exact Or.inr ((ic i).trans ((sd _).trans (root _)))
    | oC => exact Or.inr ((oc i).trans (central _))
    | sD => exact Or.inr ((sd i).trans (root i))
    | iD => exact Or.inr ((id' i).trans ((sd _).trans (root _)))
    | oD => exact Or.inr ((od i).trans (central _))

/-- The Euler genus bound for an arbitrary orientable rotation and its two-face
attainment by the explicit rotation above, on k = n+1 petals. -/
theorem maximum_genus_rotation (n : Nat) :
    (∀ g f : Nat, 0 < f → 2*g + f = 2*(n+1)+2 → g ≤ n+1) ∧
    ∃ a b : Face n, a ≠ b ∧ ∀ f : Face n, f = a ∨ f = b :=
  ⟨by intro g f pos euler; omega,⟨_,_,two_faces n⟩⟩

end HomologicalSnark.FlowerRotation
