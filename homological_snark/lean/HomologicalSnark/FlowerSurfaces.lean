import HomologicalSnark.FlowerHomology

/-! Signed edge-side gluings for all Flower graphs. A corner identifies one side of
each consecutive pair of incident edges. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerCells.Signed
open Cellular

abbrev Index (n : Nat) := Fin (n+1)
inductive Kind where | linkB | linkC | linkD | spokeB | spokeC | spokeD
inductive Site where | centre | b | c | d
abbrev Edge (n : Nat) := Index n × Kind
abbrev Flag (n : Nat) := Edge n × Bool
/-- Each end of an edge may exchange its two local sides independently. -/
abbrev Choices (n : Nat) := Index n → Site → Fin 3 → Bool

private def edgeSide (i : Index n) (k : Kind) : Side (Flag n) := (((i,k),false),((i,k),true))
private def rawPetal (i : Index n) : Petal (Flag n) where
  link := ⟨edgeSide i .linkB,edgeSide i .linkC,edgeSide i .linkD⟩
  spoke := ⟨edgeSide i .spokeB,edgeSide i .spokeC,edgeSide i .spokeD⟩

private def previous (i : Index n) : Sides (Flag n) :=
  if i.val = 0 then (rawPetal (Fin.last n)).link.swap
  else (rawPetal (n := n) ⟨i.val-1,by have := i.isLt; omega⟩).link

private structure Three (F : Type) where
  a : Side F
  b : Side F
  c : Side F

private def star (i : Index n) : Site → Three (Flag n)
  | .centre => ⟨(rawPetal i).spoke.b,(rawPetal i).spoke.c,(rawPetal i).spoke.d⟩
  | .b => ⟨(previous i).b,(rawPetal i).link.b,(rawPetal i).spoke.b⟩
  | .c => ⟨(previous i).c,(rawPetal i).link.c,(rawPetal i).spoke.c⟩
  | .d => ⟨(previous i).d,(rawPetal i).link.d,(rawPetal i).spoke.d⟩

private def orient (q : Side F) (flip : Bool) : Side F := if flip then (q.2,q.1) else q
private def oriented (θ : Choices n) (i : Index n) (v : Site) : Three (Flag n) :=
  let t := star i v
  ⟨orient t.a (θ i v 0),orient t.b (θ i v 1),orient t.c (θ i v 2)⟩

/-- Going around the vertex disk identifies the end of each local edge side with
the beginning of the next. The face walks are the resulting equivalence classes. -/
inductive Corner (θ : Choices n) : Flag n → Flag n → Prop
  | ab (i : Index n) (v : Site) : Corner θ (oriented θ i v).a.2 (oriented θ i v).b.1
  | bc (i : Index n) (v : Site) : Corner θ (oriented θ i v).b.2 (oriented θ i v).c.1
  | ca (i : Index n) (v : Site) : Corner θ (oriented θ i v).c.2 (oriented θ i v).a.1

abbrev Face (θ : Choices n) := Quot (Corner θ)
private def label (θ : Choices n) (f : Flag n) : Face θ := Quot.mk _ f
private def mapSide (f : F → E) (p : Side F) : Side E := (f p.1,f p.2)
private def mapSides (f : F → E) (p : Sides F) : Sides E := ⟨mapSide f p.b,mapSide f p.c,mapSide f p.d⟩
private def petal (θ : Choices n) (i : Index n) : Petal (Face θ) :=
  ⟨mapSides (label θ) (rawPetal i).link,mapSides (label θ) (rawPetal i).spoke⟩

private theorem at_vertex (θ : Choices n) (i : Index n) (v : Site) :
    Triangle (mapSide (label θ) (star i v).a) (mapSide (label θ) (star i v).b)
      (mapSide (label θ) (star i v).c) := by
  let o := oriented θ i v
  have ab : label θ o.a.2 = label θ o.b.1 := Quot.sound (Corner.ab i v)
  have bc : label θ o.b.2 = label θ o.c.1 := Quot.sound (Corner.bc i v)
  have ca : label θ o.c.2 = label θ o.a.1 := Quot.sound (Corner.ca i v)
  have part (q : Side (Flag n)) (flip : Bool) (z : Face θ)
      (h : label θ (orient q flip).2 = z) :
      SameSide (mapSide (label θ) q) (label θ (orient q flip).1,z) := by
    subst z
    cases flip
    · exact .inl rfl
    · exact .inr rfl
  exact ⟨label θ o.a.1,label θ o.b.1,label θ o.c.1,part _ _ _ ab,part _ _ _ bc,part _ _ _ ca⟩

private theorem corners (θ : Choices n) (i : Index n) :
    Corners (mapSides (label θ) (previous i)) (petal θ i) :=
  ⟨at_vertex θ i .centre,at_vertex θ i .b,at_vertex θ i .c,at_vertex θ i .d⟩

private theorem glued_ofFn (n : Nat) (ps : Fin (n+1) → Petal F) (start finish : Sides F)
    (first : Corners start (ps 0))
    (adj : ∀ j : Fin n, Corners (ps j.castSucc).link (ps j.succ))
    (last : (ps (Fin.last n)).link = finish) : Glued start (List.ofFn ps) finish := by
  induction n generalizing start finish with
  | zero =>
    rw [List.ofFn_succ]
    exact ⟨first,last⟩
  | succ n ih =>
    rw [List.ofFn_succ]
    exact ⟨first,ih (fun i => ps i.succ) (ps 0).link finish (adj 0) (fun i => adj i.succ) last⟩

/-- All faces are constructed from the six edges per petal. The only strand
exchange is between c and d on the last-to-first seam. -/
def faceMap (θ : Choices n) : FaceMap (n+1) (Face θ) where
  petals := List.ofFn (petal θ)
  count := List.length_ofFn
  start := mapSides (label θ) (rawPetal (Fin.last n)).link.swap
  vertices := by
    apply glued_ofFn
    · exact corners θ 0
    · intro j
      have eq : previous j.succ = (rawPetal (n := n) j.castSucc).link := by
        simp [previous,Fin.val_succ]
        rfl
      rw [← show mapSides (label θ) (rawPetal j.castSucc).link = (petal θ j.castSucc).link from rfl,← eq]
      exact corners θ j.succ
    · rfl
  covers f := by
    induction f using Quot.ind with
    | _ t =>
      obtain ⟨⟨i,k⟩,b⟩ := t
      refine ⟨petal θ i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
      cases k <;> cases b <;> simp [Petal.labels,petal,mapSides,mapSide,rawPetal,edgeSide,label]

theorem flower_signed_obstruction (θ : Choices n) (large : 5 ≤ n+1) (odd : (n+1)%2 = 1)
    (a b c : Face θ) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ¬ HasSumFreeImage (faceMap θ) := flower_cellular_obstruction (faceMap θ) large odd a b c ab ac bc

end HomologicalSnark.FlowerCells.Signed
