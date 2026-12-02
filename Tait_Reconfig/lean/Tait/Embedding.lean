import Tait.SeedThreshold

namespace Tait.Cyclic.Embedding

/-- In an oriented rotation system a face crosses one edge, then turns to the
next port at its other endpoint. The next outgoing dart is already given here. -/
def Follows (g : Net V) (d e : Dart V) :=
  (d,(e.1,prev e.2)) ∈ g.es ∨ ((e.1,prev e.2),d) ∈ g.es

instance [DecidableEq V] (g : Net V) (d e : Dart V) : Decidable (Follows g d e) :=
  inferInstanceAs (Decidable (_ ∨ _))

inductive Trace (g : Net V) : Dart V → List (Dart V) → Dart V → Prop
  | nil (a) : Trace g a [] a
  | step {a b endD xs} (link : Follows g a b) (rest : Trace g b xs endD) : Trace g a (a::xs) endD

def Face (g : Net V) (ds : List (Dart V)) := ds ≠ [] ∧ ∃ a, Trace g a ds a

/-- The faces of the orientable cellular map are exactly the nonempty face
walks partitioning all darts. Euler characteristic two is the genus-zero
condition for a connected orientable rotation system. -/
structure Drawing (g : Net V) where
  faces : List (List (Dart V))
  walks : ∀ f∈faces, Face g f
  cover : faces.flatten.Perm (g.vs.flatMap fun v => ports.map (v,·))
  euler : g.vs.length + faces.length = g.es.length + 2

def before (d : Dart V) : Dart (Dart V) := ((d.1,prev d.2),1)
def across (d : Dart V) : Dart (Dart V) := (d,0)
def block (d : Dart V) := [before d,across d]
def center (v : V) : List (Dart (Dart V)) := [((v,0),2),((v,2),2),((v,1),2)]

@[simp] private theorem p0 : prev 0 = 2 := by decide
@[simp] private theorem p1 : prev 1 = 0 := by decide
@[simp] private theorem p2 : prev 2 = 1 := by decide
@[simp] private theorem n0 : next 0 = 1 := by decide
@[simp] private theorem n1 : next 1 = 2 := by decide
@[simp] private theorem n2 : next 2 = 0 := by decide

private theorem hasRim (g : Net V) (v : V) (i : Port) : rim v i ∈ (truncated g).es :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,g.complete _,List.mem_map.mpr ⟨i,(by decide : ∀ j,j ∈ ports) i,rfl⟩⟩)

private theorem inside (g : Net V) (d : Dart V) : Follows (truncated g) (before d) (across d) := by
  have h := hasRim g d.1 (prev d.2)
  have inv : ∀ i : Port,next (prev i)=i := by decide
  rcases d with ⟨v,i⟩
  exact Or.inl (by simpa [rim,before,across,inv] using h)

private theorem outside (g : Net V) (d e : Dart V) (h : Follows g d e) :
    Follows (truncated g) (across d) (before e) := by
  rcases h with h|h
  · exact .inl (List.mem_append_left _ (List.mem_map.mpr ⟨_,h,by simp [oldEdge,across,before]⟩))
  · exact .inr (List.mem_append_left _ (List.mem_map.mpr ⟨_,h,by simp [oldEdge,across,before]⟩))

private theorem expandTrace {g : Net V} {a z ds} (p : Trace g a ds z) :
    Trace (truncated g) (before a) (ds.flatMap block) (before z) := by
  induction p with
  | nil => exact .nil _
  | step link _ ih => exact .step (inside _ _) (.step (outside _ _ _ link) ih)

private theorem expandFace (g : Net V) (ds : List (Dart V)) (p : Face g ds) : Face (truncated g) (ds.flatMap block) := by
  obtain ⟨ne,a,h⟩ := p
  exact ⟨by cases ds <;> simp_all [block],_,expandTrace h⟩

private theorem centerFace (g : Net V) (v : V) : Face (truncated g) (center v) := by
  refine ⟨by simp [center],((v,0),2),?_⟩
  have one : Follows (truncated g) ((v,0),2) ((v,2),2) := Or.inr (by simpa [rim] using hasRim g v 2)
  have two : Follows (truncated g) ((v,2),2) ((v,1),2) := Or.inr (by simpa [rim] using hasRim g v 1)
  have three : Follows (truncated g) ((v,1),2) ((v,0),2) := Or.inr (by simpa [rim] using hasRim g v 0)
  exact .step one (.step two (.step three (.nil _)))

private theorem combine (xs : List α) (f g : α → List β) :
    ((xs.flatMap f)++(xs.flatMap g)).Perm (xs.flatMap (fun x => f x ++ g x)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    have turn := ((List.perm_append_comm (l₁ := xs.flatMap f) (l₂ := g x)).append_right (xs.flatMap g)).append_left (f x)
    exact (show (f x ++ (xs.flatMap f ++ (g x ++ xs.flatMap g))).Perm (f x ++ (g x ++ (xs.flatMap f ++ xs.flatMap g))) by
      simpa [List.append_assoc] using turn).trans ((ih.append_left (g x)).append_left (f x))

private theorem perm_blocks {a b : List α} (p : a.Perm b) (f : α → List β) : (a.flatMap f).Perm (b.flatMap f) := by
  induction p with
  | nil => exact .nil
  | cons x _ ih => exact ih.append_left _
  | swap => simp only [List.flatMap_cons]; simpa [List.append_assoc] using (List.perm_append_comm.append_right _)
  | trans _ _ ih jh => exact ih.trans jh

def subdivide (g : Net V) (m : Drawing g) : Drawing (truncated g) where
  faces := m.faces.map (List.flatMap block) ++ g.vs.map center
  walks := by
    intro fs hit
    rcases List.mem_append.mp hit with h|h
    · obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp h; exact expandFace g _ (m.walks _ hd)
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h; exact centerFace g _
  cover := by
    let A := fun v : V => (ports.map (v,·)).flatMap block
    let B := fun v : V => (ports.map (v,·)).flatMap (fun d => ports.map (d,·))
    have p := perm_blocks m.cover block
    have eq (fs : List (List (Dart V))) : (fs.map (List.flatMap block)).flatten = fs.flatten.flatMap block := by
      induction fs with | nil => rfl | cons x xs ih => simp [ih]
    rw [List.flatten_append,eq]
    have l (v : V) : (A v ++ center v).Perm (B v) := by
      let a : List (Port × Port) := [(2,1),(0,0),(0,1),(1,0),(1,1),(2,0),(0,2),(2,2),(1,2)]
      let b : List (Port × Port) := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
      have h : a.Perm b := by decide
      simpa [A,B,ports,block,before,across,center,a,b] using h.map (fun (i,j) => ((v,i),j))
    have byVertex (vs : List V) : (vs.flatMap (fun v => A v ++ center v)).Perm (vs.flatMap B) := by
      induction vs with | nil => exact .nil | cons v vs ih => exact (l v).append ih
    rw [List.flatMap_assoc] at p
    change ((m.faces.flatten.flatMap block) ++ (g.vs.flatMap center)).Perm
      ((g.vs.flatMap (fun v => ports.map (v,·))).flatMap (fun d => ports.map (d,·)))
    rw [List.flatMap_assoc]
    exact (p.append_right _).trans ((combine g.vs A center).trans (byVertex g.vs))
  euler := by
    rw [trunc_vertex_count,List.length_append,List.length_map,List.length_map]
    have count (vs : List V) : (vs.flatMap fun v => ports.map (rim v)).length = 3*vs.length := by
      induction vs with | nil => rfl | cons x xs ih => simp [ports] at ih ⊢; omega
    change _ = (g.es.map oldEdge ++ g.vs.flatMap (fun v => ports.map (rim v))).length + 2
    rw [List.length_append,List.length_map,count]
    have := m.euler; omega

private def checkFrom [DecidableEq V] (g : Net V) (first cur : Dart V) : List (Dart V) → Bool
  | [] => decide (Follows g cur first)
  | a::as => decide (Follows g cur a) && checkFrom g first a as

private theorem readTrace [DecidableEq V] (g : Net V) (first cur : Dart V) (ds : List (Dart V))
    (h : checkFrom g first cur ds=true) : Trace g cur (cur::ds) first := by
  induction ds generalizing cur with
  | nil => exact .step (of_decide_eq_true h) (.nil _)
  | cons x xs ih => exact .step (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1) (ih x (Bool.and_eq_true_iff.mp h).2)

private def faceOK [DecidableEq V] (g : Net V) : List (Dart V) → Bool
  | [] => false
  | v::vs => checkFrom g v v vs

def seedFaces : List (List (Dart Seed.Vertex)) :=
  [[(0,0),(22,2),(25,1),(19,2),(16,1)],
   [(0,1),(10,2),(13,1),(26,2),(22,1)],
   [(0,2),(16,2),(20,1),(14,2),(10,1)],
   [(1,0),(17,2),(19,1),(25,2),(23,1)],
   [(1,1),(4,2),(8,1),(21,2),(17,1)],
   [(1,2),(23,2),(27,1),(7,2),(4,1)],
   [(2,0),(24,2),(26,1),(13,2),(11,1)],
   [(2,1),(5,2),(7,1),(27,2),(24,1)],
   [(2,2),(11,2),(15,1),(9,2),(5,1)],
   [(3,0),(12,2),(14,1),(20,2),(18,1)],
   [(3,1),(6,2),(9,1),(15,2),(12,1)],
   [(3,2),(18,2),(21,1),(8,2),(6,1)],
   [(4,0),(7,0),(5,0),(9,0),(6,0),(8,0)],
   [(10,0),(14,0),(12,0),(15,0),(11,0),(13,0)],
   [(16,0),(19,0),(17,0),(21,0),(18,0),(20,0)],
   [(22,0),(26,0),(24,0),(27,0),(23,0),(25,0)]]

def seedDrawing : Drawing Seed.c28Net where
  faces := seedFaces
  walks := by
    have h : seedFaces.all (faceOK Seed.c28Net) = true := by decide +kernel
    intro f hf; have hx := List.all_eq_true.mp h f hf
    cases f with
    | nil => contradiction
    | cons v vs => exact ⟨by simp,v,readTrace _ _ _ _ hx⟩
  cover := by decide +kernel
  euler := by decide +kernel

def drawing (r : Nat) : Drawing (iterate Seed.c28Net r) :=
  match r with | 0 => seedDrawing | n+1 => subdivide _ (drawing n)

/-- Corollary 2.3 on the explicit sphere rotation system and the actual iterates. -/
theorem linear_family (r : Nat) : Nonempty (Drawing (iterate Seed.c28Net r)) ∧
    ThreeVertex (iterate Seed.c28Net r).es ∧ (iterate Seed.c28Net r).vs.length = 28*3^r ∧
    Both (iterate Seed.c28Net r) (6*3^r) ∧ 14*(6*3^r)=3*(iterate Seed.c28Net r).vs.length ∧
    (0<r → LeastAt (cyclicAt (iterate Seed.c28Net r)) 3) := by
  refine ⟨⟨drawing r⟩,Seed.vertex_connectivity r,Seed.order r,Seed.linear_thresholds r,?_,?_⟩
  · rw [Seed.order]; omega
  · cases r with | zero => omega | succ n => exact fun _ => Seed.cyclic_connectivity n

end Tait.Cyclic.Embedding
