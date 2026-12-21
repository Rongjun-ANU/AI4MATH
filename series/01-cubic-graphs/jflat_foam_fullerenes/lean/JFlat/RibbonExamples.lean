/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Surface

/-! Section 6. The triples below are cyclic neighbors. The dart
(u,v) enters v from u and leaves along the next neighbor at v.
Genus means the connected orientable ribbon genus defined by
V - E + F = 2 - 2g. The interpretation by thickening and capping
a rotation system is separate from this finite calculation. -/

namespace JFlat.Ribbon

abbrev Dart := Nat × Nat
abbrev Cycles := List (List Nat)

def darts (g : Web) := g.zipIdx.flatMap fun z => (labels z.1).map (z.2,·)
def links (g : Web) := (darts g).filter fun d => d.1 < d.2

def next (g : Web) (d : Dart) : Dart :=
  let v := g[d.2]!
  (d.2, if d.1 == v.1 then v.2.1 else if d.1 == v.2.1 then v.2.2 else v.1)

def rotate {α : Type} : List α → List α
  | [] => []
  | h::t => t ++ [h]

def boundary (l : List Nat) : List Dart := l.zip (rotate l)
def routes (fs : Cycles) := fs.map boundary

inductive Reach (g : Web) (x : Dart) : Dart → Prop
  | refl : Reach g x x
  | step {u : Dart} : Reach g x u → Reach g x (next g u)

inductive FromRoot (g : Web) : Nat → Prop
  | root : FromRoot g 0
  | extend {u v : Nat} : FromRoot g u → (u,v) ∈ darts g → FromRoot g v

variable {g : Web} {x y z : Dart}

theorem Reach.trans (h : Reach g x y) (k : Reach g y z) : Reach g x z := by
  induction k with
  | refl => exact h
  | step _ ih => exact ih.step

theorem strand (x y : Dart) (l : List Dart)
    (h : (x::l).map (next g) = l ++ [y]) :
    Reach g x y ∧ ∀ z ∈ x::l, Reach g x z ∧ Reach g z y := by
  induction l generalizing x with
  | nil =>
    have e : next g x = y := List.singleton_inj.mp h
    rw [← e]
    refine ⟨.step .refl,?_⟩
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact ⟨.refl,.step .refl⟩
  | cons u l ih =>
    have m := List.cons.inj h
    have e : next g x = u := m.1
    have a : Reach g x u := e ▸ Reach.step Reach.refl
    obtain ⟨b,r⟩ := ih _ m.2
    refine ⟨a.trans b,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with eq|hz
    · subst z
      exact ⟨.refl,a.trans b⟩
    · exact ⟨a.trans (r z hz).1,(r z hz).2⟩

theorem closed_orbit {l : List Dart} (h : l.map (next g) = rotate l) (hx : x ∈ l) :
    ∀ y, y ∈ l ↔ Reach g x y := by
  have step {u} (hu : u ∈ l) : next g u ∈ l := by
    have v := List.mem_map_of_mem (f:=next g) hu
    rw [h] at v
    cases l with
    | nil => contradiction
    | cons a t =>
      simp only [rotate,List.mem_append,List.mem_singleton] at v
      exact List.mem_cons.mpr v.symm
  intro y
  constructor
  · intro hy
    cases l with
    | nil => contradiction
    | cons a t =>
      have r := (strand (g:=g) a a t h).2
      exact (r _ hx).2.trans (r _ hy).1
  · intro r
    induction r with
    | refl => exact hx
    | step _ ih => exact step ih

def connectedTest (g : Web) : List Nat → List Nat → Bool
  | seen, [] => (List.range g.length).all seen.contains
  | seen, x::xs =>
    seen.any (fun u => (darts g).contains (u,x)) && connectedTest g (x::seen) xs

theorem connected (seen order : List Nat) (h : connectedTest g seen order = true)
    (k : ∀ v ∈ seen, FromRoot g v) : ∀ v < g.length, FromRoot g v := by
  induction order generalizing seen with
  | nil =>
    rw [connectedTest] at h
    exact fun v hv => k v (List.contains_iff_mem.mp (List.all_eq_true.mp h v (List.mem_range.mpr hv)))
  | cons x xs ih =>
    rw [connectedTest,Bool.and_eq_true] at h
    obtain ⟨u,hu,edge⟩ := List.any_eq_true.mp h.1
    apply ih _ h.2
    intro v hv
    rcases List.mem_cons.mp hv with rfl|t
    · exact .extend (k u hu) (List.contains_iff_mem.mp edge)
    · exact k v t

structure Surface (g : Web) (fs : Cycles) (genus : Nat) : Prop where
  exists_root : 0 < g.length
  connected : ∀ v < g.length, FromRoot g v
  simple : (darts g).Nodup
  two_sides : ∀ d ∈ darts g, d.1 < g.length ∧ d.2 < g.length ∧ d.1 ≠ d.2 ∧ d.swap ∈ darts g
  partition : (routes fs).flatten.Perm (darts g)
  cycles : ∀ r ∈ routes fs, r ≠ [] ∧ r.map (next g) = rotate r
  cubic : (darts g).length = 3*g.length
  paired : (darts g).length = 2*(links g).length
  euler : g.length + fs.length + 2*genus = (links g).length + 2

def test (g : Web) (fs : Cycles) (genus : Nat) (order : List Nat) :=
  let ds := darts g
  let rs := routes fs
  let flat := rs.flatten
  0 < g.length && connectedTest g [0] order &&
  decide ds.Nodup &&
  ds.all (fun d => d.1 < g.length && d.2 < g.length && d.1 != d.2 && ds.contains d.swap) &&
  decide flat.Nodup && flat.all ds.contains && ds.all flat.contains &&
  rs.all (fun r => !r.isEmpty && r.map (next g) == rotate r) &&
  ds.length == 3*g.length && ds.length == 2*(links g).length &&
  g.length + fs.length + 2*genus == (links g).length + 2

variable {fs : Cycles} {genus : Nat}

theorem of_test (order : List Nat) (h : test g fs genus order = true) : Surface g fs genus := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,
    List.all_eq_true,List.contains_iff_mem,Bool.not_eq_true',List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨root,u⟩,nd⟩,m⟩,d⟩,a⟩,b⟩,r⟩,c⟩,p⟩,e⟩ := h
  refine ⟨root,connected _ _ u ?_,nd,?_,(List.perm_ext_iff_of_nodup d nd).mpr
    (fun x => ⟨a x,b x⟩),r,c,p,e⟩
  · intro v hv
    rw [List.mem_singleton.mp hv]
    exact .root
  · intro x hx
    obtain ⟨⟨⟨l,t⟩,v⟩,q⟩ := m x hx
    exact ⟨l,t,v,q⟩

theorem Surface.exhaustive (h : Surface g fs genus) (hx : x ∈ darts g) :
    ∃ l ∈ routes fs, x ∈ l ∧ (∀ y, y ∈ l ↔ Reach g x y) ∧
      ∀ r ∈ routes fs, x ∈ r → r = l := by
  obtain ⟨l,hl,u⟩ := List.mem_flatten.mp (h.partition.mem_iff.mpr hx)
  refine ⟨l,hl,u,closed_orbit (h.cycles l hl).2 u,?_⟩
  have uniq := h.partition.nodup_iff.mpr h.simple
  suffices ∀ rs : List (List Dart), rs.flatten.Nodup → l ∈ rs →
      ∀ r ∈ rs, x ∈ r → r = l from this _ uniq hl
  intro rs
  induction rs with
  | nil => simp
  | cons a t ih =>
    rw [List.flatten_cons,List.nodup_append]
    rintro ⟨_,k,n⟩ v r hr xr
    rcases List.mem_cons.mp v with rfl|rv <;> rcases List.mem_cons.mp hr with rfl|hr'
    · rfl
    · exact (n x u x (List.mem_flatten.mpr ⟨_,hr',xr⟩) rfl).elim
    · exact (n x xr x (List.mem_flatten.mpr ⟨_,rv,u⟩) rfl).elim
    · exact ih k rv _ hr' xr

def hrow (p t : Nat) : Web :=
  (List.range p).flatMap fun i =>
    [(2*i+1,2*((i+p-1)%p)+1,2*((i+p-t)%p)+1),
     (2*i,2*((i+1)%p),2*((i+t)%p))]

def kFaces : Cycles := [[0,1,2,5,4,3],[0,5,2,3,4,1],[0,3,2,1,4,5]]

theorem k33_faces : Surface (hrow 3 2) kFaces 1 :=
  of_test [1,5,3,2,4] (by decide)

def flipZero (g : Web) := rev g.head! :: g.tail

def kFlipFaces : Cycles := [[0,1,2,5,4,3,0,5,2,3,4,1,0,3,2,1,4,5]]

theorem k33_flipped : Surface (flipZero (hrow 3 2)) kFlipFaces 2 :=
  of_test [1,3,5,2,4] (by decide)

def cubeAdj : Web :=
  [(1,3,4),(0,5,2),(1,6,3),(2,7,0),(0,7,5),(4,6,1),(5,7,2),(6,4,3)]

def squares : Cycles :=
  [[0,1,5,4],[0,3,2,1],[0,4,7,3],[1,2,6,5],[2,3,7,6],[4,5,6,7]]

def cubeTorus : Cycles :=
  [[0,1,5,4,0,3,2,1,0,4,7,3],[1,2,6,5],[2,3,7,6],[4,5,6,7]]

theorem cube_before : Surface cubeAdj squares 0 :=
  of_test [1,3,4,5,2,7,6] (by decide)

theorem cube_after : Surface (flipZero cubeAdj) cubeTorus 1 :=
  of_test [1,4,3,5,2,7,6] (by decide)

def pAdj : Web := [(1,4,5),(2,6,0),(3,7,1),(4,2,8),(0,9,3),
  (0,7,8),(1,8,9),(2,9,5),(3,5,6),(4,6,7)]

def pFaces : Cycles :=
  [[0,1,2,3,8,5],[0,4,9,6,1],[0,5,7,2,1,6,8,3,4],[2,7,9,4,3],[5,8,6,9,7]]

theorem petersen_torus : Surface pAdj pFaces 1 :=
  of_test [1,4,5,2,6,9,3,7,8] (by decide)

theorem rotations : fromAdj (hrow 3 2) = k33 ∧ fromAdj (flipZero cubeAdj) = cube ∧
    fromAdj pAdj = petersen ∧ (0,5) ∈ darts pAdj ∧
    (fromAdj pAdj)[0]! = (1,2,3) ∧ (fromAdj pAdj)[5]! = (3,11,12) := by decide

theorem face_lengths :
    kFaces.map List.length = [6,6,6] ∧ kFlipFaces.map List.length = [18] ∧
    squares.map List.length = [4,4,4,4,4,4] ∧ cubeTorus.map List.length = [12,4,4,4] ∧
    pFaces.map List.length = [6,5,9,5,5] := by decide

def h3Faces : Cycles :=
  [[0,1,2,11,10,9],[0,13,4,5,6,1],[0,9,8,7,12,13],[1,6,7,8,3,2],
   [2,3,4,13,12,11],[3,8,9,10,5,4],[5,10,11,12,7,6]]

def h5Faces : Cycles :=
  [[0,1,2,7,6,5],[0,13,8,9,10,1],[0,5,4,3,12,13],[1,10,11,12,3,2],
   [2,3,4,9,8,7],[4,5,6,11,10,9],[6,7,8,13,12,11]]

set_option maxHeartbeats 1000000 in
theorem h713 : Surface (hrow 7 3) h3Faces 1 :=
  of_test [1,13,9,2,6,12,4,8,10,3,11,7,5] (by decide)

set_option maxHeartbeats 1000000 in
theorem h715 : Surface (hrow 7 5) h5Faces 1 :=
  of_test [1,13,5,2,10,12,8,4,6,3,7,11,9] (by decide)

/-- The seven hexagons meet pairwise along exactly one edge.
A face never meets its own reverse across an edge. -/
def across (r s : List Dart) := r.countP fun d => s.contains d.swap

def dualComplete (fs : Cycles) :=
  let rs := routes fs
  rs.length == 7 && decide rs.Nodup &&
  rs.all fun r => r.length == 6 && rs.all fun s => across r s == if r == s then 0 else 1

theorem dual_k7 (h : dualComplete fs = true) :
    (routes fs).length = 7 ∧ (routes fs).Nodup ∧
    ∀ r ∈ routes fs, r.length = 6 ∧
      ∀ s ∈ routes fs, across r s = if r = s then 0 else 1 := by
  simp only [dualComplete,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

set_option maxHeartbeats 1000000 in
theorem heawood_duals : dualComplete h3Faces = true ∧ dualComplete h5Faces = true := by decide

/-- Interleaved numbering 2i = a_i, 2i+1 = b_i. This map sends
a_i to a_{-i} and b_i to b_{-i-1}. -/
def mirror (v : Nat) :=
  if v%2 == 0 then 2*((7-v/2)%7) else 2*((6-v/2)%7)+1

def atVertex (f : Nat → Nat) (v : Vertex) := (f v.1,f v.2.1,f v.2.2)

theorem reverse_heawood :
    (hrow 7 3).length = 14 ∧ (hrow 7 5).length = 14 ∧
    ∀ v < 14, mirror v < 14 ∧ mirror (mirror v) = v ∧
      atVertex mirror (hrow 7 3)[v]! = turn (turn (rev (hrow 7 5)[mirror v]!)) := by
  have m : (List.range 14).all (fun v => mirror v < 14 && mirror (mirror v) == v &&
    atVertex mirror (hrow 7 3)[v]! == turn (turn (rev (hrow 7 5)[mirror v]!))) = true := by decide
  simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at m
  refine ⟨rfl,rfl,fun v hv => ?_⟩
  have k := m v (List.mem_range.mpr hv)
  exact ⟨k.1.1,k.1.2,k.2⟩

/-- Align each directed dart with the positive edge label in the same
slot of the edge-triple encoding. Check both occurrences for every
label. -/
def markedDarts (g w : Web) := (darts g).zip (w.flatMap labels)

def labelsTest (g w : Web) :=
  let ds := markedDarts g w
  g.length == w.length && ds.map Prod.fst == darts g &&
  ds.map Prod.snd == w.flatMap labels &&
  ds.all fun e => 0 < e.2 && ds.contains (e.1.swap,e.2) && (w.flatMap labels).count e.2 == 2

theorem ports {w : Web} (h : labelsTest g w = true) :
    g.length = w.length ∧ (markedDarts g w).map Prod.fst = darts g ∧
    (markedDarts g w).map Prod.snd = w.flatMap labels ∧
    ∀ e ∈ markedDarts g w, 0 < e.2 ∧ (e.1.swap,e.2) ∈ markedDarts g w ∧
      (w.flatMap labels).count e.2 = 2 := by
  simp only [labelsTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.contains_iff_mem] at h
  refine ⟨h.1.1.1,h.1.1.2,h.1.2,fun e he => ?_⟩
  have k := h.2 e he
  exact ⟨k.1.1,k.1.2,k.2⟩

/-- hSingle lists the black vertices first. Interleave a_i,b_i to
obtain the order used by the surface programs. -/
def interleave (p : Nat) (w : Web) :=
  (List.range p).flatMap fun i => [w[p+i]!,w[i]!]

set_option maxHeartbeats 1500000 in
theorem edge_names :
    labelsTest (hrow 3 2) k33 = true ∧
    labelsTest (flipZero (hrow 3 2)) (flipZero k33) = true ∧
    labelsTest (flipZero cubeAdj) cube = true ∧
    labelsTest pAdj petersen = true ∧
    labelsTest (hrow 7 3) (interleave 7 (hSingle 7 3)) = true ∧
    labelsTest (hrow 7 5) (interleave 7 (hSingle 7 5)) = true := by decide

def l1Adj : Web := [(5,8,1),(2,6,0),(3,7,1),(4,2,8),(5,9,3),
  (0,4,7),(1,8,9),(2,9,5),(3,0,6),(4,6,7)]
def k0Adj : Web := [(1,4,3),(2,5,0),(3,1,6),(0,7,2),(0,6,7),(1,7,6),(2,5,4),(3,4,5)]
def k1Adj : Web := [(1,4,6),(2,5,0),(3,1,6),(5,7,2),(0,6,7),(1,7,3),(2,0,4),(3,4,5)]

def l1Faces : Cycles :=
  [[0,5,4,9,6,1],[0,8,6,9,7,5],[0,1,2,3,8],[1,6,8,3,4,5,7,2],[2,7,9,4,3]]
def k0Faces : Cycles :=
  [[0,1,2,6,5,1,0,4,6,2,3],[0,3,7,4],[1,5,7,3,2],[4,7,5,6]]
def k1Faces : Cycles :=
  [[0,1,2,6],[0,4,6,2,3,5,1],[0,6,4,7,5,3,7,4],[1,5,7,3,2]]

theorem petersen_l1 : Surface l1Adj l1Faces 1 :=
  of_test [5,8,1,4,7,3,6,2,9] (by decide)
theorem petersen_k0 : Surface k0Adj k0Faces 1 :=
  of_test [1,4,3,2,5,6,7] (by decide)
theorem petersen_k1 : Surface k1Adj k1Faces 1 :=
  of_test [1,4,6,2,5,7,3] (by decide)

/-- In the I-H corner the two replacement vertices were appended
after the eight surviving vertices. -/
def restore (w : Web) : Web := [8,0,1,2,3,9,4,5,6,7].map fun i => w[i]!

def cornerLabels :=
  match corners petersen 3 with
  | some (ws,ps) =>
    ws.size == 4 && ps == #[1,2,11,12] && ws[0]! == petersen &&
    labelsTest l1Adj (restore ws[1]!) && labelsTest k0Adj ws[2]! && labelsTest k1Adj ws[3]!
  | none => false

set_option maxHeartbeats 1200000 in
theorem corner_labels : cornerLabels = true := by decide +kernel

/-- The line of index i is the translate of {0,1,t} incident to b_i.
Points have even vertex number. -/
def line (t i : Nat) := [i,(i+1)%7,(i+t)%7]

def fano (t : Nat) :=
  let xs := List.range 7
  xs.all fun i =>
    labels (hrow 7 t)[2*i+1]! == (line t i).map (2*·) &&
    decide (line t i).Nodup && (line t i).all xs.contains &&
    xs.all fun j =>
      let n := if i == j then 3 else 1
      xs.countP (fun a => (line t a).contains i && (line t a).contains j) == n &&
      (line t i).countP (line t j).contains == n

theorem fano_incidence {t : Nat} (h : fano t = true) (i : Nat) (hi : i < 7) :
    labels (hrow 7 t)[2*i+1]! = (line t i).map (2*·) ∧ (line t i).Nodup ∧
    (∀ x ∈ line t i, x < 7) ∧
    ∀ j < 7, (List.range 7).countP (fun a => (line t a).contains i && (line t a).contains j)
      = (if i = j then 3 else 1) ∧
      (line t i).countP (line t j).contains = (if i = j then 3 else 1) := by
  simp only [fano,List.all_eq_true,Bool.and_eq_true,List.contains_iff_mem,List.mem_range,
    decide_eq_true_eq,beq_iff_eq] at h
  have m := h i hi
  exact ⟨m.1.1.1,m.1.1.2,m.1.2,m.2⟩

set_option maxHeartbeats 1000000 in
theorem fano_lines : fano 3 = true ∧ fano 5 = true := by decide

end JFlat.Ribbon
