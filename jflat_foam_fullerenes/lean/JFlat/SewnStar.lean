/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnScreen
import JFlat.RadialModel

/-! Combinatorial links in the triangulated slab. Vertex names are
    injective on the checked complex. The extra direction labelled
    zero at a boundary vertex completes its three outgoing arms by
    the product collar. Interior vertices use no extra direction. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
open Rays

def number (p : Node) := p.h * 64 + p.id + 1
def pool (S : List Cell) := (S.flatMap nodes).eraseDups
def spoke (p q : Node) := if number p ≤ number q then (p,q) else (q,p)
def sides (A : Cell) := [spoke A.p A.q,spoke A.q A.r,spoke A.r A.p]
def bars (S : List Cell) := (S.flatMap sides).eraseDups
def atVertex (S : List Cell) (p : Node) := S.filter fun A => (nodes A).contains p
def atBar (S : List Cell) (e : Node × Node) := S.filter fun A => pair A e.1 e.2

def directionPair (p : Node) (A : Cell) :=
  if p == A.p then (number A.q,number A.r)
  else if p == A.q then (number A.r,number A.p)
  else (number A.p,number A.q)

def border (p : Node) := p.h == 0 || p.h == 6

def arms (p : Node) (L : List Cell) :=
  if border p then ((L.flatMap nodes).eraseDups.filter fun q => q != p && q.h == p.h)
  else []

def graphAt (p : Node) (L : List Cell) : Germ.Graph :=
  L.map (directionPair p) ++ (arms p L).map fun q => (0,number q)

def centerNode (a : Input) (j : Nat) :=
  let w := graph a j false
  middle w (outerRing w a.mark).length

def shape (j : Nat) (z p : Node) : Spherical.Link :=
  if p == z then
    if j == 0 then .tetra else if j == 2 then .regular else .seam
  else .seam

def triple (A : Cell) := (number A.p,number A.q,number A.r)

def named (S : List Cell) :=
  decide (pool S |>.map number).Nodup && decide (S.map triple).Nodup &&
  ((S.all fun A => A.p.h == A.q.h || A.p.h == A.r.h || A.q.h == A.r.h) &&
    (S.all fun A => S.all fun B => !(nodes A).all (nodes B).contains || A == B))

def sharp (a : Input) (j : Nat) (L : List Cell) :=
  L.all fun A => L.all fun B => key a j A.owner == key a j B.owner

def vertexCheck (a : Input) (j : Nat) (z p : Node) (L : List Cell) :=
  let g := graphAt p L
  let r := shape j z p
  ((arms p L).length == if border p then 3 else 0) &&
    (g.all fun e => e.1 != e.2) &&
    decide (Germ.scan (Germ.ends g).eraseDups g = some r) &&
    (sharp a j L == decide (r = .regular))

def barCheck (a : Input) (j : Nat) (e : Node × Node) (L : List Cell) :=
  let b := border e.1 && e.1.h == e.2.h
  number e.1 < number e.2 && (L.length == 1 || L.length == 2 || L.length == 3) &&
    ((L.length == 1) == b) && (sharp a j L == (L.length != 3))

def step (r : List (Nat × Nat)) (s t : Slot) :=
  s == t || (!s.1 && t.1 && r.contains (s.2,t.2)) || (s.1 && !t.1 && r.contains (t.2,s.2))

def keyCheck (a : Input) (j : Nat) :=
  let U := slots a j
  let r := routes a j
  U.all fun s => U.all fun t =>
    key a j s != key a j t || step r s t || U.any fun v => step r s v && step r v t

def stars (a : Input) (j : Nat) :=
  let S := scene a j
  let z := centerNode a j
  named S && keyCheck a j && (pool S).contains z &&
    ((pool S).all fun p => vertexCheck a j z p (atVertex S p)) &&
    (bars S).all fun e => barCheck a j e (atBar S e)

variable {a : Input} {j : Nat} {s t : Slot} {p q : Node} {S : List Cell}

theorem number_inj (h : named S = true) (hp : p ∈ pool S) (hq : q ∈ pool S)
    (e : number p = number q) : p = q :=
  List.inj_on_of_nodup_map (of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1) hp hq e

theorem no_duplicates (h : named S = true) : S.Nodup :=
  List.Nodup.of_map triple (of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2)

theorem step_sound (h : step (routes a j) s t = true) : Related a j s t := by
  obtain ⟨o,x⟩ := s
  obtain ⟨k,y⟩ := t
  cases o <;> cases k <;> simp [step] at h
  · rw [h]; exact .refl _
  · exact .rel _ _ (.thru _ _ h)
  · exact .symm _ _ (.rel _ _ (.thru _ _ h))
  · rw [h]; exact .refl _

theorem key_sound (h : keyCheck a j = true) (hs : Present a j s) (ht : Present a j t)
    (eq : key a j s = key a j t) : Related a j s t := by
  have c := List.all_eq_true.mp (List.all_eq_true.mp h s (slot_iff.mpr hs)) t (slot_iff.mpr ht)
  rcases Bool.or_eq_true_iff.mp c with m|m
  · rcases Bool.or_eq_true_iff.mp m with e|v
    · exact False.elim (bne_iff_ne.mp e eq)
    · exact step_sound v
  · obtain ⟨_,_,v⟩ := List.any_eq_true.mp m
    obtain ⟨r,k⟩ := Bool.and_eq_true_iff.mp v
    exact .trans _ _ _ (step_sound r) (step_sound k)

theorem link_checked {z : Node} {L : List Cell} (v : vertexCheck a j z p L = true) :
    (arms p L).length = (if border p then 3 else 0) ∧
    Germ.Model (graphAt p L) (shape j z p) ∧
    (sharp a j L = true ↔ shape j z p = .regular) := by
  obtain ⟨u,h⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨u,k⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp u
  have z := Radial.VertexLink.classify (fun e m => bne_iff_ne.mp (List.all_eq_true.mp y e m))
    (of_decide_eq_true k)
  exact ⟨eq_of_beq x,z,by rw [eq_of_beq h,decide_eq_true_eq]⟩

theorem stars_named (h : stars a j = true) : named (scene a j) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1).1

theorem stars_key (h : stars a j = true) : keyCheck a j = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1).2

theorem stars_center (h : stars a j = true) : centerNode a j ∈ pool (scene a j) :=
  List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2

theorem star_at (h : stars a j = true) (hp : p ∈ pool (scene a j)) :
    vertexCheck a j (centerNode a j) p (atVertex (scene a j) p) = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 p hp

theorem bar_at (h : stars a j = true) {e : Node × Node} (he : e ∈ bars (scene a j)) :
    barCheck a j e (atBar (scene a j) e) = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ he

end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
