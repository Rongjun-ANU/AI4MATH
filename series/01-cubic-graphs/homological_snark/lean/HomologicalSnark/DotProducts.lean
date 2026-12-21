import HomologicalSnark.DotWalk
import HomologicalSnark.NamedExamples

/-! Four-terminal constructions and the seven families of Table 2.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Dots

structure Part where
  graph : Graph
  ports : List Nat
deriving Inhabited

def Proper (P : Part) := Good P.graph ∧ ∀ i ∈ P.ports, i < P.graph.n
def properTest (P : Part) :=
  inside P.graph && P.ports.all fun i => decide (i < P.graph.n)

theorem proper_sound {P : Part} (t : properTest P = true) : Proper P := by
  simp only [properTest,inside,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at t
  exact ⟨good_of_edges t.1,t.2⟩

def SamePorts (P Q : Part) := Proper P ∧ ∃ f, Relabel P.graph Q.graph f ∧ P.ports.map f = Q.ports

theorem SamePorts.refl {P} (p : Proper P) : SamePorts P P := by
  refine ⟨p,id,⟨p.1,by simp,?_⟩,by simp⟩
  change ((darts P.graph.edges).map id).Perm _
  simp

def glue (P Q : Part) : Graph :=
  let offset := (P.graph.n + ·)
  ⟨P.graph.n + Q.graph.n,P.graph.edges ++ (Q.graph.edges.map (send offset)) ++
    P.ports.zip (Q.ports.map offset)⟩

theorem glue_iso {P P' Q Q' : Part} (p : SamePorts P P') (q : SamePorts Q Q') :
    Iso (glue P Q) (glue P' Q') := by
  obtain ⟨hp,f,p,pf⟩ := p
  obtain ⟨hq,g,q,qg⟩ := q
  let h := fun i => if i < P.graph.n then f i else P'.graph.n + g (i - P.graph.n)
  have left (i) (hi : i < P.graph.n) : h i = f i := by simp [h,hi]
  have right (i) : h (P.graph.n + i) = P'.graph.n + g i := by
    simp [h,Nat.not_lt_of_ge]
  apply Iso.relabel (f := h)
  constructor
  · unfold Good
    simp only [glue,darts_append,darts_map,List.mem_append]
    intro e he
    rcases he with (he|he)|he
    · have b := p.good e he
      omega
    · obtain ⟨e,he',rfl⟩ := List.mem_map.mp he
      have b := q.good e he'
      simp only [send]
      omega
    · obtain ⟨⟨a,b⟩,hm,hd⟩ := List.mem_flatMap.mp he
      obtain ⟨ha,hb⟩ := List.of_mem_zip hm
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      have u := hp.2 a ha
      have v := hq.2 i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl <;> simp <;> omega
  · simp only [Graph.nodes,glue,List.range_add,List.map_append,List.map_map]
    rw [List.map_congr_left (l := List.range P.graph.n) (f := h) (g := f)
        (fun i hi => left i (List.mem_range.mp hi))]
    have r := q.vertices.map (P'.graph.n + ·)
    rw [List.map_map] at r
    rw [List.map_congr_left (l := List.range Q.graph.n)
      (f := h ∘ (P.graph.n + ·)) (g := (P'.graph.n + ·) ∘ g) (fun i _ => right i)]
    exact p.vertices.append r
  · simp only [glue,darts_append,darts_map,List.map_append]
    refine List.Perm.append (List.Perm.append ?_ ?_) ?_
    · rw [List.map_congr_left (l := darts P.graph.edges) (f := send h) (g := send f)
        (fun e he => Prod.ext (left _ (p.good e he).1) (left _ (p.good e he).2))]
      exact p.edges
    · have r := q.edges.map (send (P'.graph.n + ·))
      rw [List.map_map] at r ⊢
      rw [List.map_congr_left (l := darts Q.graph.edges)
        (f := send h ∘ send (P.graph.n + ·)) (g := send (P'.graph.n + ·) ∘ send g)
        (fun e _ => Prod.ext (right _) (right _))]
      exact r
    · have a : P.ports.map h = P'.ports :=
        (List.map_congr_left fun i hi => left i (hp.2 i hi)).trans pf
      have b : (Q.ports.map (P.graph.n + ·)).map h = Q'.ports.map (P'.graph.n + ·) := by
        rw [← qg,List.map_map,List.map_map]
        exact List.map_congr_left fun i _ => right i
      rw [← darts_map,← a,← b,List.zip_map]
      exact .refl _

def pet : Graph := ⟨10,petersenEdges⟩
def first : Graph := ⟨18,blanusaEdges 7 9⟩
def second : Graph := ⟨18,blanusaEdges 2 3⟩
def flower : Graph := ⟨20,flowerEdges 5⟩
def loupekine : Graph := ⟨22,NamedExamples.loupekineEdges false⟩

def disjoint (a b : Edge) :=
  a.1 != b.1 && a.1 != b.2 && a.2 != b.1 && a.2 != b.2

/-- All disjoint edge pairs in increasing edge-index order. -/
def independent : List Edge → List (Edge × Edge)
  | [] => []
  | a::es => ((es.filter (disjoint a)).map fun b => (a,b)) ++ independent es

def ports (a b : Edge) (s t : Bool) :=
  (if s then [a.2,a.1] else [a.1,a.2]) ++ (if t then [b.2,b.1] else [b.1,b.2])

def leftPart (G : Graph) (a b : Edge) (s t : Bool) : Part :=
  ⟨⟨G.n,G.edges.filter fun e => e != a && e != b⟩,ports a b s t⟩

/-- Deleting the endpoints of the selected edge leaves two pairs of
terminals. The surviving labels retain their original relative order. -/
def rightPart (G : Graph) (a : Edge) (s t : Bool) : Part :=
  let shift := fun i => i - (decide (a.1 < i)).toNat - (decide (a.2 < i)).toNat
  let other := fun v w =>
    let ns := (neigh G v).filter (· != w)
    (shift ns[0]!,shift ns[1]!)
  ⟨⟨G.n-2,((G.edges.filter (disjoint a)).map (send shift))⟩,
    ports (other a.1 a.2) (other a.2 a.1) s t⟩

def choices (k : Bool → Bool → Part) :=
  [k false false,k false true,k true false,k true true]

def lefts (G : Graph) :=
  (independent G.edges).map fun p => leftPart G p.1 p.2 false false

def rights (G : Graph) := G.edges.map fun a => rightPart G a false false

def petLeft := (independent pet.edges).flatMap fun p => choices (leftPart pet p.1 p.2)
def petRight := choices (rightPart pet (0,1))

def products (xs ys : List Part) :=
  ys.flatMap fun y => xs.map fun x => glue x y

/-- For a Petersen right factor the scans fix its first edge. The four
independent identifications may be specified on either side of the join. -/
def withRight (G : Graph) := products (lefts G) petRight
def withLeft (G : Graph) := products petLeft (rights G)

end HomologicalSnark.Dots
