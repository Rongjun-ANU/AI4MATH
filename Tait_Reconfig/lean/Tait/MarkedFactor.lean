import Tait.CutOpen

namespace Tait.FourCut

/-- The two vertices of the marked edge and the vertices that survive it. -/
inductive MarkedVertex (V : Type) where
  | old (v : V) | left | right
  deriving DecidableEq

inductive MarkedEdge (E : Type) where
  | keep (e : OpenEdge E) | central
  deriving DecidableEq

inductive ClosedEdge (E : Type) where
  | old (e : E) | joinA | joinB
  deriving DecidableEq

def closeEdge : OpenEdge E → ClosedEdge E
  | .old e => .old e
  | .a₁ | .a₂ => .joinA
  | .b₁ | .b₂ => .joinB

private def mapTriple (f : A → B) (x : Triple A) : Triple B := ⟨f x.a,f x.b,f x.c⟩

/-- A marked cubic factor with explicit vertex and edge names. Incidence uses
multiplicities, allowing two differently named half-edges at the same survivor. -/
structure MarkedFactor (V E : Type) where
  vertices : List V
  edges : List E
  verticesOnce : vertices.Nodup
  edgesOnce : edges.Nodup
  allVertices : ∀ v,v∈vertices
  allEdges : ∀ e,e∈edges
  ends : E → V × V
  near : Boundary V
  ports : V → Triple (OpenEdge E)
  incidence : (vertices.flatMap (fun v => let t := ports v
       [(v,t.a),(v,t.b),(v,t.c)])).Perm
    ((edges.flatMap (fun e => [((ends e).1,OpenEdge.old e),((ends e).2,OpenEdge.old e)])) ++
      [(near.a₁,.a₁),(near.a₂,.a₂),(near.b₁,.b₁),(near.b₂,.b₂)])

namespace MarkedFactor

def pole (p : MarkedFactor V E) : Pole V :=
  ⟨p.edges.map p.ends,p.near.a₁,p.near.a₂,p.near.b₁,p.near.b₂⟩

def originalEnds (p : MarkedFactor V E) : MarkedEdge E → MarkedVertex V × MarkedVertex V
  | .keep (.old e) => (.old (p.ends e).1,.old (p.ends e).2)
  | .keep .a₁ => (.old p.near.a₁,.left)
  | .keep .a₂ => (.old p.near.a₂,.left)
  | .keep .b₁ => (.old p.near.b₁,.right)
  | .keep .b₂ => (.old p.near.b₂,.right)
  | .central => (.left,.right)

def originalEdges (p : MarkedFactor V E) :=
  ((p.edges.map (fun e => MarkedEdge.keep (OpenEdge.old e))) ++
    ([.keep .a₁,.keep .a₂,.keep .b₁,.keep .b₂,.central] : List (MarkedEdge E))).map p.originalEnds

def Simple (p : MarkedFactor V E) :=
  (∀ e, (p.originalEnds e).1≠(p.originalEnds e).2) ∧
  ∀ e f, (p.originalEnds e=p.originalEnds f ∨ p.originalEnds e=(p.originalEnds f).swap) → e=f

def ThreeEdgeConnected (p : MarkedFactor V E) :=
  ∀ s, nontrivial s → 3≤edgeCut p.originalEdges s

def side (s : V → Bool) (u v : Bool) : MarkedVertex V → Bool
  | .old x => s x | .left => u | .right => v

theorem original_cut (p : MarkedFactor V E) (s : V → Bool) (u v : Bool) :
    edgeCut p.originalEdges (side s u v)=originalCut p.pole s u v := by
  simp [originalEdges,edgeCut,List.map_map,Function.comp_def,originalEnds,side,pole,originalCut,
    internalCut,Nat.add_assoc]

def closedEnds (p : MarkedFactor V E) : ClosedEdge E → V × V
  | .old e => p.ends e | .joinA => (p.near.a₁,p.near.a₂) | .joinB => (p.near.b₁,p.near.b₂)

def closedIds (p : MarkedFactor V E) : List (ClosedEdge E) := p.edges.map ClosedEdge.old ++ [.joinA,.joinB]

theorem closed_list (p : MarkedFactor V E) :
    p.closedIds.map p.closedEnds=smoothedEdges p.pole := by
  simp [closedIds,closedEnds,smoothedEdges,pole,List.map_map,Function.comp_def]

theorem closed_loopless (p : MarkedFactor V E) (simple : p.Simple) (e : ClosedEdge E) :
    (p.closedEnds e).1≠(p.closedEnds e).2 := by
  cases e with
  | old e => intro h; exact simple.1 (.keep (.old e)) (congrArg MarkedVertex.old h)
  | joinA =>
    intro hh
    have h : p.near.a₁=p.near.a₂ := hh
    have bad := simple.2 (.keep .a₁) (.keep .a₂) (.inl (by simp [originalEnds,h]))
    cases MarkedEdge.keep.inj bad
  | joinB =>
    intro hh
    have h : p.near.b₁=p.near.b₂ := hh
    have bad := simple.2 (.keep .b₁) (.keep .b₂) (.inl (by simp [originalEnds,h]))
    cases MarkedEdge.keep.inj bad

theorem closed_bridgeless (p : MarkedFactor V E) (three : p.ThreeEdgeConnected) :
    ∀ s, nontrivial s → 2≤edgeCut (p.closedIds.map p.closedEnds) s := by
  intro s n
  rw [closed_list,edgeCut_smooth]
  apply smoothing_bridgeless p.pole _ s n
  intro f non u v
  obtain ⟨x,y,nxy⟩ := non
  rw [←original_cut]
  exact three _ ⟨.old x,.old y,nxy⟩

/-- The coloring of the cut-open *original* factor, on its own ports. -/
def OpenColor (p : MarkedFactor V E) (c : OpenEdge E → Nat) :=
  (∀ h, 0<c h ∧ c h<4) ∧ ∀ v, let t := p.ports v
    c t.a≠c t.b ∧ c t.b≠c t.c ∧ c t.c≠c t.a

/-- Local face data of the smoothing. The cubic rotations are calculated from
the ports of the original marked factor. -/
structure SmoothingFaces (p : MarkedFactor V E) (F : Type) where
  sectors : V → Triple F
  sides : ClosedEdge E → F × F
  incidence : ∀ v, let t := sectors v; let e := mapTriple closeEdge (p.ports v)
    (sides e.a = (t.a,t.b) ∨ sides e.a = (t.b,t.a)) ∧
    (sides e.b = (t.b,t.c) ∨ sides e.b = (t.c,t.b)) ∧
    (sides e.c = (t.c,t.a) ∨ sides e.c = (t.a,t.c))

def faceMap {p : MarkedFactor V E} (m : SmoothingFaces p F) : FaceMap V (ClosedEdge E) F :=
  ⟨m.sectors,fun v => mapTriple closeEdge (p.ports v),m.sides,m.incidence⟩

/-- In the edge-list representation, a colored smoothing induces a coloring
of the original marked four-pole. The full plane-graph existence theorem is
`Tait.FourCut.Plane.equal_pairs_of_plane` in `Tait.MarkedPlane`. -/
theorem equal_pairs (p : MarkedFactor V E) (simple : p.Simple) (three : p.ThreeEdgeConnected)
    (m : SmoothingFaces p F) (fourColor :
      (∀ e, (p.closedEnds e).1≠(p.closedEnds e).2) →
      (∀ s, nontrivial s → 2≤edgeCut (p.closedIds.map p.closedEnds) s) →
      ∃ f, ProperFaces (faceMap m) f) :
    ∃ c, p.OpenColor c ∧ c .a₁=c .a₂ ∧ c .b₁=c .b₂ := by
  obtain ⟨f,hf⟩ := fourColor (p.closed_loopless simple) (p.closed_bridgeless three)
  obtain ⟨c,hc⟩ := from_face_coloring (faceMap m) f hf
  exact ⟨c ∘ closeEdge,⟨fun e => hc.1 _,fun v => hc.2 v⟩,rfl,rfl⟩

end MarkedFactor
end Tait.FourCut
