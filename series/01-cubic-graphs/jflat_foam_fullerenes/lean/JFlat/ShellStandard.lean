/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellFans
import JFlat.ShellPrescribed

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Local
variable {Γ Δ Ξ : Graph} {i j l₀ : ℕ} {u v : ℝ} {x₀ : Vector}

def edgeGraph := Site.edge.star.graph
def vertexGraph := Site.vertex.star.graph
def completeFour : Graph := [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def normal : Link → Graph
  | .regular => edgeGraph
  | .seam => vertexGraph
  | .tetra => completeFour

theorem lower : Same (fan Site.lowerCap.star.graph) (fan edgeGraph) := by
  apply expand_edge 0 1 4 [(3,0),(3,1)]
  all_goals simp [Equivalent,Fresh,edgeGraph,Site.star,Star.graph]

theorem ridge : Same (fan Site.ridge.star.graph) (fan vertexGraph) := by
  let h : Graph := [(0,2),(1,2),(3,0),(3,1),(4,0),(4,1)]
  have k : Same (fan Site.ridge.star.graph) (fan h) := by
    apply expand_edge 0 1 2 [(3,0),(3,1),(4,0),(4,1)]
    all_goals simp [Equivalent,Fresh,h,Site.star,Star.graph]
  apply k.then_map
  apply change_labels ((Equiv.swap 0 3).trans (Equiv.swap 1 4))
  simp [Equivalent,h,edgesMap,vertexGraph,Site.star,Star.graph,Equiv.swap_apply_def]

theorem zip_tip : Same (fan Site.endZip.star.graph) (fan vertexGraph) := by
  let h : Graph := [(1,3),(4,3),(1,2),(1,0),(4,0),(4,2)]
  have k : Same (fan Site.endZip.star.graph) (fan h) := by
    apply expand_edge 1 4 3 [(1,2),(1,0),(4,0),(4,2)]
    all_goals simp [Equivalent,Fresh,h,Site.star,Star.graph]
  apply k.then_map
  apply change_labels (Equiv.swap 1 3)
  simp [Equivalent,h,edgesMap,vertexGraph,Site.star,Star.graph,Equiv.swap_apply_def]

theorem reduce (s : Site) : Same (fan s.star.graph) (fan (normal s.kind)) := by
  cases s
  · refine Same.then_map (U₁:=fan Site.lowerCap.star.graph) ?_ lower
    apply change_labels (Equiv.swap 2 3)
    simp [Equivalent,edgesMap,Site.star,Star.graph,Equiv.swap_apply_def]
  · exact ⟨Homeomorph.refl _,fun _ h => h⟩
  · exact ⟨Homeomorph.refl _,fun _ h => h⟩
  · apply expand_edge 0 1 3 [(4,0),(4,1)]
    all_goals simp [Equivalent,Fresh,normal,edgeGraph,Site.kind,Site.star,Star.graph]
  · exact lower
  · apply shrink_edge 1 4 2 [(3,0),(3,1),(4,0)]
    all_goals simp [Equivalent,Fresh,normal,edgeGraph,Site.kind,Site.star,Star.graph]
  · exact ridge
  · refine Same.then_map (U₁:=fan Site.endZip.star.graph) ?_ zip_tip
    apply shrink_edge 1 0 3 [(1,2),(4,0),(4,1),(4,2)]
    all_goals simp [Equivalent,Fresh,Site.star,Star.graph]
  · apply shrink_edge 3 4 0 [(3,1),(3,2),(1,2),(4,1),(4,2)]
    all_goals simp [Equivalent,Fresh,normal,completeFour,Site.kind,Site.star,Star.graph]
  · exact zip_tip
  · refine Same.then_map (U₁:=fan Site.ridge.star.graph) ?_ ridge
    apply change_labels (Equiv.swap 2 3)
    simp [Equivalent,edgesMap,Site.star,Star.graph,Equiv.swap_apply_def]

theorem normalize (s : Site) : Same (wedges s.star.graph) (fan (normal s.kind)) :=
  ((packed (valid s)).back (origin (by cases s <;> simp [Site.star,Star.graph]))).then_map (reduce s)

end Local
end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Local
variable {Γ Δ Ξ : Graph} {i j l₀ : ℕ} {u v : ℝ} {x₀ : Vector}

def tripod := legs [0,1,2]
def pages : Set Axis := Set.univ ×ˢ tripod

theorem vertical (s : Site) (k : List ℕ) (b : s.star.lower = k) (c : s.star.upper = k)
    (d : s.star.sectors = []) :
    wedges s.star.graph = (Set.univ : Set ℝ) ×ˢ legs k := by
  ext p
  rw [s.trace,b,c,d]
  simp [angles]
  grind

theorem spine : Same (fan vertexGraph) pages := by
  have i := packed (valid Site.vertex)
  rw [vertical .vertex [0,1,2] rfl rfl rfl] at i
  exact i

def flattenEdge (x : Axis) : PL.Plane := (x.1,x.2.1-x.2.2.1)
def foldEdge (p : PL.Plane) : Axis := (p.1,max p.2 0,max (-p.2) 0,0)

theorem fold_mem (p : PL.Plane) : foldEdge p ∈ (Set.univ : Set ℝ) ×ˢ legs [0,1] := by
  refine ⟨trivial,?_⟩
  rcases le_total 0 p.2 with m|m
  · exact ⟨0,by simp,p.2,m,by simp [foldEdge,spoke,max_eq_left m,max_eq_right (neg_nonpos.mpr m)]⟩
  · exact ⟨1,by simp,-p.2,neg_nonneg.mpr m,by simp [foldEdge,spoke,max_eq_right m,
      max_eq_left (neg_nonneg.mpr m)]⟩

theorem flat : Same (fan edgeGraph) (Set.univ : Set PL.Plane) := by
  have i := packed (valid Site.edge)
  rw [vertical .edge [0,1] rfl rfl rfl] at i
  apply i.then_map
  refine from_maps flattenEdge foldEdge (by unfold flattenEdge; fun_prop)
    (by unfold foldEdge; fun_prop) ?_ ?_ (by ext <;> simp [flattenEdge])
  · apply Set.eq_univ_of_forall
    intro p
    refine ⟨_,fold_mem p,?_⟩
    rcases le_total 0 p.2 with m|m
    · simp [foldEdge,flattenEdge,max_eq_left m,max_eq_right (neg_nonpos.mpr m)]
    · simp [foldEdge,flattenEdge,max_eq_right m,max_eq_left (neg_nonneg.mpr m)]
  · rintro ⟨t,x⟩ ⟨_,h⟩
    change x ∈ legs [0,1] at h
    obtain ⟨n,a,u,b,rfl⟩ := h
    simp at a
    rcases a with rfl|rfl <;>
      simp [flattenEdge,foldEdge,spoke,max_eq_left b,max_eq_right (neg_nonpos.mpr b)]

/-- Euclidean local models. The cone is the union of the six
nonnegative coordinate quadrants associated to the edges of K4.
The seam is a real line times the three positive coordinate rays. -/
def Ordinary (S Z : Set Space) (x : Space) :=
  (x ∉ Z ∧ (Neighborhood S x {p : PL.Plane | PL.Cap.radius p ≤ 1} 0 ∨
      Neighborhood S x (Set.univ : Set PL.Plane) 0)) ∨
  (x ∈ Z ∧ (Neighborhood S x pages 0 ∨ Neighborhood S x (fan completeFour) 0))

theorem carry {F G : Type} [TopologicalSpace F] [TopologicalSpace G] [Zero F] [Zero G]
    {W : Set F} {L : Set G} (n : Neighborhood S x W 0) (c : Same W L) :
    Neighborhood S x L 0 := by
  obtain ⟨e,k⟩ := c
  obtain ⟨X,t,p,i,j,a,g,h,l⟩ := n
  exact ⟨X,t,p,i,e ∘ j,a,e.isOpenEmbedding.comp g,h,k _ l⟩

theorem ordinary (h : StandardPoint S Z x) : Ordinary S Z x := by
  rcases h with ⟨j,t⟩|⟨s,_,r,n⟩
  · exact .inl ⟨j,.inl t⟩
  have j := carry n (normalize s)
  cases d : s.kind with
  | regular =>
    rw [d] at j
    exact .inl ⟨r.mp d,.inr (carry j flat)⟩
  | seam =>
    rw [d] at j
    exact .inr ⟨by by_contra b; have := r.mpr b; simp_all,.inl (carry j spine)⟩
  | tetra =>
    rw [d] at j
    exact .inr ⟨by by_contra b; have := r.mpr b; simp_all,.inr j⟩

theorem ordinary_all (c : Classified S Z) : ∀ x ∈ S, Ordinary S Z x :=
  fun _ h => ordinary (c.charts _ h)

end Local
end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Standard
open Prescribed (Half view)
open Local (Ordinary)
variable {Pₐ : Prescribed.Diagram} {V₀ : Set PL.Plane}

/-- The ambient affine change of height fixes all planar coordinates. -/
def unitMap : Space ≃ₜ Space where
  toFun x := (x.1,x.2.1,x.2.2/4)
  invFun x := (x.1,x.2.1,4*x.2.2)
  left_inv x := by
    ext <;> simp
    ring
  right_inv x := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem height (x : Space) : PL.up (unitMap x) = PL.up x / 4 := rfl

theorem poly (h : PL.Polyhedral S) : PL.Polyhedral (unitMap '' S) := by
  have e : (unitMap : Space → Space) = PL.axis 0 (1/4) := by
    funext x
    ext <;> simp [unitMap,PL.axis,atLevel,PL.up,xy]
    ring
  rw [e]
  exact h.axis_image _ _

theorem affine (x y : Space) (t : ℝ) :
    unitMap (ray x y t) = ray (unitMap x) (unitMap y) t := by
  ext <;> simp [unitMap,ray]
  ring

theorem wires (m : Wires S) : Wires (unitMap '' S) := by
  induction m with
  | nil => rw [image_empty]; exact .nil
  | cons q _ ih =>
    obtain ⟨x,y,rfl⟩ := q
    have e : unitMap '' Between x y = Between (unitMap x) (unitMap y) := by
      rw [Between,Between,image_image]
      exact EqOn.image_eq (fun _ _ => affine x y _)
    rw [image_union,e]
    exact .cons ⟨_,_,rfl⟩ ih

theorem shrink (c : Classified S Z) : Classified (unitMap '' S) (unitMap '' Z) := by
  refine ⟨poly c.flat,c.compact.image unitMap.continuous,wires c.graph,image_mono c.inside,?_⟩
  rintro _ ⟨x,m,rfl⟩
  exact (c.charts x m).forward (unitMap.image S) m unitMap.injective.mem_set_image

def slab := {x : Space | PL.up x ∈ Icc (0:ℝ) 1}
def doubled (S : Set Space) := unitMap '' Shell.Boundary.joint S S

theorem restrict (h : Product S V₀) (d : ∀ y ∈ S, 1 ≤ PL.up y) :
    doubled S ∩ slab = unitMap '' S := by
  ext x
  obtain ⟨y,rfl⟩ := unitMap.surjective x
  simp only [doubled,mem_inter_iff,unitMap.injective.mem_set_image,slab,mem_ofPred_eq,
    height,mem_Icc]
  constructor
  · rintro ⟨j,_,k⟩
    rcases (show PL.up y ≤ 4 by linarith).eq_or_lt with a|a
    · exact (h.fiber _ (by linarith) a.le).mpr
        ((middle h h (by linarith) (by linarith)).mp j)
    · exact (west h a).mpr j
  · intro m
    exact ⟨.inl m,by linarith [d _ m],by linarith [h.bound _ m]⟩

theorem upper (h : Product S V₀) (x : Space)
    (a : PL.up x ∈ Ioo (3/4:ℝ) (5/4)) : x ∈ doubled S ↔ xy x ∈ V₀ := by
  obtain ⟨y,rfl⟩ := unitMap.surjective x
  rw [doubled,unitMap.injective.mem_set_image]
  rw [mem_Ioo,height] at a
  exact middle h h (by linarith) (by linarith)

theorem lower (h : Product S V₀) (d : ∀ y ∈ S, 1 ≤ PL.up y) (x : Space)
    (a : PL.up x ∈ Ioo (-1/4:ℝ) (1/4)) : x ∉ doubled S := by
  obtain ⟨y,rfl⟩ := unitMap.surjective x
  rw [doubled,unitMap.injective.mem_set_image]
  rw [mem_Ioo,height] at a
  exact fun m => by linarith [d _ ((west h (show PL.up y < 4 by linarith)).mpr m)]

end Standard
end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Standard
open Prescribed (Half view)
open Local (Ordinary)
variable {Pₐ : Prescribed.Diagram} {V₀ : Set PL.Plane}

/-- Properties of the closed extension and both cuts in the
unit slab. The collar equations are equalities of subsets of the
ambient three-space. They hold on a full open interval of heights. -/
structure Extension (P : Prescribed.Diagram) (V₀ : Set PL.Plane) (S Z U F G : Set Space) : Prop where
  full : PL.Polyhedral F
  compact : IsCompact F
  graph : Wires G
  singular : G ⊆ F
  neighborhoods : ∀ x ∈ F, Ordinary F G x
  body : F ∩ slab = S
  cut : G ∩ slab = Z
  bottom : ∀ x, PL.up x ∈ Ioo (-1/4:ℝ) (1/4) → x ∉ F
  upper : ∀ x, PL.up x ∈ Ioo (3/4:ℝ) (5/4) → (x ∈ F ↔ xy x ∈ view P all)
  ends : ∀ x, PL.up x ∈ Ioo (3/4:ℝ) (5/4) → (x ∈ G ↔ xy x ∈ V₀)
  regular : S \ Z = U
  shape : PL.Polyhedral S
  axes : Wires Z

theorem geometry (m : Half Pₐ w p S Z U V₀) :
    Extension Pₐ V₀ (unitMap '' S) (unitMap '' Z) (unitMap '' U) (doubled S) (doubled Z) := by
  have c := shrink m.extension
  refine ⟨c.flat,c.compact,c.graph,c.inside,Local.ordinary_all c,
    restrict m.top m.height,restrict m.vertices (fun _ h => m.height _ (m.subset h)),
    lower m.top m.height,upper m.top,upper m.vertices,?_,poly m.poly,wires m.seams⟩
  rw [← Set.image_sdiff unitMap.injective,m.dots.1]

theorem euler (p : Covered S) : Sweep.euler (unitMap '' S) = Sweep.euler S := by
  have q : Charts unitMap S := p.mono (fun _ b => ⟨b,fun x _ y _ t _ => affine x y t⟩)
  exact q.invariant p Subset.rfl

theorem covered_band (m : Half Pₐ w p S Z U V₀)
    (f : Spherical.Fixed.Components U → ℕ) (k : ℕ) :
    Covered (Spherical.Fixed.band f (· ≠ k)) := by
  have e := m.dots.1
  subst U
  exact Sweep.retained m.poly m.seams f k

end Standard
end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Standard
open Prescribed (Half view)
open Local (Ordinary)
variable {Pₐ : Prescribed.Diagram} {V₀ : Set PL.Plane}
open Spherical.Fixed (Components atom transfer_at)

def move (U : Set Space) : Components U ≃ Components (unitMap '' U) :=
  Spherical.Fixed.transfer unitMap.isEmbedding rfl

theorem move_at (m : x ∈ U) :
    move U (atom m) = atom (mem_image_of_mem unitMap m) :=
  transfer_at unitMap.isEmbedding rfl m (mem_image_of_mem unitMap m)

theorem move_near (f : Components (unitMap '' U) → ℕ) (k : ℕ) :
    nearColor f k = unitMap '' nearColor (f ∘ move U) k := by
  rw [nearColor,nearColor,unitMap.image_closure]
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨m,n⟩
    obtain ⟨z,h,rfl⟩ := m
    exact ⟨z,⟨h,by rw [Function.comp_apply,move_at]; exact n⟩,rfl⟩
  · rintro ⟨z,⟨h,n⟩,rfl⟩
    rw [Function.comp_apply,move_at] at n
    exact ⟨mem_image_of_mem _ h,n⟩

theorem move_euler (m : Half Pₐ w p S Z U V₀)
    (f : Components (unitMap '' U) → ℕ) (k : ℕ) :
    Sweep.euler (Spherical.Fixed.band f (· ≠ k)) =
      Sweep.euler (Spherical.Fixed.band (f ∘ move U) (· ≠ k)) := by
  have h : Finite (Components U) := by rw [← m.dots.1]; exact Sweep.facets (Sweep.away m.poly m.seams)
  let _ := Finite.of_equiv _ (move U)
  have e : Spherical.Fixed.band f (· ≠ k) =
      unitMap '' Spherical.Fixed.band (f ∘ move U) (· ≠ k) := by
    rw [← Spherical.Fixed.closure_chosen,← Spherical.Fixed.closure_chosen,
      unitMap.image_closure,Spherical.Fixed.chosen_moved]
    rfl
  rw [e,euler (covered_band m _ _)]

def Color (w : Web) (P : Prescribed.Diagram) (U Z : Set Space) (c : Paint) (f : Components U → ℕ) :=
  (∀ i, f i < 3) ∧ (∀ y ∈ Z, ∀ k < 3, y ∈ nearColor f k) ∧
  (∀ i : Label w, ∀ u ∈ view P (· = i.val), ∀ m : atLevel u 1 ∈ U, f (atom m) = hue c i.val)

theorem roof (u : PL.Plane) : unitMap (atLevel u 4) = atLevel u 1 := by
  norm_num [unitMap,atLevel]

theorem move_color (f : Components (unitMap '' U) → ℕ) :
    Color w Pₐ _ (unitMap '' Z) c f ↔ Prescribed.Pigment w Pₐ U Z c (f ∘ move U) := by
  have mv (u : PL.Plane) (x : atLevel u 4 ∈ U) (y : atLevel u 1 ∈ unitMap '' U) :
      (f ∘ move U) (atom x) = f (atom y) := by
    rw [Function.comp_apply,move_at]
    exact congrArg f (Subtype.ext (by simp [Spherical.Fixed.atom,roof]))
  constructor
  · rintro ⟨i,b,l⟩
    refine ⟨fun _ => i _,fun y h k u =>
      unitMap.injective.mem_set_image.mp ((move_near f k).subset
        (b _ (mem_image_of_mem unitMap h) k u)),?_⟩
    intro q x j a
    have v : atLevel x 1 ∈ unitMap '' U := roof x ▸ mem_image_of_mem unitMap a
    exact (mv _ a v).trans (l q x j v)
  · rintro ⟨i,b,l⟩
    refine ⟨fun j => ?_,?_,?_⟩
    · obtain ⟨k,rfl⟩ := (move _).surjective j
      exact i k
    · rintro _ ⟨y,h,rfl⟩ k u
      rw [move_near]
      exact mem_image_of_mem _ (b y h k u)
    · intro q x j a
      have v : atLevel x 4 ∈ U := unitMap.injective.mem_set_image.mp (by rw [roof]; exact a)
      exact (mv _ v a).symm.trans (l q x j v)

def colors (w : Web) (P : Prescribed.Diagram) (U Z : Set Space) (c : Paint) :
    {f // Color w P (unitMap '' U) (unitMap '' Z) c f} ≃
      {g // Prescribed.Pigment w P U Z c g} :=
  Equiv.subtypeEquiv ((move U).symm.arrowCongr (Equiv.refl _)) (fun _ => move_color _)

end Standard
end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Standard
open Prescribed (Half view)
open Local (Ordinary)
variable {Pₐ : Prescribed.Diagram} {V₀ : Set PL.Plane}
open Spherical.Fixed (Components atom transfer_at)

def mark (x : U) : ↥(unitMap '' U) := ⟨unitMap x.val,mem_image_of_mem _ x.property⟩

theorem mark_inj : Function.Injective (mark (U:=U)) :=
  fun _ _ e => Subtype.ext (unitMap.injective (congrArg Subtype.val e))

theorem sum (m : Half Pₐ w p S Z U V₀) {K : Type} [Field K] (s : Specialization K) (X : List U)
    [Fintype {f // Color w Pₐ (unitMap '' U) (unitMap '' Z) c f}]
    [Fintype {g // Prescribed.Pigment w Pₐ U Z c g}] :
    (∑ f : {f // Color w Pₐ (unitMap '' U) (unitMap '' Z) c f},
        Shell.Boundary.value s (X.map mark) f.val) =
      ∑ g : {g // Prescribed.Pigment w Pₐ U Z c g}, Shell.Boundary.value s X g.val := by
  apply Fintype.sum_equiv (colors w Pₐ U Z c)
  intro g
  let f := g.val
  have e : (X.map mark).map (fun y => f (atom y.property)) =
      X.map (fun x => (f ∘ move U) (atom x.property)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    rw [Function.comp_apply,Function.comp_apply,move_at]
    rfl
  change Shell.Boundary.value s (X.map mark) f = Shell.Boundary.value s X (f ∘ move U)
  rw [Shell.Boundary.value,Shell.Boundary.value,funext (move_euler m f),e]

def Evaluation (P : Prescribed.Diagram) (w : Web) (p : Path) (S Z U : Set Space) :=
  S \ Z = U ∧ Nonempty (Unbounded.Piece w p ≃ Components U) ∧
    ∀ ds ∈ dots (p.countP fun z => z.r.length == 2),
      ∃ X : List U, X.Nodup ∧ (∀ y ∈ X, 1/4 ≤ PL.up y.val ∧ PL.up y.val < 3/4) ∧ X.length = ds.sum ∧
        ∀ f, Tait w f → ∃ c, (∀ i ∈ edges w, hue c i = f i) ∧
          (Passes p f ↔ ∃! g, Color w P U Z c g) ∧
          (Passes p f → (Word.mk p ds).deg = 2 * (X.length : ℤ) -
            2 * Sweep.euler S - Sweep.euler Z) ∧
          (∀ g, Color w P U Z c g → ∀ k < 3,
            Sweep.euler (Spherical.Fixed.band g (· ≠ k)) = Disk.euler p c k) ∧
          ∃ _ : Fintype {g // Color w P U Z c g}, ∀ {K : Type} [Field K] (s : Specialization K),
            let v := ∑ g : {g // Color w P U Z c g}, Shell.Boundary.value s X g.val
            v = s.coordinate p c ds ∧
            (Passes p f → v = s.product c p ds) ∧ (¬Passes p f → v = 0)

theorem evaluate (m : Half Pₐ w p S Z U V₀) :
    Evaluation Pₐ w p (unitMap '' S) (unitMap '' Z) (unitMap '' U) := by
  obtain ⟨_,⟨e⟩,h⟩ := m.dots
  refine ⟨(geometry m).regular,⟨e.trans (move _)⟩,?_⟩
  intro ds i
  obtain ⟨X,f,k,l,b⟩ := h ds i
  refine ⟨X.map mark,f.map mark_inj,?_,(List.length_map _).trans l,?_⟩
  · intro y j
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp j
    have t := k _ a
    change 1/4 ≤ PL.up x.val / 4 ∧ PL.up x.val / 4 < 3/4
    constructor <;> linarith
  intro g t
  obtain ⟨c,r,q,v,j,w₀,h⟩ := b g t
  let _ := w₀
  let w₁ := Fintype.ofEquiv _ (colors w Pₐ U Z c).symm
  refine ⟨c,r,q.trans (Equiv.existsUnique_congr
    ((move U).symm.arrowCongr (Equiv.refl _)) (fun _ => move_color _)).symm,?_,?_,w₁,?_⟩
  · intro a
    rw [List.length_map,euler (covered m.poly),euler (covered m.seams.poly)]
    exact v a
  · intro f h k u
    rw [move_euler m]
    exact j _ ((move_color _).mp h) k u
  · intro K inst s
    dsimp only
    rw [sum m s X]
    exact h s

end Standard
end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
open JFlat.Disk.Unbounded.Shell.Boundary
open PL (atLevel xy)
variable {P₀ P₁ : Set PL.Plane} {L₁ : Camera 1} {q₀ : Path} {b₁ : Bool}

namespace Standard
open Prescribed (Half view)
open Local (Ordinary)
variable {Pₐ : Prescribed.Diagram} {V₀ : Set PL.Plane}
open Spherical.Fixed (Components atom transfer_at)

/-- The same geometric subsets supply the local models, the two
generic plane cuts, the facets, and all dotted evaluations. -/
def Realizes (P : Prescribed.Diagram) (w : Web) (p : Path) (V : Set PL.Plane) :=
  ∃ S Z U F G, Extension P V S Z U F G ∧ Evaluation P w p S Z U

theorem realizes (h : Half Pₐ w p S Z U V₀) : Realizes Pₐ w p V₀ :=
  ⟨_,_,_,_,_,geometry h,evaluate h⟩

/-- The inverse chart is computed before any of the reductions. -/
theorem prescribed (a : Prescribed.Plan Pₐ) :
    ∃ k, Prescribed.Positioned k Pₐ (Prescribed.raise k Pₐ) ∧
      Curves (Prescribed.raise k Pₐ) ∧
      ∀ w b p R V, Prescribed.Matches k Pₐ R → Framed w b p R V →
        Realizes Pₐ w p (Prescribed.large k '' Prescribed.lens.diagram V) := by
  obtain ⟨k,m,u,_,j⟩ := Prescribed.prescribed a
  refine ⟨k,m,u,?_⟩
  intro w b p R V e t
  obtain ⟨S,Z,U,r⟩ := j w b p R V e t
  exact realizes r

variable {Good : Web → Sketch → Set Space → Prop}

theorem polygon_paths (m : Prescribed.Positioned r Pₐ R) (d : PlaneLaws Good) (g : Good w R V)
    (h : History w false p) :
    Realizes Pₐ w p (Prescribed.large r '' Prescribed.lens.diagram V) := by
  obtain ⟨S,Z,U,y⟩ := Prescribed.all_polygons m d g _ h
  exact realizes y

theorem zip_paths (m : Prescribed.Positioned r Pₐ R) (d : PlaneLaws Good) (w₀ : PlanarWeb w)
    (e : z.r.length = 1) (nc : z.cap = 0) (s : Step w z v [])
    (a : Drawing w R V) (y : Terminal.Smoothing w R V z Q)
    (j : SectorData Q V (ridges R V z) false) (g : Good v (push z Q.inner) W)
    (h : History v false p) :
    Realizes Pₐ w (z::p) (Prescribed.large r '' Prescribed.lens.diagram V) := by
  obtain ⟨S,Z,U,f⟩ := Prescribed.after_zip m d w₀ e nc s a y j g _ h
  exact realizes f

theorem zip_circle (m : Prescribed.Positioned r Pₐ R) (w₀ : PlanarWeb w)
    (e : z.r.length = 1) (nz : z.cap ≠ 0) (s : Step w z [] [z.cap])
    (a : Drawing w R V) (y : Terminal.Smoothing w R V z Q)
    (j : SectorData Q V (ridges R V z) true) :
    Realizes Pₐ w [z] (Prescribed.large r '' Prescribed.lens.diagram V) := by
  have f : Framed w true [z] R V :=
    .fill (by simp [e]) nz s w₀.loopless a y.window j.panel
      (j.cap z (y.loop s nz w₀.paired w₀.loopless a))
  obtain ⟨A,Z,D,t⟩ := f.stack
  exact realizes (m.half D t)

end Standard
end Joint
end
end JFlat.Disk.Unbounded.Shell
