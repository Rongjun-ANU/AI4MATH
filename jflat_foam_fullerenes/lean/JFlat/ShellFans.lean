/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellOrdinary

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
abbrev Vector := ℕ → ℝ
variable {Γ Δ Ξ : Graph} {i j l₀ : ℕ} {u v : ℝ} {x₀ : Vector}

def spike (i : ℕ) (u : ℝ) : Vector := fun n => if i = n then u else 0
def pair (i j : ℕ) (u v : ℝ) := spike i u + spike j v
def fan (Γ : Graph) : Set Vector :=
  {x | ∃ p ∈ Γ, ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ x = pair p.1 p.2 u v}

def Same {E F : Type} [TopologicalSpace E] [TopologicalSpace F] [Zero E] [Zero F]
    (S : Set E) (T : Set F) := ∃ h : S ≃ₜ T, ∀ x : S, x.val = 0 → (h x).val = 0

variable {E F G : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
  [Zero E] [Zero F] [Zero G] {U₀ : Set E} {U₁ : Set F} {U₂ : Set G}

theorem Same.then_map (a : Same U₀ U₁) (b : Same U₁ U₂) : Same U₀ U₂ := by
  obtain ⟨e,h⟩ := a
  obtain ⟨f,k⟩ := b
  exact ⟨e.trans f,fun x m => k _ (h x m)⟩

theorem Same.back (a : Same U₀ U₁) (j : (0:E) ∈ U₀) : Same U₁ U₀ := by
  obtain ⟨e,h⟩ := a
  refine ⟨e.symm,fun x m => ?_⟩
  have k : x = e ⟨0,j⟩ := Subtype.ext (m.trans (h _ rfl).symm)
  rw [k,e.symm_apply_apply]

theorem from_maps (f : E → F) (g : F → E) (c : Continuous f) (d : Continuous g)
    (h : f '' U₀ = U₁) (k : ∀ x ∈ U₀, g (f x) = x) (z : f 0 = 0) : Same U₀ U₁ := by
  have l : MapsTo g U₁ U₀ := by
    rw [← h]
    rintro _ ⟨x,m,rfl⟩
    exact (k x m).symm ▸ m
  let e : U₀ ≃ₜ U₁ := {
    toFun := fun x => ⟨f x.val,h.subset (mem_image_of_mem _ x.property)⟩
    invFun := fun y => ⟨g y.val,l y.property⟩
    left_inv := fun x => Subtype.ext (k _ x.property)
    right_inv := by
      intro y
      apply Subtype.ext
      change f (g y.val) = y.val
      obtain ⟨x,m,b⟩ := h.symm.subset y.property
      rw [← b,k x m]
    continuous_toFun := (c.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (d.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨e,fun x m => (congrArg f m).trans z⟩

theorem origin (a : Γ ≠ []) : (0:Vector) ∈ fan Γ := by
  obtain ⟨p,m⟩ := List.exists_mem_of_ne_nil _ a
  exact ⟨p,m,0,0,le_rfl,le_rfl,by ext; simp [pair,spike]⟩

theorem same_graph (e : Γ.Perm Δ) : fan Γ = fan Δ := by
  ext
  simp only [fan,mem_ofPred_eq,e.mem_iff]

theorem same_edges (j : ∀ p ∈ Γ, p ∈ Δ ∨ p.swap ∈ Δ) : fan Γ ⊆ fan Δ := by
  rintro _ ⟨p,m,a,b,c,d,rfl⟩
  rcases j _ m with h|h
  · exact ⟨p,h,a,b,c,d,rfl⟩
  · exact ⟨_,h,b,a,d,c,add_comm ..⟩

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

def newRay (i j k : ℕ) (t : ℝ) := spike k t - spike i t - spike j t

/-- Subdividing one edge of the link. The new ray is inserted on its
diagonal. The old quadrant splits into two closed quadrants. -/
def splitRay (i j k : ℕ) (x : Vector) := x + newRay i j k (min (x i) (x j))
def mergeRay (i j k : ℕ) (x : Vector) := x - newRay i j k (x k)

theorem continuous_ray (i j k : ℕ) : Continuous (newRay i j k) := by
  apply continuous_pi
  intro a
  simp [newRay,spike]
  split_ifs <;> fun_prop

def Fresh (i j k : ℕ) (Γ : Graph) :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∀ p ∈ Γ, p.1 ≠ k ∧ p.2 ≠ k ∧ (p.1 ≠ i ∧ p.2 ≠ i ∨ p.1 ≠ j ∧ p.2 ≠ j)

theorem halve {k : ℕ} (h : Fresh i j k Γ) :
    Same (fan ((i,j)::Γ)) (fan ((i,k)::(j,k)::Γ)) := by
  obtain ⟨d,l,r,t⟩ := h
  have a {u v : ℝ} (e : v ≤ u) :
      splitRay i j k (pair i j u v) = pair i k (u-v) v := by
    have z : min (pair i j u v i) (pair i j u v j) = v := by
      simp [pair,spike,d,d.symm,min_eq_right e]
    rw [splitRay,z]
    ext n
    simp only [newRay,pair,spike,Pi.add_apply,Pi.sub_apply]
    split_ifs <;> ring
  have b {u v : ℝ} (e : u ≤ v) :
      splitRay i j k (pair i j u v) = pair j k (v-u) u := by
    have z : min (pair i j u v i) (pair i j u v j) = u := by
      simp [pair,spike,d,d.symm,min_eq_left e]
    rw [splitRay,z]
    ext n
    simp only [newRay,pair,spike,Pi.add_apply,Pi.sub_apply]
    split_ifs <;> ring
  have q {x : Vector} (m : x ∈ fan Γ) : splitRay i j k x = x := by
    obtain ⟨p,o,u,v,f,g,rfl⟩ := m
    have z : min (pair p.1 p.2 u v i) (pair p.1 p.2 u v j) = 0 := by
      rcases (t p o).2.2 with ⟨j₁,j₂⟩|⟨j₁,j₂⟩ <;> simp [pair,spike,j₁,j₂] <;>
        split_ifs <;> simp_all only [add_zero,zero_add] <;> grind
    rw [splitRay,z]
    ext; simp [newRay,spike]
  refine from_maps (splitRay i j k) (mergeRay i j k)
    (continuous_id.add ((continuous_ray i j k).comp
      ((continuous_apply i).min (continuous_apply j))))
    (continuous_id.sub ((continuous_ray i j k).comp (continuous_apply k))) ?_ ?_
    (by ext; simp [splitRay,newRay,spike])
  · ext x
    constructor
    · rintro ⟨_,⟨p,m,u,v,f,g,rfl⟩,rfl⟩
      rcases List.mem_cons.mp m with rfl|o
      · rcases le_total v u with c|c
        · exact ⟨(i,k),by simp,u-v,v,sub_nonneg.mpr c,g,a c⟩
        · exact ⟨(j,k),by simp,v-u,u,sub_nonneg.mpr c,f,b c⟩
      · exact ⟨p,by simp [o],u,v,f,g,q ⟨_,o,_,_,f,g,rfl⟩⟩
    · rintro ⟨p,m,u,v,f,g,rfl⟩
      rcases List.mem_cons.mp m with rfl|o
      · exact ⟨_,⟨(i,j),by simp,u+v,v,add_nonneg f g,g,rfl⟩,by
          simpa using a (show v ≤ u+v by linarith)⟩
      rcases List.mem_cons.mp o with rfl|o
      · exact ⟨_,⟨(i,j),by simp,v,u+v,g,add_nonneg f g,rfl⟩,by
          simpa using b (show v ≤ u+v by linarith)⟩
      exact ⟨_,⟨_,List.mem_cons_of_mem _ o,_,_,f,g,rfl⟩,q ⟨_,o,_,_,f,g,rfl⟩⟩
  · intro x m
    have z : x k = 0 := by
      obtain ⟨p,o,u,v,_,_,rfl⟩ := m
      rcases List.mem_cons.mp o with rfl|o
      · simp [pair,spike,l,r]
      · simp [pair,spike,(t _ o).1,(t _ o).2.1]
    have w : splitRay i j k x k = min (x i) (x j) := by
      simp [splitRay,newRay,spike,z,l,r]
    rw [mergeRay,w,splitRay,add_sub_cancel_right]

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

def pack (x : Vector) : Axis := (x 4 - x 3,x 0,x 1,x 2)

def unpack (x : Axis) : Vector := fun n =>
  match n with
  | 0 => x.2.1
  | 1 => x.2.2.1
  | 2 => x.2.2.2
  | 3 => max (-x.1) 0
  | 4 => max x.1 0
  | _ => 0

theorem pack_spike (h : i < 5) (t : ℝ) : pack (spike i t) = t • axis i := by
  interval_cases i <;> ext <;> simp [pack,spike,axis,spoke]

theorem pack_pair (a : i < 5) (b : j < 5) (u v : ℝ) :
    pack (pair i j u v) = u • axis i + v • axis j := by
  rw [← pack_spike a,← pack_spike b]
  ext <;> simp [pack,pair]
  ring

def Valid (Γ : Graph) :=
  ∀ p ∈ Γ, p.1 < 5 ∧ p.2 < 5 ∧ (p.1 < 3 ∨ p.2 < 3)

theorem pack_undo (d : Valid Γ) (m : x₀ ∈ fan Γ) : unpack (pack x₀) = x₀ := by
  have z : ∀ n, 0 ≤ x₀ n := by
    obtain ⟨p,h,u,v,a,b,rfl⟩ := m
    intro n
    simp [pair,spike]
    split_ifs <;> positivity
  have q : x₀ 3 = 0 ∨ x₀ 4 = 0 := by
    obtain ⟨p,h,u,v,a,b,rfl⟩ := m
    have w := (d p h).2.2
    simp [pair,spike]
    split_ifs <;> grind
  funext n
  match n with
  | 0 | 1 | 2 => rfl
  | 3 =>
    change max (-(x₀ 4 - x₀ 3)) 0 = x₀ 3
    rcases q with e|e
    · simp [e,max_eq_right (neg_nonpos.mpr (z 4))]
    · simp [e,max_eq_left (z 3)]
  | 4 =>
    change max (x₀ 4 - x₀ 3) 0 = x₀ 4
    rcases q with e|e
    · simp [e,max_eq_left (z 4)]
    · simp [e,max_eq_right (neg_nonpos.mpr (z 3))]
  | n+5 =>
    obtain ⟨p,h,u,v,a,b,rfl⟩ := m
    have w := d p h
    simp [unpack,pair,spike,show p.1 ≠ n+5 by omega,show p.2 ≠ n+5 by omega]

theorem packed (d : Valid Γ) : Same (fan Γ) (wedges Γ) := by
  refine from_maps pack unpack (by unfold pack; fun_prop) ?_ ?_
    (fun _ m => pack_undo d m) (by ext <;> simp [pack])
  · apply continuous_pi
    intro n
    unfold unpack
    split <;> fun_prop
  · ext x
    constructor
    · rintro ⟨_,⟨p,h,u,v,a,b,rfl⟩,rfl⟩
      exact ⟨_,h,_,_,a,b,pack_pair (d p h).1 (d p h).2.1 u v⟩
    · rintro ⟨p,h,u,v,a,b,rfl⟩
      exact ⟨_,⟨_,h,u,v,a,b,rfl⟩,pack_pair (d p h).1 (d p h).2.1 u v⟩

theorem valid (s : Site) : Valid s.star.graph := by
  cases s <;> simp [Valid,Site.star,Star.graph]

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

def edgesMap (p : ℕ ≃ ℕ) (Γ : Graph) := Γ.map (fun t => (p t.1,p t.2))
def send (p : ℕ ≃ ℕ) (x : Vector) : Vector := fun n => x (p.symm n)

theorem send_pair (p : ℕ ≃ ℕ) (i j : ℕ) (u v : ℝ) :
    send p (pair i j u v) = pair (p i) (p j) u v := by
  funext n
  simp [send,pair,spike,Equiv.eq_symm_apply]

theorem permute (p : ℕ ≃ ℕ) (Γ : Graph) : Same (fan Γ) (fan (edgesMap p Γ)) := by
  refine from_maps (send p) (send p.symm) (by unfold send; fun_prop)
    (by unfold send; fun_prop) ?_ (by intros; ext; simp [send]) rfl
  ext x
  constructor
  · rintro ⟨_,⟨b,k,u,v,a,c,rfl⟩,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨b,k,rfl⟩,_,_,a,c,send_pair _ _ _ _ _⟩
  · rintro ⟨b,h,u,v,a,c,rfl⟩
    obtain ⟨t,d,rfl⟩ := List.mem_map.mp h
    exact ⟨_,⟨t,d,_,_,a,c,rfl⟩,send_pair _ _ _ _ _⟩

def Equivalent (Γ Δ : Graph) :=
  (∀ p ∈ Γ, p ∈ Δ ∨ p.swap ∈ Δ) ∧ (∀ p ∈ Δ, p ∈ Γ ∨ p.swap ∈ Γ)

theorem reorder (e : Equivalent Γ Δ) : Same (fan Γ) (fan Δ) := by
  rw [Subset.antisymm (same_edges e.1) (same_edges e.2)]
  exact ⟨Homeomorph.refl _,fun _ h => h⟩

theorem change_labels (p : ℕ ≃ ℕ) (d : Equivalent (edgesMap p Γ) Δ) : Same (fan Γ) (fan Δ) :=
  (permute p Γ).then_map (reorder d)

theorem expand_edge (i j k : ℕ) (r : Graph)
    (a : Equivalent Γ ((i,j)::r)) (b : Fresh i j k r)
    (c : Equivalent ((i,k)::(j,k)::r) Δ) : Same (fan Γ) (fan Δ) :=
  (reorder a).then_map ((halve b).then_map (reorder c))

theorem shrink_edge (i j k : ℕ) (r : Graph)
    (a : Equivalent Γ ((i,k)::(j,k)::r)) (b : Fresh i j k r)
    (c : Equivalent ((i,j)::r) Δ) : Same (fan Γ) (fan Δ) :=
  (reorder a).then_map (((halve b).back (origin (by simp))).then_map (reorder c))

end Local
end Joint
end
end JFlat.Disk.Unbounded.Shell
