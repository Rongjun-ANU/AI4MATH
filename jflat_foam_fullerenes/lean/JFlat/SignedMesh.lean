/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MeshTester
import JFlat.EulerTriangle

/-! Signed cells of a mesh and closed unions of cells. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Rays
open scoped Classical

abbrev Signed := Piece × ℤ

def tally (S : Piece) (l : List Signed) : ℤ :=
  (l.map fun z => if closure z.1 ⊆ S then z.2 else 0).sum

theorem tally_add (S : Piece) (l r : List Signed) :
    tally S (l ++ r) = tally S l + tally S r := by simp [tally]

theorem tally_list (S : Piece) (l : List Piece) (d : ℤ) :
    tally S (l.map (fun U => (U,d))) = Mesh.number S l * d := by
  unfold Mesh.number
  induction l with
  | nil => simp [tally]
  | cons U l ih =>
    rw [List.map_cons]
    change (if closure U ⊆ S then d else 0) + tally S (l.map fun U => (U,d)) = _
    rw [ih,List.countP_cons]
    split <;> rename_i h <;> simp [h,add_mul,add_comm]

namespace Mesh
variable (M : Mesh)

def signed : List Signed :=
  M.vertices.map (fun U => (U,1)) ++ M.wires.map (fun U => (U,-1)) ++
    M.tiles.map (fun U => (U,1))

theorem signed_mem (z : Signed) (m : z ∈ M.signed) : z.1 ∈ M.pieces := by
  simp [signed,pieces] at m ⊢
  grind

theorem by_cells (S : Piece) : tally S M.signed = M.euler S := by
  rw [signed,tally_add,tally_add,tally_list,tally_list,tally_list,euler]
  ring

def Strata (S : Piece) := IsClosed S ∧
  ∀ U ∈ M.pieces, ∀ x ∈ U, x ∈ S → U ⊆ S

theorem whole : M.Strata M.support :=
  ⟨M.compact.isClosed,fun U u _ _ _ _ h => M.covered.mpr ⟨U,u,h⟩⟩

theorem triple : M.Strata M.singular := by
  refine ⟨M.singular_closed,?_⟩
  rintro U u x hx ⟨E,t,h⟩ y hy
  exact ⟨E,t,M.frontier U u E.val (by simp [E.property]) x hx h hy⟩

theorem colored (f : Components M.regular → ℕ) (k : ℕ) : M.Strata (band f (· ≠ k)) := by
  rw [← M.surface]
  refine ⟨M.closed f k,?_⟩
  rintro U u x hx ⟨A,n,h⟩ y hy
  exact ⟨A,n,M.frontier U u A.val (by simp [A.property]) x hx h hy⟩

end Mesh

/-! Open simplices have intrinsic alternating weights. -/

inductive Simplex : Piece → ℤ → Prop
  | point (a : XYZ) : Simplex {a} 1
  | edge {a b : XYZ} (d : a ≠ b) : Simplex (Sweep.line a b) (-1)
  | face {a b c : XYZ} (d : Sewn.Film.Independent a b c) : Simplex (Sweep.region a b c) 1

theorem Simplex.weight {u : Piece} {d : ℤ} (p : Simplex u d) :
    Sweep.Measure 2 (Sweep.char u) d := by
  cases p with
  | point x => exact Sweep.vertex _ x
  | edge h => exact Sweep.edge 1 h
  | face h => exact Sweep.triangle h

theorem Mesh.simple (M : Mesh) (u : Signed) (m : u ∈ M.signed) : Simplex u.1 u.2 := by
  simp only [Mesh.signed,List.mem_append,List.mem_map] at m
  rcases m with ((⟨U,h,rfl⟩|⟨U,h,rfl⟩)|⟨U,h,rfl⟩)
  · obtain ⟨x,rfl⟩ := M.point _ h
    exact .point x
  · obtain ⟨a,b,d,rfl,_⟩ := M.wire _ h
    exact .edge d
  · obtain ⟨a,b,c,d,rfl,_⟩ := M.tile _ h
    exact .face d

def multiplicity (l : List Signed) (x : XYZ) : ℤ :=
  (l.map fun u => Sweep.char u.1 x).sum

theorem Mesh.once (M : Mesh) : multiplicity M.signed = Sweep.char M.support := by
  funext x
  have s : M.signed.map Prod.fst = M.pieces := by
    simp [Mesh.signed,Mesh.pieces,Function.comp_def]
  have e : ∀ l : List Piece, l.Nodup → (∀ U ∈ l, U ∈ M.pieces) →
      (l.map fun U => Sweep.char U x).sum = if ∃ U ∈ l, x ∈ U then 1 else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons U l ih =>
      intro nd m
      obtain ⟨n,d⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.sum_cons,ih d (fun V v => m V (by simp [v]))]
      by_cases u : x ∈ U
      · have b : ¬∃ V ∈ l, x ∈ V := by
          rintro ⟨V,v,k⟩
          have ne : U ≠ V := fun w => n (w.symm ▸ v)
          exact Set.disjoint_left.mp (M.separate U (m _ (by simp)) V (m _ (by simp [v])) ne) u k
        rw [ite_eq_left (show ∃ V ∈ U :: l, x ∈ V from ⟨U,by simp,u⟩),ite_eq_right b]
        simp [Sweep.char,u]
      · have p : (∃ V ∈ U :: l, x ∈ V) ↔ ∃ V ∈ l, x ∈ V := by
          simp only [List.mem_cons]
          grind
        simp only [Sweep.char,ite_eq_right u,zero_add,p]
  have a := e M.pieces M.unique (fun _ m => m)
  rw [← s,List.map_map] at a
  unfold multiplicity
  rw [show (fun u : Signed => Sweep.char u.1 x) = (fun U => Sweep.char U x) ∘ Prod.fst from rfl,
    a,s]
  unfold Sweep.char
  split
  · rename_i p
    exact (ite_eq_left (M.covered.mpr p)).symm
  · rename_i p
    exact (ite_eq_right (mt M.covered.mp p)).symm

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
