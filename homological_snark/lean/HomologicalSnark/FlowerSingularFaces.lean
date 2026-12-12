import HomologicalSnark.FlowerSingular
import HomologicalSnark.FlowerHomology
import HomologicalSnark.PolygonRealization

/-! The three-face Flower obstruction in singular homology, using a chain
of triangles in each face. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory
open scoped Simplicial

namespace HomologicalSnark.FlowerSingular
open FlowerCells FlowerCells.Cellular Singular

def strand (s : Sides F) (j : Fin 3) : Side F :=
  if j = 0 then s.d else if j = 1 then s.c else s.b

private theorem eval_bit (s : Sides F) (u : F → Bool) (j : Fin 3) :
    (s.eval u).getLsbD j.val = cut u (strand s j) := by
  have packed : ∀ b c d : Bool, ∀ j : Fin 3,
      (pack b c d).getLsbD j.val = (if j = 0 then d else if j = 1 then c else b) := by decide
  rw [Sides.eval,packed]
  by_cases h : j = 0 <;> by_cases h' : j = 1 <;> simp [strand,h,h']

def edgeSides (M : FaceMap k F) (e : Edge k) : Side F :=
  let p := M.petals[e.1.val]'(M.count.symm ▸ e.1.isLt)
  strand (if e.2.1 then p.spoke else p.link) e.2.2

def faceLabel (M : FaceMap k F) (s : Edge k × Fin 2) : F :=
  if s.2 = 0 then (edgeSides M s.1).1 else (edgeSides M s.1).2

variable {k : Nat} [NeZero k] {Y : TopCat.{0}} (f : realization k ⟶ Y)

def boundaryCycle (M : FaceMap k F) (u : F → Bool) : Space k :=
  ⟨M.boundary u,(List.length_map _).trans M.count,boundary_cycle M u⟩

theorem boundary_edgeBit (M : FaceMap k F) (u : F → Bool) (e : Edge k) :
    edgeBit (boundaryCycle M u) e = (u (faceLabel M (e,0)) ^^ u (faceLabel M (e,1))) := by
  obtain ⟨i,b,j⟩ := e
  let pet := M.petals[i.val]'(M.count.symm ▸ i.isLt)
  have cell : (boundaryCycle M u).val[i.val]'((boundaryCycle M u).property.1.symm ▸ i.isLt) = pet.eval u := by
    simp [boundaryCycle,FaceMap.boundary,pet]
  cases b
  · exact (congrArg (fun x : Cell => x.link.getLsbD j.val) cell).trans (eval_bit pet.link u j)
  · exact (congrArg (fun x : Cell => x.spoke.getLsbD j.val) cell).trans (eval_bit pet.spoke u j)

/-- Three faces force a relation among the images of actual Flower
two-factors. The target can have any dimension. -/
theorem flower_three_faces_of_fills {F : Type} (M : FaceMap k F) (T : FillsFaces (edgePath f) (faceLabel M))
    (large : 5 ≤ k) (odd : k % 2 = 1) (p q r : F) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    ∃ a b c : Space k, Factor a.val ∧ Factor b.val ∧ Factor c.val ∧
      flowerClass f a + flowerClass f b = flowerClass f c := by
  obtain ⟨u,nz,even⟩ := three_faces_even_boundary M p q r pq pr qr
  have len : (M.boundary u).length = k := (List.length_map _).trans M.count
  let bd := boundaryCycle M u
  obtain ⟨chain,hchain⟩ := T u
  have zero := flowerClass_zero_of_boundary f bd chain (by simpa only [bd,boundary_edgeBit] using hchain.symm)
  obtain ⟨x,y,z,hx,hy,hz,hs⟩ := (flower_saturation _ (by omega) (by omega)).mpr
    ⟨boundary_cycle M u,nz,even⟩
  obtain ⟨lx,ly,lz⟩ := sum3_lengths hs
  let a : Space k := ⟨x,lx.trans len,factor_cycle hx⟩
  let b : Space k := ⟨y,ly.trans len,factor_cycle hy⟩
  let c : Space k := ⟨z,lz.trans len,factor_cycle hz⟩
  have eq : addCycles (addCycles a b) c = bd := Subtype.ext (add_three hs)
  rw [← eq,flowerClass_add,flowerClass_add] at zero
  refine ⟨a,b,c,hx,hy,hz,?_⟩
  calc flowerClass f a + flowerClass f b = (flowerClass f a + flowerClass f b) +
         (flowerClass f c + flowerClass f c) := by rw [add_self_mod_two,add_zero]
       _ = flowerClass f c := by rw [← add_assoc,zero,zero_add]

theorem flower_three_faces {F : Type} (M : FaceMap k F) (T : TriangleFans (edgePath f) (faceLabel M))
    (large : 5 ≤ k) (odd : k % 2 = 1) (p q r : F) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    ∃ a b c : Space k, Factor a.val ∧ Factor b.val ∧ Factor c.val ∧
      flowerClass f a + flowerClass f b = flowerClass f c :=
  flower_three_faces_of_fills f M T.fills large odd p q r pq pr qr

theorem flower_singular_orientable_genus {n genus : Nat} (M : FaceMap k (Fin n))
    (T : TriangleFans (edgePath f) (faceLabel M)) (large : 5 ≤ k) (odd : k % 2 = 1)
    (sf : ∀ a b c : Space k, Factor a.val → Factor b.val → Factor c.val →
      flowerClass f a + flowerClass f b ≠ flowerClass f c)
    (euler : 2*genus + n = 2*k+2) : n = 2 ∧ genus = k := by
  have bound : ¬ 3 ≤ n := by
    intro many
    obtain ⟨a,b,c,ha,hb,hc,eq⟩ := flower_three_faces f M T large odd
      ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩
      (fun h => (by decide : (0:Nat) ≠ 1) (congrArg Fin.val h))
      (fun h => (by decide : (0:Nat) ≠ 2) (congrArg Fin.val h))
      (fun h => (by decide : (1:Nat) ≠ 2) (congrArg Fin.val h))
    exact sf a b c ha hb hc eq
  have positive := M.start.b.1.isLt
  omega

/-- The triangle fans are constructed by the actual topological gluing. -/
theorem flower_polygon_three_faces {F : Type} (M : FaceMap k F) (next : Equiv.Perm (Edge k × Fin 2))
    (flip : Edge k × Fin 2 → Bool) (same : ∀ s, faceLabel M (next s) = faceLabel M s)
    (large : 5 ≤ k) (odd : k % 2 = 1) (p q r : F) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    let g := Polygon.graphMap (interval (ends k)) next flip
    ∃ a b c : Space k, Factor a.val ∧ Factor b.val ∧ Factor c.val ∧
      flowerClass g a + flowerClass g b = flowerClass g c :=
  flower_three_faces _ M (Polygon.triangles _ next flip _ same) large odd p q r pq pr qr

end HomologicalSnark.FlowerSingular
