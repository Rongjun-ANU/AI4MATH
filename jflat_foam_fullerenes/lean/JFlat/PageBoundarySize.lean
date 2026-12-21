/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PageStrata

/-! The two ends of an edge are distinct. A horizontal triangle
has three vertices and three edges. A vertical wall has four of each. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount
noncomputable section
open Set Topology Rays Radial
open scoped Classical
variable {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : ℕ}
  {b e : Block} {H : Common w a ts d s n} {V : View w} {x : Coeff}

theorem node_count (b : Block) : (points b).card = (Radial.corners b).toFinset.card :=
  Finset.card_image_of_injective _ node_inj

theorem ends (o : b.keys.Pairwise (· < ·)) (k : b.side = true) : (points b).card = 2 := by
  rw [node_count]
  obtain ⟨l,h⟩|⟨l,h⟩ := side_length k
  · obtain ⟨i,j,e⟩ := List.length_eq_two.mp l
    rw [e] at o
    have ne := (List.pairwise_cons.mp o).1 j (by simp)
    simp [Radial.corners,e,h,Finset.card_insert_of_notMem,ne.ne]
  · obtain ⟨i,e⟩ := List.length_eq_one_iff.mp l
    simp [Radial.corners,e,h,Finset.card_insert_of_notMem]

theorem triangle (i j k r : ℕ) (a : i < j) (c : j < k) :
    (points ⟨[i,j,k],r,r⟩).card = (lines ⟨[i,j,k],r,r⟩).card := by
  have eq : lines ⟨[i,j,k],r,r⟩ =
      {⟨[i,j],r,r⟩,⟨[i,k],r,r⟩,⟨[j,k],r,r⟩} := by
    ext y
    simp [lines,Block.sides,Block.faces,subs,Block.side]
    tauto
  rw [node_count,eq]
  simp [Radial.corners,Finset.card_insert_of_notMem,a.ne,c.ne,(a.trans c).ne]

theorem wall (i j r : ℕ) (a : i < j) :
    (points ⟨[i,j],r,r+1⟩).card = (lines ⟨[i,j],r,r+1⟩).card := by
  have eq : lines ⟨[i,j],r,r+1⟩ =
      {⟨[i],r,r+1⟩,⟨[j],r,r+1⟩,⟨[i,j],r,r⟩,⟨[i,j],r+1,r+1⟩} := by
    ext y
    simp [lines,Block.sides,Block.faces,subs,Block.side]
    tauto
  rw [node_count,eq]
  simp [Radial.corners,Finset.card_insert_of_notMem,a.ne]

theorem cycle (h : b.sane ts = true) : (points b).card = (lines b).card := by
  obtain ⟨o,_,r,_⟩ := sizes h
  rcases b with ⟨l,u,v⟩
  simp only at o r
  rcases r with ⟨p,rfl⟩|⟨p,rfl⟩
  · obtain ⟨i,j,k,rfl⟩ := List.length_eq_three.mp p
    simp at o
    exact triangle i j k _ o.1.1 o.2
  · obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp p
    simp at o
    exact wall i j _ o

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic.PageCount
