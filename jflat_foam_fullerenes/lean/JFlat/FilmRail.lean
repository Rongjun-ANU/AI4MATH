/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FilmEuler
import JFlat.EdgeLimit

/-! The lower rail of a strip is a copy of the drawn web. Its
open vertices and edges are distinct parts of the strip partition. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount
noncomputable section
open Set Topology Sewn Sewn.Film Tri
open Rays (XYZ)
open scoped Classical
variable {S : List Cell} {A : Cell} {x y : XYZ} {u v : Node} {e : Node × Node}

open Film.Boundary
variable {a : Input} {j : ℕ} {w : Web} {c : Paint} {k d f : ℕ}
  {s : ℤ} {r : Spherical.Ring}

def vertex (w : Web) (i : ℕ) := node w false 0 i
def edge (w : Web) (d : ℕ) :=
  spoke (vertex w (sorted w d).1) (vertex w (sorted w d).2)

theorem rail_mem (p : d ∈ edges a.web[j]!) : edge a.web[j]! d ∈ bars (scene a j) := by
  let l := rail a j (false,d)
  have q : l.first (false,d) ∈ scene a j := Film.inside (s:=(false,d)) p (first_in _ _ _)
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,q,List.mem_cons_self⟩)

theorem rail_inj (h : rails a j = true) (p : d ∈ edges a.web[j]!) (q : f ∈ edges a.web[j]!)
    (e : edge a.web[j]! d = edge a.web[j]! f) : d = f := by
  let l := rail a j (false,d)
  let z := rail a j (false,f)
  let C := z.first (false,f)
  have u := at_rail h (s := (false,d)) p
  have m : C ∈ scene a j := Film.inside (s := (false,f)) q (first_in _ _ _)
  have t := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp u).1).2 _ m
  change spoke l.u l.v = spoke z.u z.v at e
  have both : Film.pair C l.u l.v = true := by
    unfold spoke at e
    simp only [C,Rail.first,Film.pair,nodes,List.contains_iff_mem,Bool.and_eq_true,List.mem_cons]
    split at e <;> split at e <;> simp only [Prod.mk.injEq] at e <;> grind
  change (!Film.pair C l.u l.v || C.owner == (false,d)) = true at t
  have id : C.owner = (false,d) := eq_of_beq (by simpa [both] using t)
  exact (congrArg Prod.snd id).symm

theorem vert_mem {L : View a.web[j]!} (D : Boundary.Drawing L s r) {i : ℕ}
    (p : i < (a.web[j]!).length) : vertex a.web[j]! i ∈ pool (scene a j) := by
  let w := a.web[j]!
  let t := w[i]!.1
  have x : t ∈ labels w[i]! := List.mem_cons_self
  obtain ⟨m,b,_⟩ := D.star i p t x
  have k := ends_in_pool (rail_mem (a:=a) (j:=j) m)
  have one : vertex w (sorted w t).1 ∈ pool (scene a j) ∧
      vertex w (sorted w t).2 ∈ pool (scene a j) := by
    change (edge w t).1 ∈ pool (scene a j) ∧ (edge w t).2 ∈ pool (scene a j) at k
    unfold edge spoke at k
    split at k
    · exact k
    exact ⟨k.2,k.1⟩
  have hb : (ends ((mesh w).getD default) t = (i,far w i t) ∨
      ends ((mesh w).getD default) t = (far w i t,i)) := b.1
  unfold sorted at one
  rcases hb with y|y <;> rw [y] at one <;> dsimp only at one
  all_goals
    rcases le_total i (far w i t) with h|h <;>
      simp only [min_eq_left h,max_eq_right h,min_eq_right h,max_eq_left h] at one <;>
      first | exact one.1 | exact one.2

def list (w : Web) (c : Paint) (k : ℕ) :=
  (List.range w.length).map (Part.pt ∘ vertex w) ++
    ((edges w).filter (fun d => hue c d != k)).map (Part.bar ∘ edge w)

theorem list_nodup (h : rails a j = true) : (list a.web[j]! c k).Nodup := by
  have n : (edges a.web[j]!).Nodup := List.nodup_mergeSort.mpr (erase _)
  refine List.Nodup.append (List.Nodup.map (fun _ _ m => congrArg Node.id (Part.pt.inj m))
    List.nodup_range) (List.Nodup.map_on ?_ (n.filter _)) ?_
  · intro i l t g y
    exact rail_inj h (List.mem_filter.mp l).1 (List.mem_filter.mp g).1 (Part.bar.inj y)
  rintro _ x y
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp x
  simp at y

theorem sublist {L : View a.web[j]!} (D : Boundary.Drawing L s r) :
    list a.web[j]! c k ⊆ parts (scene a j) := by
  intro p m
  rcases List.mem_append.mp m with y|y
  · obtain ⟨_,h,rfl⟩ := List.mem_map.mp y
    exact mem_pt.mpr (vert_mem D (List.mem_range.mp h))
  · obtain ⟨_,h,rfl⟩ := List.mem_map.mp y
    exact mem_bar.mpr (rail_mem (List.mem_filter.mp h).1)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount
