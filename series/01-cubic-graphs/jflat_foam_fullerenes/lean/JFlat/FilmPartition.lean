/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FilmSupport

/-! Distinct open simplices in a certified film are disjoint. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount
noncomputable section
open Set Topology Sewn Sewn.Film Tri
open Rays (XYZ)
open scoped Classical
variable {S : List Cell} {A : Cell} {x y : XYZ} {u v : Node} {e : Node × Node}

inductive Part
  | pt : Node → Part
  | bar : Node × Node → Part
  | tri : Cell → Part

def parts (S : List Cell) :=
  (pool S).map Part.pt ++ (bars S).map Part.bar ++ S.map Part.tri

@[simp] theorem mem_pt : Part.pt u ∈ parts S ↔ u ∈ pool S := by simp [parts]
@[simp] theorem mem_bar : Part.bar e ∈ parts S ↔ e ∈ bars S := by simp [parts]
@[simp] theorem mem_tri : Part.tri A ∈ parts S ↔ A ∈ S := by simp [parts]

theorem erase {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  cases l with
  | nil => exact List.nodup_nil
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨by simp,erase _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem nodup (b : Film.named S = true) : (parts S).Nodup := by
  have p : (pool S).Nodup := erase _
  have q : (bars S).Nodup := erase _
  apply List.Nodup.append
  · exact (p.map (fun _ _ => Part.pt.inj)).append (q.map (fun _ _ => Part.bar.inj)) (by
      rintro _ h m
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      simp at m)
  · exact (no_duplicates b).map (fun _ _ => Part.tri.inj)
  · rintro _ h m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    simp at h

namespace Part
def region : Part → Piece
  | .pt p => {p.point}
  | .bar e => {x | OpenBar e x}
  | .tri A => {x | Interior A x}

def used : Part → Set Node
  | .pt p => {p}
  | .bar e => {e.1,e.2}
  | .tri A => {p | p ∈ nodes A}

def sample : Part → XYZ
  | .pt p => p.point
  | .bar e => midpoint e
  | .tri A => center A

def sign : Part → ℤ
  | .bar _ => -1
  | _ => 1

theorem hit (i : Part) : i.sample ∈ i.region := by
  cases i with
  | pt _ => rfl
  | bar e => exact ⟨1/2,by norm_num,by norm_num,rfl⟩
  | tri A => exact ⟨1/3,1/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num,rfl⟩

variable (a : test S = true) (b : Film.named S = true) {i j : Part}

include a b in
theorem simple (m : i ∈ parts S) : Simplex i.region i.sign := by
  cases i with
  | pt p => exact .point p.point
  | bar e => exact .edge (bar_ne a b (mem_bar.mp m))
  | tri A => exact .face (independent a b (mem_tri.mp m))

theorem inside (m : i ∈ parts S) (u : x ∈ i.region) : x ∈ support S := by
  cases i with
  | pt p =>
    obtain ⟨C,c,v⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp (mem_pt.mp m))
    exact ⟨C,c,(show x = p.point from u).symm ▸ atNode v⟩
  | bar e =>
    obtain ⟨C,c,y,z⟩ := bar_endpoints (mem_bar.mp m)
    obtain ⟨_,lo,hi,rfl⟩ := u
    exact ⟨C,c,closed_mix _ _ _ (atNode y) (atNode z) lo.le hi.le⟩
  | tri C =>
    obtain ⟨_,_,_,r,s,t,k,rfl⟩ := u
    exact ⟨C,mem_tri.mp m,_,_,_,r.le,s.le,t.le,k,rfl⟩

include a b in
theorem local_coords (m : i ∈ parts S) (v : x ∈ i.region) (g : A ∈ S) (u : x ∈ Film.Closed A) :
    Coords A x i.used := by
  cases i with
  | pt p =>
    have y : x = p.point := v
    subst x
    have q := (point_incident a (mem_pt.mp m) A).mpr ⟨g,u⟩
    exact at_node (List.contains_iff_mem.mp (List.mem_filter.mp q).2)
  | bar e =>
    have q := (bar_incident a (mem_bar.mp m) v A).mpr ⟨g,u⟩
    simp only [atBar,List.mem_filter,Film.pair,Bool.and_eq_true,List.contains_iff_mem] at q
    obtain ⟨_,lo,hi,rfl⟩ := v
    have c := (at_node q.2.1).blend (at_node q.2.2) lo hi
    simpa only [used,singleton_union] using c
  | tri C =>
    have z := List.mem_singleton.mp ((inside_only a b (mem_tri.mp m) v A).mpr ⟨g,u⟩)
    subst A
    exact open_coords v

include a b in
theorem bar_inj {d : Node × Node} (l : e ∈ bars S) (r : d ∈ bars S)
    (p : ({e.1,e.2} : Set Node) = {d.1,d.2}) : e = d := by
  have i : e.1 ∈ ({d.1,d.2} : Set Node) := p ▸ mem_insert _ _
  have j : e.2 ∈ ({d.1,d.2} : Set Node) := p ▸ mem_insert_of_mem _ rfl
  have neq : e.1 ≠ e.2 := fun z => bar_ne a b l (congrArg Node.point z)
  have k := ordered l
  have m := ordered r
  have ends := ends_in_pool l
  have inj : number e.1 = number e.2 → e.1 = e.2 := number_inj b ends.1 ends.2
  simp only [mem_insert_iff,mem_singleton_iff] at i j
  apply Prod.ext <;> grind

include a b in
theorem unique (m : i ∈ parts S) (n : j ∈ parts S) (u : x ∈ i.region) (v : x ∈ j.region) :
    i = j := by
  obtain ⟨C,g,t⟩ := inside m u
  have q := (local_coords a b m u g t).unique (local_coords a b n v g t) a b g
  cases i <;> cases j <;> simp only [used] at q
  · exact congrArg _ (singleton_injective q)
  · rename_i p e
    have k := bar_ne a b (mem_bar.mp n)
    have t : e.1 ∈ ({p} : Set Node) := q.symm ▸ (show e.1 ∈ ({e.1,e.2} : Set Node) by simp)
    have s : e.2 ∈ ({p} : Set Node) := q.symm ▸ (show e.2 ∈ ({e.1,e.2} : Set Node) by simp)
    exact (k (congrArg Node.point (Eq.trans (show e.1 = p from t) (show e.2 = p from s).symm))).elim
  · rename_i p B
    exact (triple_nodes a b (mem_tri.mp n) (u := p) (v := p) (by rw [← q]; simp)).elim
  · rename_i e p
    have k := bar_ne a b (mem_bar.mp m)
    have t : e.1 ∈ ({p} : Set Node) := q ▸ (show e.1 ∈ ({e.1,e.2} : Set Node) by simp)
    have s : e.2 ∈ ({p} : Set Node) := q ▸ (show e.2 ∈ ({e.1,e.2} : Set Node) by simp)
    exact (k (congrArg Node.point (Eq.trans (show e.1 = p from t) (show e.2 = p from s).symm))).elim
  · exact congrArg _ (bar_inj a b (mem_bar.mp m) (mem_bar.mp n) q)
  · exact (triple_nodes a b (mem_tri.mp n) q.symm.subset).elim
  · rename_i B p
    exact (triple_nodes a b (mem_tri.mp m) (u := p) (v := p) (by rw [q]; simp)).elim
  · exact (triple_nodes a b (mem_tri.mp m) q.subset).elim
  · rename_i B E
    exact congrArg _ ((List.mem_singleton.mp ((inside_only a b (mem_tri.mp m) u C).mpr ⟨g,t⟩)).symm.trans
      (List.mem_singleton.mp ((inside_only a b (mem_tri.mp n) v C).mpr ⟨g,t⟩)))

end Part
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount
