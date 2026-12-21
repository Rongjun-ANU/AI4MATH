/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FilmPartition

/-! On every subcomplex of a certified strip, the signed tally at
vertices, midpoints and face centers equals the intrinsic Euler integral. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount
noncomputable section
open Set Topology Sewn Sewn.Film Tri
open Rays (XYZ)
open scoped Classical
variable {S : List Cell} {A : Cell} {x y : XYZ} {u v : Node} {e : Node × Node}

def signed (l : List Part) : List Signed := l.map fun i => (i.region,i.sign)

theorem present (h : x ∈ support S) : ∃ i ∈ parts S, x ∈ i.region := by
  rcases strata h with ⟨_,p,q⟩|⟨_,p,q⟩|⟨_,p,q⟩
  · exact ⟨_,mem_pt.mpr p,q⟩
  · exact ⟨_,mem_bar.mpr p,q⟩
  · exact ⟨_,mem_tri.mpr p,q⟩

variable (a : test S = true) (b : Film.named S = true)

include a b in
theorem partition : multiplicity (signed (parts S)) = Sweep.char (support S) := by
  funext y
  have count (l : List Part) (d : l.Nodup) (s : l ⊆ parts S) :
      multiplicity (signed l) y = if ∃ i ∈ l, y ∈ i.region then 1 else 0 := by
    induction l with
    | nil => simp [signed,multiplicity]
    | cons i l ih =>
      obtain ⟨n,k⟩ := List.nodup_cons.mp d
      change Sweep.char i.region y + multiplicity (signed l) y = _
      rw [ih k (fun _ m => s (List.mem_cons_of_mem _ m))]
      by_cases h : y ∈ i.region
      · have f : ¬ ∃ j ∈ l, y ∈ j.region := by
          rintro ⟨j,m,r⟩
          exact n ((Part.unique a b (s List.mem_cons_self) (s (List.mem_cons_of_mem _ m)) h r).symm ▸ m)
        rw [ite_eq_left (show ∃ j ∈ i::l, y ∈ j.region from ⟨i,List.mem_cons_self,h⟩),ite_eq_right f]
        simp [Sweep.char,h]
      · simp [Sweep.char,h]
  have k : (∃ i ∈ parts S, y ∈ i.region) ↔ y ∈ support S :=
    ⟨by rintro ⟨_,p,q⟩; exact Part.inside p q,present⟩
  rw [count _ (nodup b) (fun _ m => m)]
  simp only [k,Sweep.char]

def Subcomplex (S : List Cell) (T : Piece) :=
  ∃ L : Set Cell, (∀ A ∈ L, A ∈ S) ∧ T = {x | ∃ A ∈ L, x ∈ Film.Closed A}

variable {T : Piece}

theorem Subcomplex.closed (h : Subcomplex S T) : IsClosed T := by
  obtain ⟨L,m,rfl⟩ := h
  have fin := S.finite_toSet.subset (show L ⊆ _ from m)
  have e : {x | ∃ A ∈ L, x ∈ Film.Closed A} = ⋃ A ∈ L, Film.Closed A := by ext; simp
  rw [e]
  exact fin.isClosed_biUnion fun C _ => (triangle_compact C).isClosed

theorem Subcomplex.inside (h : Subcomplex S T) : T ⊆ support S := by
  obtain ⟨L,m,rfl⟩ := h
  rintro _ ⟨C,g,u⟩
  exact ⟨C,m C g,u⟩

include a b in
theorem constant (h : Subcomplex S T) {i : Part} (p : i ∈ parts S) : Uncut T i.region := by
  obtain ⟨L,m,rfl⟩ := h
  rintro x u ⟨C,k,z⟩ y v
  refine ⟨C,k,?_⟩
  cases i with
  | pt _ => exact (show y = x from Eq.trans v (Eq.symm u)).symm ▸ z
  | bar _ =>
    have q := mem_bar.mp p
    exact ((bar_incident a q v C).mp ((bar_incident a q u C).mpr ⟨m C k,z⟩)).2
  | tri _ =>
    have q := mem_tri.mp p
    exact ((inside_only a b q v C).mp ((inside_only a b q u C).mpr ⟨m C k,z⟩)).2

theorem sample_count (T : Piece) {α : Type} (f : α → Part) (l : List α) (d : ℤ)
    (k : ∀ u, (f u).sign = d) (e : ∀ u ∈ l, closure (f u).region ⊆ T ↔ (f u).sample ∈ T) :
    tally T (signed (l.map f)) =
      (l.countP (fun u => decide ((f u).sample ∈ T)) : ℤ) * d := by
  induction l with
  | nil => simp [tally,signed]
  | cons x xs ih =>
    change (if closure (f x).region ⊆ T then (f x).sign else 0) + tally T (signed (xs.map f)) = _
    rw [ih (fun u m => e _ (List.mem_cons_of_mem _ m)),List.countP_cons,k,e x List.mem_cons_self]
    split <;> rename_i h <;> simp [h,add_mul,add_comm]

include a b in
theorem value (h : Subcomplex S T) : Sweep.Measure 2 (Sweep.char T) (realEuler S T) := by
  have eq (i) (p : i ∈ parts S) : closure i.region ⊆ T ↔ i.sample ∈ T :=
    ⟨fun m => m (subset_closure i.hit),fun r => closure_minimal (constant a b h p _ i.hit r) h.closed⟩
  have c : tally T (signed (parts S)) = realEuler S T := by
    unfold parts signed
    rw [List.map_append,List.map_append,tally_add,tally_add]
    erw [sample_count T Part.pt _ 1 (fun _ => rfl) (fun _ p => eq _ (mem_pt.mpr p)),
      sample_count T Part.bar _ (-1) (fun _ => rfl) (fun _ p => eq _ (mem_bar.mpr p)),
      sample_count T Part.tri _ 1 (fun _ => rfl) (fun _ p => eq _ (mem_tri.mpr p))]
    simp [realEuler,Part.sample,sub_eq_add_neg]
    rfl
  have k := count_union h.closed _ (by
    intro u m
    obtain ⟨i,r,rfl⟩ := List.mem_map.mp m
    exact Part.simple a b r) (by
      intro u m
      obtain ⟨i,r,rfl⟩ := List.mem_map.mp m
      exact constant a b h r) (partition a b)
  rwa [inter_eq_self_of_subset_left h.inside,c] at k

theorem strip {r : Input} {j : ℕ} {V : View r.web[j]!} {W : View r.web[(j+1)%4]!}
    {P : Strip r j V W} (B : Triangulated P) (f : Components P.regular → ℕ) (k : ℕ) :
    Sweep.Measure 3 (Sweep.char (Fixed.band f (· ≠ k)))
      (Film.euler (scene r j) (f ∘ P.face) k) := by
  rw [B.real_count]
  apply Sweep.promote
  refine value B.embedded (stars_named B.links)
    ⟨{A | A ∈ scene r j ∧ f (P.face A.owner) ≠ k},fun _ m => m.1,?_⟩
  rw [B.retained]
  ext
  simp [and_assoc]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount
