/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialModel
import JFlat.PlanarHalf

/-! Identify the cells at each actual point of a disk presentation.
Every sufficiently close point belongs only to incident polygons.
At a vertex the incident pages coincide with the checked link, with
the two sides of each page kept in their original multiplicity. -/
namespace JFlat.Disk.Spherical.Radial.VertexLink
noncomputable section
open Set Rays
variable {a : Table} {d : Grid} {n : ℕ} {ts : Web} {s : Soup}
  {x : Coeff} {b : Block} {v : Pair}

theorem isolated (a : Table) (d : Grid) (x : Coeff) :
    ∃ U : Set Coeff, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ i : Page d,
      y ∈ Closed a (face i) → x ∈ Closed a (face i) := by
  classical
  let N (i : Page d) := if x ∈ Closed a (face i) then Set.univ else (Closed a (face i))ᶜ
  have op (i : Page d) : IsOpen (N i) := by
    unfold N
    split
    · exact isOpen_univ
    · exact (compact _ _).isClosed.isOpen_compl
  refine ⟨⋂ i, N i,isOpen_iInter_of_finite op,mem_iInter.mpr ?_,?_⟩
  · intro i
    unfold N
    split <;> simp_all
  intro y hy i h
  have g := mem_iInter.mp hy i
  unfold N at g
  split at g
  · assumption
  exact False.elim (g h)

theorem at_corner (u : VertexAt a v x) (r : Ready a b)
    (pos : ∀ i, 0 ≤ x i) (small : ∀ i, x i ≤ radius a x) :
    x ∈ Closed a b ↔ v ∈ corners b := by
  refine ⟨corner_of r u,?_⟩
  rintro h
  obtain ⟨j,hj,z⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at z
  have m : v.1 ∈ b.keys ∧ b.lo ≤ v.2 ∧ v.2 ≤ b.hi := by
    rcases z with rfl|rfl <;> exact ⟨hj,by have := r.2.1; simp only; omega,
      by have := r.2.1; simp only; omega⟩
  have lo : (b.lo : ℝ) ≤ radius a x := by rw [u.1]; exact_mod_cast m.2.1
  have hi : radius a x ≤ b.hi := by rw [u.1]; exact_mod_cast m.2.2
  exact closed_iff.mpr ⟨pos,fun i => (small i).trans hi,lo,hi,
    fun i hi => u.2.2 i (fun e => hi (e.symm ▸ m.1))⟩

def Center (a : Table) (d : Grid) (n : ℕ) (x : Coeff) :=
  ∃ v, VertexAt a v x ∧ Local d n v ∧
    (∀ i : Page d, x ∈ Closed a (face i) ↔
      (i.val,incident (face i) v) ∈ atVertex d v) ∧
    (Rays.collapse a x ∈ regular a d ↔ ¬Hits d v)

def Side (a : Table) (d : Grid) (n : ℕ) (x : Coeff) :=
  ∃ e : Block, e.side = true ∧ Inner a e x ∧
    (∀ i : Page d, x ∈ Closed a (face i) ↔ i.val ∈ d.index e) ∧
    (if e.lo = n then (d.index e).length = 1 else
      (d.index e).length = 2 ∨ (d.index e).length = 3) ∧
    (Rays.collapse a x ∈ regular a d ↔ (d.index e).length ≠ 3)

def Face (a : Table) (d : Grid) (x : Coeff) :=
  (∃ i : Page d, Inner a (face i) x ∧ ∀ j : Page d, x ∈ Closed a (face j) → j = i) ∧
    Rays.collapse a x ∈ regular a d

variable (H : Spatial a ts d s) (check : verify d n = true)

include H check in
theorem point (hx : x ∈ Spatial.domain a d) : Face a d x ∨ Side a d n x ∨ Center a d n x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have shape := H.grid.shape _ i.property
  obtain ⟨e,ord,ne,inc,t⟩ := smallest (H.admissible i) (sizes shape).1 hi
  rcases Radial.classify shape ord ne inc t with eq|k|⟨j,k,lh⟩
  · subst e
    left
    refine ⟨⟨i,t,?_⟩,⟨i,x,rfl,Or.inl t⟩⟩
    intro j hj
    have eq := face_eq (H.grid.shape _ j.property) shape (contact (H.admissible i) t hj)
    have g := H.grid.tags _ i.property
    rw [eq,H.grid.tags _ j.property] at g
    exact Subtype.ext (List.cons.inj g).1
  · right; left
    have he := side_of_incl k ord shape inc
    have hs := H.grid.side _ i.property e he
    refine ⟨e,k,t,?_,?_,?_⟩
    · intro j
      exact ⟨fun u => H.contacts k ord (contact (side_ready (H.admissible i) k inc) t u),
        fun u => mono (hs.2.2.2 _ u).2.1 t.1⟩
    · obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil e.keys ne
      have hv : (m,e.lo) ∈ corners e := List.mem_flatMap.mpr ⟨m,hm,by simp⟩
      have localData := local_of_check (lookup check i.property (in_face he hv))
      exact (localData.sides e (all_sides.mpr ⟨_,i.property,he,hv⟩)).2
    · constructor
      · intro z three
        rw [H.complement] at z
        exact z.2 ⟨i,e,he,three,x,t.1,rfl⟩
      · intro nz
        have := hs.2.1
        exact ⟨i,x,rfl,Or.inr (Or.inl ⟨e,k,ord,inc,by omega,t⟩)⟩
  · right; right
    have h := closed_iff.mp t.1
    have q : radius a x = (e.lo : ℝ) := le_antisymm
      (by rw [lh]; exact h.2.2.2.1) h.2.2.1
    let v := (j,e.lo)
    have u : VertexAt a v x :=
      ⟨q,t.2.1 j (by simp [k]),fun m hm => h.2.2.2.2 m (by simp [k,show m ≠ j from hm])⟩
    have hv := corner_of (H.admissible i) u hi
    have small (m : ℕ) : x m ≤ radius a x := by rw [q,lh]; exact h.2.1 m
    refine ⟨v,u,local_of_check (lookup check i.property hv),?_,?_⟩
    · intro l
      rw [at_corner u (H.admissible l) h.1 small,exact_flags]
      exact ⟨fun z => ⟨l.property,z,rfl⟩,fun z => z.2.1⟩
    · constructor
      · rintro z ⟨m,hm,b,hb,hv,three⟩
        have hs := H.grid.side _ hm b hb
        have rb := side_ready (H.admissible ⟨m,hm⟩)
          (List.mem_filter.mp (List.mem_eraseDups.mp hb)).2 (hs.2.2.2 _ hs.1).2.1
        rw [H.complement] at z
        exact z.2 ⟨⟨m,hm⟩,b,hb,three,x,(at_corner u rb h.1 small).mpr hv,rfl⟩
      · exact fun r => ⟨i,x,rfl,Or.inr (Or.inr ⟨hi,v,u,r⟩)⟩

end
end JFlat.Disk.Spherical.Radial.VertexLink
