/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedPlane

/-! Each supporting line of the exterior polygon intersects the
entire projected web in exactly the labelled segment. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
noncomputable section
open Rays Set
variable {w : Web} {s : ℤ} {r : Ring} {i j k e : ℕ}
  {u v x y z : PL.Plane} {t : ℝ}

def segment (x y : PL.Plane) := {z | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ blend x y t = z}

def stroke (V : View w) (e : ℕ) := draw V '' line (endpoints w e)

theorem edge_image (h : test w s r = true) (f : sighted w = true)
    (q : Incident w e i j) :
    stroke (chart w f) e = segment (site (chart w f) i) (site (chart w f) j) := by
  have a := node_pos f (depth h q.2.2.1)
  have b := node_pos f (depth h q.2.2.2.1)
  have eq : line (endpoints w e) = line (ray (vertices w) i,ray (vertices w) j) := by
    rcases q.1 with he|he
    · rw [endpoints,he]
    · rw [endpoints,he]
      exact reverse_line _ _
  rw [stroke,eq]
  ext p
  constructor
  · rintro ⟨_,⟨t,⟨lo,hi⟩,rfl⟩,rfl⟩
    obtain ⟨l,m⟩ := Ratio.range a b lo hi
    exact ⟨_,l,m,(interpolates _ a b lo hi).symm⟩
  · rintro ⟨t,lo,hi,rfl⟩
    obtain ⟨l,m⟩ := Ratio.range b a lo hi
    exact ⟨_,⟨_,⟨l,m⟩,rfl⟩,by rw [interpolates _ a b l m,Ratio.recover a b lo hi]; rfl⟩

theorem whole (V : View w) :
    z ∈ V.diagram ↔ ∃ e ∈ edges w, z ∈ stroke V e := by
  constructor
  · rintro ⟨_,⟨p,⟨e,he,hp⟩,rfl⟩,rfl⟩
    exact ⟨e,he,p,hp,rfl⟩
  · rintro ⟨e,he,p,hp,rfl⟩
    exact ⟨_,⟨p,⟨e,he,hp⟩,rfl⟩,rfl⟩

theorem linear (s : ℤ) (u v x y : PL.Plane) (t : ℝ) :
    area s u v (blend x y t) = (1-t) * area s u v x + t * area s u v y := by
  simp [area,blend]
  ring

theorem left_mem : u ∈ segment u v := ⟨0,le_rfl,zero_le_one,by simp [blend]⟩
theorem right_mem : v ∈ segment u v := ⟨1,zero_le_one,le_rfl,by simp [blend]⟩

def OnSide (s : ℤ) (u v z : PL.Plane) :=
  area s u v z < 0 ∨ z = u ∨ z = v

theorem weak (h : OnSide s u v x) : area s u v x ≤ 0 := by
  rcases h with h|rfl|rfl
  · exact h.le
  · simp [area]
  · simp [area,mul_comm]

theorem endpoint (h : OnSide s u v x) (q : area s u v x = 0) : x = u ∨ x = v :=
  h.resolve_left (fun l => l.ne q)

theorem on_edge (h : x = u ∨ x = v) : x ∈ segment u v :=
  h.elim (fun e => e.symm ▸ left_mem) (fun e => e.symm ▸ right_mem)

theorem segment_line (hx : OnSide s u v x) (hy : OnSide s u v y)
    (hz : z ∈ segment x y) : area s u v z ≤ 0 ∧ (area s u v z = 0 ↔ z ∈ segment u v) := by
  obtain ⟨t,lo,hi,rfl⟩ := hz
  have a := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi) (weak hx)
  have b := mul_nonpos_of_nonneg_of_nonpos lo (weak hy)
  rw [linear]
  refine ⟨add_nonpos a b,?_,?_⟩
  · intro eq
    have first : (1-t) * area s u v x = 0 := by linarith
    have second : t * area s u v y = 0 := by rwa [first,zero_add] at eq
    rcases lo.eq_or_lt with ht|lt
    · subst t
      simp only [sub_zero,one_mul] at first
      simpa [blend] using on_edge (endpoint hx first)
    rcases hi.eq_or_lt with ht|gt
    · subst t
      simp only [one_mul] at second
      simpa [blend] using on_edge (endpoint hy second)
    have px := endpoint hx ((mul_eq_zero.mp first).resolve_left (sub_pos.mpr gt).ne')
    have py := endpoint hy ((mul_eq_zero.mp second).resolve_left lt.ne')
    rcases px with rfl|rfl <;> rcases py with rfl|rfl
    · simpa [blend,← add_smul] using (left_mem (u:=y) (v:=v))
    · exact ⟨_,lo,hi,rfl⟩
    · exact ⟨1-t,sub_nonneg.mpr hi,sub_le_self _ lo,by simp [blend,add_comm]⟩
    · simpa [blend,← add_smul] using (right_mem (u:=u) (v:=y))
  · rintro ⟨l,_,_,eq⟩
    rw [← linear,← eq,linear]
    simp [area,mul_comm]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
