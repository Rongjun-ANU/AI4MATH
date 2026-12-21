/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripLocalOrder

/-! The projection to the link fan agrees on overlaps of the real
triangles. Positive coefficients at a common point use only the
vertices shared by its two incident faces. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Set Topology Filter Tri
open Unbounded.Shell.Joint
open Rays (XYZ)
open scoped Classical
namespace StripChart

variable {D : List Cell} {A B : Cell} {p q r s t : Node} {u v : Param}

def coord (q r : Node) (u : Param) : Local.Vector :=
  Local.pair (number q) (number r) u.1 u.2

theorem coord_continuous (q r : Node) : Continuous (coord q r) := by
  apply continuous_pi
  intro i
  simp only [coord,Local.pair,Local.spike,Pi.add_apply]
  split_ifs <;> fun_prop

theorem coord_zero (q r : Node) : coord q r 0 = 0 := by
  ext i
  simp [coord,Local.pair,Local.spike]

theorem Order.different_numbers (h : Order A p q r) (nm : named D = true)
    (a : A ∈ D) : number q ≠ number r :=
  fun eq => h.rotate.diff (number_inj nm (h.rotate.in_pool a) (h.rotate.rotate.in_pool a) eq)

theorem coord_at (k : number q ≠ number r) (u : Param) :
    coord q r u (number q) = u.1 ∧ coord q r u (number r) = u.2 := by
  simp [coord,Local.pair,Local.spike,k,k.symm]

theorem coord_injective (k : number q ≠ number r) : Function.Injective (coord q r) := by
  intro u v e
  have a := coord_at k u
  rw [e] at a
  exact Prod.ext (a.1.symm.trans (coord_at k v).1) (a.2.symm.trans (coord_at k v).2)

theorem Order.coord_contact (h : Order A p q r) (a : A ∈ D) (nm : named D = true)
    {w : Node} (k : w ∈ pool D) (m : coord q r u (number w) ≠ 0) : w = q ∨ w = r := by
  by_cases eq : w = q
  · exact Or.inl eq
  have l : number q ≠ number w := fun e =>
    eq (number_inj nm k (h.rotate.in_pool a) e.symm)
  by_cases rr : w = r
  · exact Or.inr rr
  have g : number r ≠ number w := fun e =>
    rr (number_inj nm k (h.rotate.rotate.in_pool a) e.symm)
  simp [coord,Local.pair,Local.spike,l,g] at m

def offset (p q r : Node) (u : Param) :=
  u.1 • (q.point - p.point) + u.2 • (r.point - p.point)

theorem tri_offset (p q r : Node) (u : Param) :
    tri p q r u = p.point + offset p q r u := by
  simp only [tri,bary,offset,sub_smul,smul_sub,one_smul]
  abel

theorem offset_add (p q r : Node) (u v : Param) :
    offset p q r (u+v) = offset p q r u + offset p q r v := by
  simp only [offset,Prod.fst_add,Prod.snd_add,add_smul]
  ac_rfl

theorem coord_add (q r : Node) (u v : Param) :
    coord q r (u+v) = coord q r u + coord q r v := by
  ext i
  simp only [coord,Local.pair,Local.spike,Pi.add_apply,Prod.fst_add,Prod.snd_add]
  split_ifs <;> ring

theorem share_ray (p : Node) {d : ℝ} (g : d ≠ 0 → s = q ∨ s = r) :
    ∃ u : Param, d • (s.point - p.point) = offset p q r u ∧
      Local.spike (number s) d = coord q r u := by
  by_cases h : d = 0
  · exact ⟨0,by simp [h,offset],by rw [coord_zero]; ext; simp [h,Local.spike]⟩
  rcases g h with rfl|rfl
  · exact ⟨(d,0),by simp [offset],by ext; simp [coord,Local.pair,Local.spike]⟩
  exact ⟨(0,d),by simp [offset],by ext; simp [coord,Local.pair,Local.spike]⟩

theorem shared (p : Node) (a : v.1 ≠ 0 → s = q ∨ s = r) (b : v.2 ≠ 0 → t = q ∨ t = r) :
    ∃ w, tri p s t v = tri p q r w ∧ coord s t v = coord q r w := by
  obtain ⟨i,e,f⟩ := share_ray p a
  obtain ⟨j,l,k⟩ := share_ray p b
  refine ⟨i+j,?_,?_⟩
  · rw [tri_offset,tri_offset,offset_add,← e,← l]
    rfl
  · rw [coord_add,← f,← k]
    rfl

theorem coord_iff (ok : test D = true) (nm : named D = true)
    (a : A ∈ D) (b : B ∈ D) (h : Order A p q r) (g : Order B p s t)
    (u : Param) (hu : u ∈ simplex) (v : Param) (hv : v ∈ simplex) :
    tri p q r u = tri p s t v ↔ coord q r u = coord s t v := by
  constructor
  · intro e
    have m := Order.contact ok b a g hv (e ▸ h.inside hu)
    obtain ⟨w,l,k⟩ := shared (v:=v) (q:=q) (r:=r) (s:=s) (t:=t) p
      (fun n => ((h.points _).mp (m.1 n)).resolve_left g.diff.symm)
      (fun n => ((h.points _).mp (m.2 n)).resolve_left g.flip.diff.symm)
    rw [k,h.one_to_one (e.trans l)]
  · intro e
    have m := coord_at (g.different_numbers nm b) v
    rw [← e] at m
    obtain ⟨w,l,k⟩ := shared (v:=v) (q:=q) (r:=r) (s:=s) (t:=t) p
      (fun n => h.coord_contact a nm (g.rotate.in_pool b) (fun eq => n (m.1.symm.trans eq)))
      (fun n => h.coord_contact a nm (g.rotate.rotate.in_pool b) (fun eq => n (m.2.symm.trans eq)))
    rw [l,coord_injective (h.different_numbers nm a) (e.trans k)]

end StripChart

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
