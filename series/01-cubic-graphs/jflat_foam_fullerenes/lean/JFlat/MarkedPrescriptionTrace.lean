/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RimColors

/-! Each marked web occurs at the foot of a checked strip. The open
edges and vertices there are distinct open simplices. Projection is
injective on the entire web, so the same incidences hold in any of
its registered views. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
noncomputable section
open Set Rays Cellular.FilmCount Cellular.Intrinsic
variable {w : Web} {b : Bool} {s : ℤ} {r : Spherical.Ring} {V : View w}

structure Separated (V : View w) : Prop where
  points : ∀ i < w.length, ∀ k < w.length, site V i = site V k → i = k
  incidence : ∀ i < w.length, ∀ e ∈ edges w, site V i ∈ stroke V e → e ∈ labels w[i]!
  off : ∀ i < w.length, ∀ e ∈ edges w, ¬rim V e (site V i)
  unique : ∀ e ∈ edges w, ∀ f ∈ edges w, ∀ x, rim V e x → rim V f x → e = f

namespace Separated
variable {a : Input} {j : ℕ} {k : sighted a.web[j]! = true}

theorem on_bar (ok : Film.test (scene a j) = true) (y : rails a j = true)
    {e : ℕ} (p : e ∈ edges a.web[j]!) {x : PL.Plane} (h : rim (chart _ k) e x) :
    PL.atLevel x (level false 0) ∈ (Part.bar (edge a.web[j]! e)).region := by
  have u : x ∈ {t | rim (chart _ k) e t} := h
  rw [Visibility.interval ok y p] at u
  obtain ⟨t,⟨l,r⟩,rfl⟩ := u
  rw [open_bar]
  exact ⟨t,l,r,((rail a j (false,e)).bottom t).symm⟩

theorem at_strip (ok : Film.test (scene a j) = true) (y : rails a j = true)
    (st : stars a j = true) (d : Drawing (chart _ k) s r) :
    Separated (chart _ k) := by
  have pts (i : ℕ) (hi : i < a.web[j]!.length) :
      Part.pt (vertex a.web[j]! i) ∈ parts (scene a j) := mem_pt.mpr (vert_mem d hi)
  have bars (e : ℕ) (p : e ∈ edges a.web[j]!) :
      Part.bar (edge a.web[j]! e) ∈ parts (scene a j) := mem_bar.mpr (rail_mem p)
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi l hl eq
    have q : (vertex a.web[j]! i).point = (vertex a.web[j]! l).point := by
      rw [Visibility.point k,Visibility.point k,eq]
    exact congrArg Node.id (Part.pt.inj (Part.unique ok (stars_named st) (pts i hi) (pts l hl)
      (x:=(vertex a.web[j]! i).point) rfl q))
  · intro i hi e p u
    have q := Visibility.endpoint d p
    rcases Visibility.site_in ok d st hi p u with rfl|rfl
    · exact q.1
    exact q.2
  · intro i hi e p u
    have q := on_bar ok y p u
    rw [← Visibility.point k] at q
    cases Part.unique ok (stars_named st) (pts i hi) (bars e p) rfl q
  · intro e p f q x u v
    exact rail_inj y p q (Part.bar.inj (Part.unique ok (stars_named st) (bars e p) (bars f q)
      (on_bar ok y p u) (on_bar ok y q v)))

theorem at_index (f : verifyFour a = true) (g : linksFour a = true)
    (d : Boundary.all a s r = true) (hj : j < 4) : ∃ U : View a.web[j]!, Separated U := by
  have m := List.mem_range.mpr hj
  obtain ⟨k,p⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp f j m)
  obtain ⟨q,y⟩ := Bool.and_eq_true_iff.mp p
  have st := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp g j m)).1).1
  exact ⟨_,at_strip (Bool.and_eq_true_iff.mp q).1 y st (drawing (List.all_eq_true.mp d j m) k)⟩

theorem at_corner {u : Web} {m : ℕ} (p : (w,b) ∈ cornersOf u m)
    (f : verifyFour (baseInput u m) = true) (g : linksFour (baseInput u m) = true)
    (d : Boundary.all (baseInput u m) s r = true) : ∃ U : View w, Separated U := by
  unfold cornersOf at p
  cases eq : JFlat.corners u m with
  | none => simp [eq] at p
  | some pair =>
    obtain ⟨ws,ps⟩ := pair
    have four : ws.size = 4 := by
      simp only [JFlat.corners,Option.bind_apply,Option.bind_eq_some_iff] at eq
      obtain ⟨x,_,eq⟩ := eq
      split at eq <;> try contradiction
      split at eq <;> try contradiction
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      rfl
    rw [eq] at p
    obtain ⟨⟨v,i⟩,q,h⟩ := List.mem_map.mp p
    have e : v = w := congrArg Prod.fst h
    obtain ⟨n,t⟩ := List.mem_zipIdx' q
    have ni : i < ws.size := by simpa using n
    have value : (baseInput u m).web[i]! = w := by
      rw [baseInput,eq]
      change ws[i]! = w
      rw [getElem!_pos ws i ni,← e]
      simpa using t.symm
    rw [← value]
    exact at_index f g d (four ▸ ni)

theorem reference (p : (w,b) ∈ Disk.marked) : ∃ U : View w, Separated U := by
  have f := Bool.and_eq_true_iff.mp eight_movies
  have g := Bool.and_eq_true_iff.mp eight_links
  have d := Bool.and_eq_true_iff.mp all_drawings
  rcases List.mem_append.mp p with h|h
  · exact at_corner h f.1 g.1 d.1
  exact at_corner h f.2 g.2 d.2

theorem injective (p : (w,b) ∈ Disk.marked) (V : View w) : InjOn (draw V) (Fixed.drawing w) := by
  have c : ((paths w b).length,(enumerate w).size,((paths w b).map List.length).sum) ∈
      Disk.census := by
    unfold Disk.census
    exact List.mem_map.mpr ⟨(w,b),p,rfl⟩
  have a := eq_of_beq (Bool.and_eq_true_iff.mp disk_replay).1
  have n : paths w b ≠ [] := by
    intro h
    simp [a,h] at c
  obtain ⟨u,m⟩ := List.exists_mem_of_ne_nil _ n
  obtain ⟨_,t⟩ := marked_aligned p m
  intro x hx y hy eq
  exact smul_right_injective XYZ (show (64:ℝ) ≠ 0 by norm_num)
    (t.common.plane_injective V (x₁:=(64:ℝ) • x) (x₂:=(64:ℝ) • y) ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ eq)

theorem node_in (d : Drawing V s r) {i : ℕ} (l : i < w.length) :
    point (ray (vertices w) i) ∈ Fixed.drawing w := by
  obtain ⟨h,m,_⟩ := d.star i l w[i]!.1 (by simp [labels])
  refine ⟨_,h,?_⟩
  rcases m.1 with q|q
  · rw [endpoints,q]
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [mix]⟩
  rw [endpoints,q]
  exact ⟨1,⟨zero_le_one,le_rfl⟩,by simp [mix]⟩

theorem transfer (p : (w,b) ∈ Disk.marked) (d : Drawing V s r) {U : View w} (h : Separated U) :
    Separated V := by
  have inj := injective p V
  refine ⟨?_,?_,?_,?_⟩
  · intro i l j q eq
    exact h.points i l j q (congrArg (draw U) (inj (node_in d l) (node_in d q) eq))
  · rintro i l e q ⟨z,m,t⟩
    exact h.incidence i l e q ⟨z,m,congrArg (draw U) (inj ⟨e,q,m⟩ (node_in d l) t)⟩
  · rintro i l e q ⟨z,m,g,t⟩
    exact h.off i l e q ⟨z,m,g,congrArg (draw U) (inj ⟨e,q,m⟩ (node_in d l) t)⟩
  · rintro e q f v _ ⟨z,m,g,rfl⟩ ⟨t,n,k,y⟩
    exact h.unique e q f v (draw U z) ⟨z,m,g,rfl⟩
      ⟨t,n,k,congrArg (draw U) (inj ⟨f,v,n⟩ ⟨e,q,m⟩ y)⟩

end Separated

theorem separated (h : (w,b) ∈ Disk.marked) (d : Drawing V s r) : Separated V := by
  obtain ⟨_,u⟩ := Separated.reference h
  exact Separated.transfer h d u

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film.Boundary
