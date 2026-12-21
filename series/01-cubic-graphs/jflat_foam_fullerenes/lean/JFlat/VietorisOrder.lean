/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.VietorisRecursion

/-! Projection from word chains to oriented simplices on a finite sample.
An ordered cone vanishes on words already containing the cone vertex. -/

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
noncomputable section
open Set Topology Rays
open scoped Classical

variable {x y : XYZ} {w v u : Word} {c b : Chains} {A B C : Op}

variable {q : Word}

def front (x : XYZ) : Op := extend fun v => if x ∈ v then 0 else pt (x::v)

theorem front_of_mem (h : x ∈ v) : front x (pt v) = 0 := by
  simp [front,h]

theorem front_of_not (h : x ∉ v) : front x (pt v) = cone x (pt v) := by
  simp [front,h]

theorem front_plain (h : ∀ v, c v ≠ 0 → x ∉ v) : front x c = cone x c :=
  agree c fun v k => front_of_not (h v k)

theorem front_cone (x : XYZ) (c : Chains) : front x (cone x c) = 0 := by
  change ((front x).comp (cone x)) c = (0 : Op) c
  apply agree
  intro w _
  rw [LinearMap.comp_apply,attach,front_of_mem (List.mem_cons_self ..)]
  rfl

theorem front_d (k : x ∉ v) : front x (d (pt (x::v))) = pt (x::v) := by
  rw [remove,map_sub,front_cone,front_of_not k,attach,sub_zero]

theorem front_eq (k : x ∉ q) (s : ∀ v, c v ≠ 0 → v.Sublist (x::q)) :
    d (front x c) = c - front x (d c) := by
  change (d.comp (front x)) c = (LinearMap.id - (front x).comp d : Op) c
  apply agree
  intro v h
  change d (front x (pt v)) = pt v - front x (d (pt v))
  rcases List.sublist_cons_iff.mp (s v h) with i|⟨w,rfl,i⟩
  · have u : x ∉ v := fun e => k (i.subset e)
    rw [front_of_not u,contraction,
      front_plain (c:=d (pt v)) (x:=x) (fun _ m z => u ((face m).1.subset z))]
  rw [front_of_mem (List.mem_cons_self ..),front_d (fun e => k (i.subset e)),map_zero,sub_self]

theorem front_sub (s : ∀ v, c v ≠ 0 → v.Sublist (x::q)) (h : front x c u ≠ 0) :
    u.Sublist (x::q) := by
  obtain ⟨v,m,g⟩ := spread (front x) h
  rcases List.sublist_cons_iff.mp (s _ m) with i|⟨w,rfl,i⟩
  · by_cases e : x ∈ v
    · simp [front_of_mem e] at g
    rw [front_of_not e,attach] at g
    rw [atom g]
    exact i.cons_cons _
  simp [front] at g

def seen (q w : Word) := q.filter fun x => x ∈ w

theorem member : x ∈ seen q w ↔ x ∈ q ∧ x ∈ w := by simp [seen]

theorem seen_mono (q : Word) (i : v.Sublist w) : (seen q v).Sublist (seen q w) := by
  induction q with
  | nil => exact .refl _
  | cons x l ih =>
    unfold seen at *
    by_cases m : x ∈ v
    · simpa [m,i.subset m] using ih.cons_cons x
    by_cases n : x ∈ w
    · simpa [m,n] using ih.cons x
    simpa [m,n] using ih

theorem seen_eq (j : q.Nodup) (i : w.Sublist q) : seen q w = w := by
  induction i with
  | slnil => rfl
  | @cons w q x s ih =>
    obtain ⟨n,k⟩ := List.nodup_cons.mp j
    have m : x ∉ w := fun h => n (s.subset h)
    simpa [seen,m] using ih k
  | @cons_cons w q x s ih =>
    obtain ⟨n,k⟩ := List.nodup_cons.mp j
    have e : seen q (x::w) = seen q w := by
      apply List.filter_congr
      intro y p
      simp [show y ≠ x by rintro rfl; contradiction]
    rw [show seen (x::q) (x::w) = x :: seen q (x::w) by simp [seen],e,ih k]

def order (q : Word) := build fun w c =>
  if w = [] then pt [] else
    if w ⊆ q then
      match seen q w with
      | [] => cone 0 c
      | x::_ => front x c
    else cone 0 c

@[simp] theorem order_nil (q : Word) : order q (pt []) = pt [] := by
  rw [order,build_eq,ite_eq_left rfl]

theorem order_step (k : w ≠ []) (i : w ⊆ q) :
    order q (pt w) = (match seen q w with
      | [] => cone 0
      | x::_ => front x) (order q (d (pt w))) := by
  unfold order
  rw [build_eq,ite_eq_right k,ite_eq_left i]
  cases seen q w <;> rfl

theorem order_sub (i : w ⊆ q) (h : order q (pt w) v ≠ 0) : v.Sublist (seen q w) := by
  suffices ∀ t : Word, t ⊆ q → ∀ u, order q (pt t) u ≠ 0 → u.Sublist (seen q t) from
    this w i v h
  apply by_faces
  intro t ih j u g
  by_cases m : t = []
  · rw [m,order_nil] at g
    rw [atom g]; exact List.nil_sublist _
  rw [order_step m j] at g
  cases e : seen q t with
  | nil =>
    have r := List.head_mem m
    have z := member.mpr (And.intro (j r) r)
    simp [e] at z
  | cons x l =>
    rw [e] at g
    apply front_sub _ g
    intro a b
    obtain ⟨s,d,f⟩ := spread (order q) b
    have p := (face d).1
    exact (ih _ d (fun _ b => j (p.subset b)) _ f).trans (e ▸ seen_mono q p)

theorem external_order (i : ¬ w ⊆ q) :
    order q (pt w) = cone 0 (order q (d (pt w))) := by
  have n : w ≠ [] := fun e => i (by simp [e])
  unfold order
  rw [build_eq,ite_eq_right n,ite_eq_right i]

theorem order_map (s : q.Nodup) : Commutes (order q) := by
  apply commutes
  apply by_faces
  intro w ih
  have z := cycle ih
  by_cases i : w ⊆ q
  · by_cases k : w = []
    · simp [k]
    rw [order_step k i]
    cases e : seen q w with
    | nil => exact (contraction _ _).trans (by rw [z,map_zero,sub_zero])
    | cons x l =>
      have n : x ∉ l := (List.nodup_cons.mp (show (x::l).Nodup from e ▸ s.filter _)).1
      have f (v) (g : order q (d (pt w)) v ≠ 0) : v.Sublist (x::l) := by
        obtain ⟨t,b,j⟩ := spread (order q) g
        have p := (face b).1
        exact (order_sub (fun _ h => i (p.subset h)) j).trans (e ▸ seen_mono q p)
      exact (front_eq n f).trans (by rw [z,map_zero,sub_zero])
  rw [external_order i,contraction,z,map_zero,sub_zero]

theorem order_fixed (s : q.Nodup) (i : w.Sublist q) : order q (pt w) = pt w := by
  suffices ∀ t : Word, t.Sublist q → order q (pt t) = pt t from this _ i
  apply by_faces
  intro t ih j
  cases t with
  | nil => simp
  | cons x t =>
    have k := (List.nodup_cons.mp (s.sublist j)).1
    have a := agree (A:=order q) (B:=LinearMap.id) (d (pt (x::t)))
      (fun _ h => ih _ h ((face h).1.trans j))
    rw [order_step (by simp) j.subset,seen_eq s j,a,LinearMap.id_apply]
    exact front_d k

theorem order_grade (q : Word) : Graded (order q) := by
  apply by_faces
  intro t ih u h
  by_cases m : t = []
  · rw [m,order_nil] at h
    rw [atom h,m]
  have a : ∃ x, cone x (order q (d (pt t))) u ≠ 0 ∨
      front x (order q (d (pt t))) u ≠ 0 := by
    by_cases i : t ⊆ q
    · rw [order_step m i] at h
      cases e : seen q t with
      | nil => rw [e] at h; exact ⟨0,.inl h⟩
      | cons x l => rw [e] at h; exact ⟨x,.inr h⟩
    rw [external_order i] at h
    exact ⟨0,.inl h⟩
  obtain ⟨x,k⟩ := a
  have b : ∃ w, order q (d (pt t)) w ≠ 0 ∧ u = x::w := by
    rcases k with g|g
    · exact tip g
    obtain ⟨w,a,j⟩ := spread (front x) g
    by_cases e : x ∈ w
    · simp [front_of_mem e] at j
    rw [front_of_not e,attach] at j
    exact ⟨w,a,atom j⟩
  obtain ⟨w,a,rfl⟩ := b
  obtain ⟨v,e,j⟩ := spread (order q) a
  rw [List.length_cons,ih _ e _ j,(face e).2]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
