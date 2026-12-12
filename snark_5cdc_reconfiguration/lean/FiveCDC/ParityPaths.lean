-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.FaceLinks
import FiveCDC.Membership
namespace FiveCDC.Graph
variable {n m : Nat} {L : Stars (Fin n) (Fin m)} {x y c : Bits (Fin m)}
def border (L : Stars (Fin n) (Fin m)) (x : Bits (Fin m)) (v : Fin n) :=
  x (L v 0) ^^ x (L v 1) ^^ x (L v 2)

theorem degree_sum (a : Cubic L) (x : Bits (Fin m)) :
    (∑ v, degree (L v) x) = 2 * number x := by
  classical
  let f := fun v e => if hit L v e then (x e).toNat else 0
  have row (v) : ∑ e, f v e = degree (L v) x := by
    have r : (Finset.univ.filter (fun e => hit L v e)) = Finset.univ.image (L v) := by
      ext; rw [Finset.mem_filter,Finset.mem_image]; simp [hit]
    unfold f
    rw [← Finset.sum_filter,r,Finset.sum_image (a.slots v).injOn]
    rw [show (Finset.univ : Finset Port) = {0,1,2} by decide +kernel]
    simp [degree,Nat.add_assoc]
  have col (e) : ∑ v, f v e = (x e).toNat + (x e).toNat := by
    obtain ⟨u,w,t,h⟩ := a.ends e
    have r : (Finset.univ.filter (fun v => hit L v e)) = {u,w} := by ext; simp [h]
    unfold f; rw [← Finset.sum_filter,r]; simp [t,Nat.two_mul]
  have q : ∑ v, ∑ e, f v e = ∑ e, ∑ v, f v e := Finset.sum_comm
  simpa only [row,col,number,sum_eq,Finset.sum_add_distrib,Nat.two_mul] using q

theorem port_hit {v : Fin n} :
    touches (L v) x = true ↔ ∃ i, x (L v i) = true := by
  constructor
  · intro h
    simp only [touches,Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> simp_all [touches]

-- A path is encoded by its mod-two boundary. Extending it by one edge
-- changes exactly the endpoint. The reached set is closed in the circuit.
def CanReach (L : Stars (Fin n) (Fin m)) (c : Bits (Fin m)) (u v : Fin n) :=
  ∃ p, Sub p c ∧ ∀ w, border L p w = (decide (w = u) ^^ decide (w = v))

theorem once (a : Cubic L) (v : Fin n) (e : Fin m) :
    border L (fun i => decide (i = e)) v = true ↔ hit L v e := by
  constructor
  · intro h
    by_contra p
    have t (i) : L v i ≠ e := fun q => p ⟨i,q⟩
    simp [border,t] at h
  rintro ⟨i,rfl⟩
  fin_cases i <;> simp [border,(a.slots v).eq_iff]

theorem on_circuit (a : Cubic L) (z : Circuit (code L) c) {u v : Fin n}
    (p : touches (L u) c = true) (q : touches (L v) c = true) : CanReach L c u v := by
  classical
  have lift (b d e) (h : CanReach L c u b) (g : c e = true)
      (r : hit L b e) (s : hit L d e) : CanReach L c u d := by
    by_cases t : b = d
    · exact t ▸ h
    obtain ⟨x,hx,m⟩ := h
    let y := fun i => decide (i = e)
    have k (w) : border L y w = (decide (w = b) ^^ decide (w = d)) := by
      apply Bool.eq_iff_iff.mpr
      rw [once a]
      obtain ⟨j,l,n,f⟩ := a.ends e
      rw [f]; have := (f b).mp r; have := (f d).mp s
      by_cases wj : w = b <;> by_cases wl : w = d <;> simp [wj,wl] <;> grind
    refine ⟨addB x y,?_,fun w => ?_⟩
    · intro i h
      by_cases l : i = e
      · exact l.symm ▸ g
      exact hx _ (by simpa [addB,y,l] using h)
    have y' : border L (addB x y) w = (border L x w ^^ border L y w) := by
      simp only [border,addB,Bool.xor_assoc,Bool.xor_left_comm]
    rw [y',m,k]; simp
  let r := fun e => c e && decide (∃ w, hit L w e ∧ CanReach L c u w)
  have l : Sub r c := fun _ h => ((Bool.and_eq_true _ _).mp h).1
  have y : Closed L c r := by
    intro b i j t g
    obtain ⟨k,m⟩ := (Bool.and_eq_true _ _).mp t
    obtain ⟨w,d,h⟩ := of_decide_eq_true m
    exact (Bool.and_eq_true _ _).mpr ⟨g,decide_eq_true
      ⟨b,⟨j,rfl⟩,lift w b _ h k d ⟨i,rfl⟩⟩⟩
  have non : r ≠ zeroB := by
    obtain ⟨i,g⟩ := port_hit.mp p
    have e : CanReach L c u u := ⟨zeroB,fun _ h => by contradiction,fun w => by simp [border,zeroB]⟩
    have m : r (L u i) = true := (Bool.and_eq_true _ _).mpr ⟨g,decide_eq_true ⟨u,⟨i,rfl⟩,e⟩⟩
    intro f; rw [f] at m; contradiction
  have eq := z.2.2 r ((closed_iff z.1 l).mp y) l non
  obtain ⟨i,g⟩ := port_hit.mp q
  have t : r (L v i) = true := by rw [eq,g]
  obtain ⟨w,d,h⟩ := of_decide_eq_true ((Bool.and_eq_true _ _).mp t).2
  exact lift w v _ h g d ⟨i,rfl⟩
end FiveCDC.Graph
